/* guixmacs --- Pure-C11 blocking-I/O pthread worker pool (zero Guile/Whippet touch)
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "kernel.h"

#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

#define GM_POOL_DEFAULT_MAX_READ    (64ULL * 1024ULL * 1024ULL)
#define GM_POOL_DEFAULT_MAX_READDIR (64ULL * 1024ULL * 1024ULL)
#define GM_READ_FLAG_HAS_LIMIT   1
#define GM_ERR_KIND_ERRNO        0
#define GM_ERR_KIND_GAI          1

typedef enum
{
  GM_OP_READ_FILE = 1,
  GM_OP_WRITE_FILE = 2,
  GM_OP_STAT = 3,
  GM_OP_READDIR = 4,
  GM_OP_GETADDRINFO = 5,
  GM_OP_FSYNC = 6,
  GM_OP_SLEEP_US = 7
} gm_op_t;

typedef struct gm_job
{
  struct gm_job *next;
  uint64_t id;
  gm_op_t op;
  char *path;
  char *arg2;
  uint8_t *in_buf;
  size_t in_len;
  uint64_t limit;
  int flags;
  int fd;
  int err;
  uint8_t *out_buf;
  size_t out_len;
  int64_t stat_out[5];
} gm_job_t;

enum
{
  GM_POOL_LIVE = 0,
  GM_POOL_DRAINING = 1,
  GM_POOL_STOPPING = 2,
  GM_POOL_STOPPED = 3
};

typedef struct
{
  _Atomic size_t refcount;
  _Atomic int state;
  _Atomic int notify_fd;
  pthread_mutex_t lock;
  pthread_cond_t cond;
  pthread_cond_t sleep_cond;
  pthread_cond_t done_cond;
  gm_job_t *req_head;
  gm_job_t *req_tail;
  gm_job_t *done_head;
  gm_job_t *done_tail;
  uint64_t next_id;
  int draining;
  int cancel_queued;
  int destroying;
  int stopped;
  size_t nthreads;
  pthread_t *threads;
} gm_pool_t;

static SCM pool_type;
static int pool_type_init = 0;
static pthread_mutex_t g_pool_slot_lock = PTHREAD_MUTEX_INITIALIZER;
static gm_handle_table_t g_pool_handles = GM_HANDLE_TABLE_INIT;

static gm_job_t *
alloc_job (gm_op_t op)
{
  gm_job_t *job = (gm_job_t *) calloc (1, sizeof (gm_job_t));
  if (job)
    {
      job->op = op;
      job->fd = -1;
    }
  return job;
}

static void
free_job (gm_job_t *job)
{
  if (!job)
    return;
  if (job->op == GM_OP_FSYNC && job->fd >= 0)
    {
      close (job->fd);
      job->fd = -1;
    }
  free (job->path);
  free (job->arg2);
  free (job->in_buf);
  free (job->out_buf);
  free (job);
}

static void
free_job_unwind (void *arg)
{
  free_job ((gm_job_t *) arg);
}

struct pool_owned_ptrs
{
  char *p1;
  char *p2;
  uint8_t *buf;
};

static void
free_owned_ptrs (void *arg)
{
  struct pool_owned_ptrs *o = (struct pool_owned_ptrs *) arg;
  free (o->p1);
  free (o->p2);
  free (o->buf);
}

static int
append_nul_entry (uint8_t **buf, size_t *len, size_t *cap,
                  const char *s, uint64_t max_bytes)
{
  size_t raw_len = strlen (s);
  if (raw_len == SIZE_MAX)
    return -ENOMEM;
  size_t slen = raw_len + 1U;
  if (slen > SIZE_MAX - *len)
    return -ENOMEM;
  size_t needed = *len + slen;
  size_t max_cap = (max_bytes > (uint64_t) SIZE_MAX) ? SIZE_MAX : (size_t) max_bytes;
  if (needed > max_cap)
    return -EFBIG;
  if (needed > *cap)
    {
      size_t ncap = (*cap == 0) ? 256U : *cap;
      if (ncap > max_cap)
        ncap = max_cap;
      while (ncap < needed)
        {
          if (ncap > max_cap / 2U)
            {
              ncap = max_cap;
              break;
            }
          ncap *= 2U;
        }
      uint8_t *nbuf = (uint8_t *) realloc (*buf, ncap);
      if (!nbuf)
        return -ENOMEM;
      *buf = nbuf;
      *cap = ncap;
    }
  memcpy (*buf + *len, s, slen);
  *len = needed;
  return 0;
}

static int
write_all_fd (int fd, const uint8_t *buf, size_t len)
{
  size_t off = 0;
  while (off < len)
    {
      ssize_t n = write (fd, buf + off, len - off);
      if (n < 0)
        {
          if (errno == EINTR)
            continue;
          return errno;
        }
      off += (size_t) n;
    }
  return 0;
}

/* --- Pure C11 worker operations (NEVER call libguile) --- */

static void
clear_nonblock_flag (int fd)
{
  int fl = fcntl (fd, F_GETFL, 0);
  if (fl >= 0 && (fl & O_NONBLOCK))
    (void) fcntl (fd, F_SETFL, fl & ~O_NONBLOCK);
}

static void
exec_read_file (gm_job_t *job)
{
  uint64_t max_bytes = (job->flags & GM_READ_FLAG_HAS_LIMIT)
                         ? job->limit
                         : GM_POOL_DEFAULT_MAX_READ;
  int fd;
  GM_RETRY_EINTR (fd, open (job->path, O_RDONLY | O_NONBLOCK | O_NOCTTY | O_CLOEXEC));
  if (fd < 0)
    {
      job->err = errno;
      return;
    }

  struct stat st;
  if (fstat (fd, &st) != 0)
    {
      job->err = errno;
      close (fd);
      return;
    }
  if (S_ISDIR (st.st_mode))
    {
      close (fd);
      job->err = EISDIR;
      return;
    }
  if (S_ISFIFO (st.st_mode) || S_ISSOCK (st.st_mode))
    {
      close (fd);
      job->err = EINVAL;
      return;
    }

  size_t max_alloc = (max_bytes > (uint64_t) SIZE_MAX) ? SIZE_MAX : (size_t) max_bytes;
  size_t cap = (max_alloc < 4096) ? max_alloc : 4096;
  if (S_ISREG (st.st_mode))
    {
      clear_nonblock_flag (fd);
      if (st.st_size > 0)
        {
          if ((uint64_t) st.st_size > max_bytes)
            {
              close (fd);
              job->err = EFBIG;
              return;
            }
          if ((uint64_t) st.st_size > (uint64_t) SIZE_MAX)
            {
              close (fd);
              job->err = ENOMEM;
              return;
            }
          cap = (size_t) st.st_size;
        }
    }

  uint8_t *buf = NULL;
  if (cap > 0)
    {
      buf = (uint8_t *) malloc (cap);
      if (!buf)
        {
          close (fd);
          job->err = ENOMEM;
          return;
        }
    }

  size_t total = 0;
  for (;;)
    {
      if (total == cap)
        {
          if ((uint64_t) total >= max_bytes)
            {
              uint8_t probe;
              ssize_t pr;
              GM_RETRY_EINTR (pr, read (fd, &probe, 1));
              if (pr > 0)
                {
                  free (buf);
                  close (fd);
                  job->err = EFBIG;
                  return;
                }
              if (pr < 0)
                {
                  job->err = errno;
                  free (buf);
                  close (fd);
                  return;
                }
              break;
            }
          size_t ncap;
          if (cap == 0)
            ncap = 4096;
          else if (cap > SIZE_MAX / 2)
            ncap = SIZE_MAX;
          else
            ncap = (cap < 4096) ? 4096 : (cap * 2);
          if (ncap > max_alloc)
            ncap = max_alloc;
          if (ncap <= cap)
            {
              free (buf);
              close (fd);
              job->err = ENOMEM;
              return;
            }
          uint8_t *nbuf = (uint8_t *) realloc (buf, ncap);
          if (!nbuf)
            {
              free (buf);
              close (fd);
              job->err = ENOMEM;
              return;
            }
          buf = nbuf;
          cap = ncap;
        }
      ssize_t n = read (fd, buf + total, cap - total);
      if (n < 0)
        {
          if (errno == EINTR)
            continue;
          job->err = errno;
          free (buf);
          close (fd);
          return;
        }
      if (n == 0)
        break;
      total += (size_t) n;
    }

  close (fd);
  job->out_buf = buf;
  job->out_len = total;
}

static void
exec_write_file (gm_job_t *job)
{
  if (job->flags & 1)
    {
      const char *last_slash = strrchr (job->path, '/');
      const char *dir_src = ".";
      size_t dir_len = 1;
      if (last_slash)
        {
          if (last_slash == job->path)
            {
              dir_src = "/";
              dir_len = 1;
            }
          else
            {
              dir_src = job->path;
              dir_len = (size_t) (last_slash - job->path);
            }
        }

      if (dir_len > SIZE_MAX - 96U)
        {
          job->err = ENAMETOOLONG;
          return;
        }
      char *dir_path = (char *) malloc (dir_len + 1U);
      char *tmp = (char *) malloc (dir_len + 96U);
      if (!dir_path || !tmp)
        {
          free (dir_path);
          free (tmp);
          job->err = ENOMEM;
          return;
        }
      memcpy (dir_path, dir_src, dir_len);
      dir_path[dir_len] = '\0';

      const char *sep = (dir_len == 1 && dir_path[0] == '/') ? "" : "/";

      struct stat dst_st;
      int preserve_mode = (lstat (job->path, &dst_st) == 0 && S_ISREG (dst_st.st_mode));
      mode_t create_mode = preserve_mode ? (mode_t) 0600 : (mode_t) 0666;

      int fd = -1;
      int open_err = 0;
      for (unsigned int attempt = 0; attempt < 16U; attempt++)
        {
          uint64_t nonce = 0;
          ssize_t gr = getrandom (&nonce, sizeof (nonce), GRND_NONBLOCK);
          if (gr != (ssize_t) sizeof (nonce))
            {
              struct timespec ts;
              uint64_t clk = 0;
              if (clock_gettime (CLOCK_MONOTONIC, &ts) == 0)
                clk = ((uint64_t) ts.tv_sec << 32U) ^ (uint64_t) ts.tv_nsec;
              nonce = clk ^ (job->id * 0x9e3779b97f4a7c15ULL) ^ ((uint64_t) attempt * 0xbf58476d1ce4e5b9ULL);
            }
          int tn = snprintf (tmp, dir_len + 96U, "%s%s.gm.tmp.%ld.%llu.%016llx",
                             dir_path, sep, (long) getpid (),
                             (unsigned long long) job->id,
                             (unsigned long long) nonce);
          if (tn < 0 || (size_t) tn >= dir_len + 96U)
            {
              open_err = ENAMETOOLONG;
              break;
            }
          GM_RETRY_EINTR (fd, open (tmp, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, create_mode));
          if (fd >= 0)
            break;
          open_err = errno;
          if (open_err != EEXIST)
            break;
        }
      if (fd < 0)
        {
          job->err = open_err ? open_err : EIO;
          free (dir_path);
          free (tmp);
          return;
        }
      int werr = write_all_fd (fd, job->in_buf, job->in_len);
      if (werr == 0 && preserve_mode)
        {
          int cmrc;
          GM_RETRY_EINTR (cmrc, fchmod (fd, dst_st.st_mode & 0777));
          if (cmrc != 0)
            werr = errno;
        }
      if (werr == 0)
        {
          int fsrc;
          GM_RETRY_EINTR (fsrc, fsync (fd));
          if (fsrc != 0)
            werr = errno;
        }
      if (close (fd) != 0 && werr == 0)
        werr = errno;
      if (werr == 0 && rename (tmp, job->path) != 0)
        werr = errno;
      if (werr != 0)
        unlink (tmp);
      else
        {
          int dir_fd;
          GM_RETRY_EINTR (dir_fd, open (dir_path, O_RDONLY | O_DIRECTORY | O_CLOEXEC));
          if (dir_fd >= 0)
            {
              int dsrc;
              GM_RETRY_EINTR (dsrc, fsync (dir_fd));
              if (dsrc != 0 && errno != EINVAL && errno != EROFS && errno != EBADF)
                werr = errno;
              close (dir_fd);
            }
        }
      free (dir_path);
      free (tmp);
      job->err = werr;
      if (werr == 0)
        job->out_len = job->in_len;
      return;
    }

  int fd;
  GM_RETRY_EINTR (fd, open (job->path,
                            O_WRONLY | O_CREAT | O_TRUNC | O_NONBLOCK | O_NOCTTY | O_CLOEXEC,
                            0666));
  if (fd < 0)
    {
      int saved_err = errno;
      struct stat st;
      if (saved_err == ENXIO && stat (job->path, &st) == 0 && S_ISFIFO (st.st_mode))
        saved_err = EINVAL;
      job->err = saved_err;
      return;
    }
  struct stat st;
  if (fstat (fd, &st) != 0)
    {
      job->err = errno;
      close (fd);
      return;
    }
  if (S_ISFIFO (st.st_mode) || S_ISSOCK (st.st_mode))
    {
      close (fd);
      job->err = EINVAL;
      return;
    }
  if (S_ISREG (st.st_mode))
    clear_nonblock_flag (fd);
  int werr = write_all_fd (fd, job->in_buf, job->in_len);
  if (close (fd) != 0 && werr == 0)
    werr = errno;
  job->err = werr;
  if (werr == 0)
    job->out_len = job->in_len;
}

static void
exec_stat (gm_job_t *job)
{
  struct stat st;
  int rc = (job->flags != 0) ? stat (job->path, &st) : lstat (job->path, &st);
  if (rc != 0)
    {
      job->err = errno;
      return;
    }
  int64_t ttag = 4;
  if (S_ISREG (st.st_mode))
    ttag = 1;
  else if (S_ISDIR (st.st_mode))
    ttag = 2;
  else if (S_ISLNK (st.st_mode))
    ttag = 3;

  job->stat_out[0] = (int64_t) st.st_size;
  job->stat_out[1] = (int64_t) st.st_mtim.tv_sec;
  job->stat_out[2] = (int64_t) st.st_mtim.tv_nsec;
  job->stat_out[3] = (int64_t) st.st_mode;
  job->stat_out[4] = ttag;
}

static void
exec_readdir (gm_job_t *job)
{
  uint64_t max_bytes = (job->flags & GM_READ_FLAG_HAS_LIMIT)
                         ? job->limit
                         : GM_POOL_DEFAULT_MAX_READDIR;
  DIR *dir = opendir (job->path);
  if (!dir)
    {
      job->err = errno;
      return;
    }
  uint8_t *buf = NULL;
  size_t len = 0, cap = 0;
  for (;;)
    {
      errno = 0;
      struct dirent *de = readdir (dir);
      if (!de)
        {
          if (errno != 0)
            {
              job->err = errno;
              free (buf);
              closedir (dir);
              return;
            }
          break;
        }
      if (strcmp (de->d_name, ".") == 0 || strcmp (de->d_name, "..") == 0)
        continue;
      int rc = append_nul_entry (&buf, &len, &cap, de->d_name, max_bytes);
      if (rc != 0)
        {
          job->err = -rc;
          free (buf);
          closedir (dir);
          return;
        }
    }
  closedir (dir);
  job->out_buf = buf;
  job->out_len = len;
}

static void
exec_getaddrinfo (gm_job_t *job)
{
  struct addrinfo hints;
  memset (&hints, 0, sizeof (hints));
  hints.ai_family = AF_UNSPEC;
  hints.ai_socktype = SOCK_STREAM;

  struct addrinfo *res = NULL;
  errno = 0;
  int rc = getaddrinfo (job->path, job->arg2, &hints, &res);
  if (rc != 0)
    {
      if (rc == EAI_SYSTEM)
        {
          int sys_err = errno;
          job->err = (sys_err != 0) ? sys_err : EIO;
          job->flags = GM_ERR_KIND_ERRNO;
          return;
        }
      job->err = rc;
      job->flags = GM_ERR_KIND_GAI;
      const char *msg = gai_strerror (rc);
      if (msg)
        {
          char *dup = strdup (msg);
          if (dup)
            {
              job->out_buf = (uint8_t *) dup;
              job->out_len = strlen (dup);
            }
        }
      return;
    }

  uint8_t *buf = NULL;
  size_t len = 0, cap = 0;
  for (struct addrinfo *it = res; it != NULL; it = it->ai_next)
    {
      char addr_str[INET6_ADDRSTRLEN];
      const void *src = NULL;
      if (it->ai_family == AF_INET)
        src = &((struct sockaddr_in *) it->ai_addr)->sin_addr;
      else if (it->ai_family == AF_INET6)
        src = &((struct sockaddr_in6 *) it->ai_addr)->sin6_addr;
      if (!src)
        continue;
      if (inet_ntop (it->ai_family, src, addr_str, sizeof (addr_str)) != NULL)
        {
          int arc = append_nul_entry (&buf, &len, &cap, addr_str, GM_POOL_DEFAULT_MAX_READ);
          if (arc != 0)
            {
              job->err = -arc;
              job->flags = GM_ERR_KIND_ERRNO;
              free (buf);
              freeaddrinfo (res);
              return;
            }
        }
    }
  freeaddrinfo (res);
  job->out_buf = buf;
  job->out_len = len;
}

static void
exec_fsync (gm_job_t *job)
{
  if (job->err != 0)
    return;
  if (job->path)
    {
      int fd;
      GM_RETRY_EINTR (fd, open (job->path, O_RDONLY | O_NONBLOCK | O_NOCTTY | O_CLOEXEC));
      if (fd < 0)
        {
          job->err = errno;
          return;
        }
      struct stat st;
      if (fstat (fd, &st) != 0)
        {
          job->err = errno;
          close (fd);
          return;
        }
      if (S_ISFIFO (st.st_mode) || S_ISSOCK (st.st_mode))
        {
          close (fd);
          job->err = EINVAL;
          return;
        }
      int fsrc;
      GM_RETRY_EINTR (fsrc, fsync (fd));
      if (fsrc != 0)
        job->err = errno;
      close (fd);
      return;
    }
  if (job->fd < 0)
    {
      job->err = EBADF;
      return;
    }
  int fsrc;
  GM_RETRY_EINTR (fsrc, fsync (job->fd));
  if (fsrc != 0)
    job->err = errno;
  close (job->fd);
  job->fd = -1;
}

static void
exec_sleep_us (gm_pool_t *pool, gm_job_t *job)
{
  if (job->limit == 0)
    return;

  struct timespec ts;
  if (clock_gettime (CLOCK_MONOTONIC, &ts) != 0)
    {
      job->err = errno;
      return;
    }

  uint64_t add_sec = job->limit / 1000000ULL;
  uint64_t add_ns = (job->limit % 1000000ULL) * 1000ULL;
  uint64_t max_sec = (sizeof (time_t) >= 8) ? (uint64_t) (INT64_MAX / 2)
                                            : (uint64_t) (INT32_MAX - 2);
  uint64_t cur_sec = (ts.tv_sec > 0) ? (uint64_t) ts.tv_sec : 0ULL;
  if (cur_sec >= max_sec || add_sec > max_sec - cur_sec)
    {
      ts.tv_sec = (time_t) max_sec;
      ts.tv_nsec = 0;
    }
  else
    {
      uint64_t total_ns = (uint64_t) ts.tv_nsec + add_ns;
      uint64_t carry = total_ns / 1000000000ULL;
      ts.tv_sec = (time_t) (cur_sec + add_sec + carry);
      ts.tv_nsec = (long) (total_ns % 1000000000ULL);
    }

  pthread_mutex_lock (&pool->lock);
  while (!pool->cancel_queued && !pool->destroying)
    {
      int rc = pthread_cond_timedwait (&pool->sleep_cond, &pool->lock, &ts);
      if (rc == ETIMEDOUT || rc == EINVAL)
        break;
    }
  int canceled = (pool->cancel_queued || pool->destroying);
  pthread_mutex_unlock (&pool->lock);

  if (canceled)
    job->err = ECANCELED;
}

static void *
pool_worker_main (void *arg)
{
  gm_pool_t *pool = (gm_pool_t *) arg;
  for (;;)
    {
      pthread_mutex_lock (&pool->lock);
      while (!pool->req_head && !pool->draining && !pool->destroying)
        pthread_cond_wait (&pool->cond, &pool->lock);
      if (pool->destroying
          || (pool->draining && (pool->cancel_queued || !pool->req_head)))
        {
          pthread_mutex_unlock (&pool->lock);
          return NULL;
        }
      gm_job_t *job = pool->req_head;
      pool->req_head = job->next;
      if (!pool->req_head)
        pool->req_tail = NULL;
      job->next = NULL;
      pthread_mutex_unlock (&pool->lock);

      switch (job->op)
        {
        case GM_OP_READ_FILE:   exec_read_file (job); break;
        case GM_OP_WRITE_FILE:  exec_write_file (job); break;
        case GM_OP_STAT:        exec_stat (job); break;
        case GM_OP_READDIR:     exec_readdir (job); break;
        case GM_OP_GETADDRINFO: exec_getaddrinfo (job); break;
        case GM_OP_FSYNC:       exec_fsync (job); break;
        case GM_OP_SLEEP_US:    exec_sleep_us (pool, job); break;
        }

      pthread_mutex_lock (&pool->lock);
      if (pool->done_tail)
        pool->done_tail->next = job;
      else
        pool->done_head = job;
      pool->done_tail = job;
      int nfd = atomic_load_explicit (&pool->notify_fd, memory_order_relaxed);
      if (nfd >= 0)
        {
          uint64_t one = 1;
          ssize_t ignored;
          GM_RETRY_EINTR (ignored, write (nfd, &one, sizeof (one)));
          (void) ignored;
        }
      pthread_mutex_unlock (&pool->lock);
    }
}

/* --- Pool lifecycle & Scheme gsubrs --- */

struct pool_destroy_ctx
{
  gm_pool_t *pool;
  int close_notify_fd;
  int detached_fd;
};

static gm_pool_t *
pool_acquire_checked (SCM s_pool, int *out_forged)
{
  scm_assert_foreign_object_type (pool_type, s_pool);
  int forged = 0;
  gm_pool_t *pool = NULL;
  pthread_mutex_lock (&g_pool_slot_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_ref (s_pool, 0);
  if (tok != 0)
    {
      pool = (gm_pool_t *) gm_handle_lookup_locked (&g_pool_handles, tok);
      if (pool)
        atomic_fetch_add_explicit (&pool->refcount, 1, memory_order_relaxed);
      else
        forged = 1;
    }
  pthread_mutex_unlock (&g_pool_slot_lock);
  scm_remember_upto_here_1 (s_pool);
  if (out_forged)
    *out_forged = forged;
  return pool;
}

static gm_pool_t *
pool_acquire (SCM s_pool, const char *func_name)
{
  int forged = 0;
  gm_pool_t *pool = pool_acquire_checked (s_pool, &forged);
  if (forged)
    scm_wrong_type_arg_msg (func_name, 1, s_pool, "valid <gm-pool> handle");
  return pool;
}

static void
pool_unref (gm_pool_t *pool)
{
  if (atomic_fetch_sub_explicit (&pool->refcount, 1, memory_order_acq_rel) == 1)
    {
      pthread_cond_destroy (&pool->done_cond);
      pthread_cond_destroy (&pool->sleep_cond);
      pthread_cond_destroy (&pool->cond);
      pthread_mutex_destroy (&pool->lock);
      free (pool);
    }
}

static void
pool_assert_live (SCM s_pool, const char *func_name)
{
  gm_pool_t *pool = pool_acquire (s_pool, func_name);
  int st = pool ? atomic_load_explicit (&pool->state, memory_order_acquire) : GM_POOL_STOPPED;
  int live = (st == GM_POOL_LIVE || st == GM_POOL_DRAINING);
  if (pool)
    pool_unref (pool);
  if (!live)
    scm_misc_error (func_name, "pool has been destroyed", SCM_EOL);
}

static void *
shutdown_pool_noguile (void *arg)
{
  struct pool_destroy_ctx *ctx = (struct pool_destroy_ctx *) arg;
  gm_pool_t *pool = ctx->pool;
  ctx->detached_fd = -1;

  pthread_mutex_lock (&pool->lock);
  if (pool->destroying)
    {
      while (!pool->stopped)
        pthread_cond_wait (&pool->done_cond, &pool->lock);
      pthread_mutex_unlock (&pool->lock);
      return NULL;
    }

  pool->draining = 1;
  pool->cancel_queued = 1;
  pool->destroying = 1;
  atomic_store_explicit (&pool->state, GM_POOL_STOPPING, memory_order_release);
  pthread_cond_broadcast (&pool->cond);
  pthread_cond_broadcast (&pool->sleep_cond);

  pthread_t *threads = pool->threads;
  size_t nthreads = pool->nthreads;
  pool->threads = NULL;
  pool->nthreads = 0;
  pthread_mutex_unlock (&pool->lock);

  for (size_t i = 0; i < nthreads; i++)
    pthread_join (threads[i], NULL);
  free (threads);

  pthread_mutex_lock (&pool->lock);
  gm_job_t *req = pool->req_head;
  gm_job_t *done = pool->done_head;
  pool->req_head = NULL;
  pool->req_tail = NULL;
  pool->done_head = NULL;
  pool->done_tail = NULL;
  int nfd = atomic_exchange (&pool->notify_fd, -1);
  pool->stopped = 1;
  atomic_store_explicit (&pool->state, GM_POOL_STOPPED, memory_order_release);
  pthread_cond_broadcast (&pool->done_cond);
  pthread_mutex_unlock (&pool->lock);

  for (gm_job_t *j = req; j != NULL;)
    {
      gm_job_t *nxt = j->next;
      free_job (j);
      j = nxt;
    }
  for (gm_job_t *j = done; j != NULL;)
    {
      gm_job_t *nxt = j->next;
      free_job (j);
      j = nxt;
    }

  if (ctx->close_notify_fd)
    {
      if (nfd >= 0)
        close (nfd);
    }
  else
    {
      ctx->detached_fd = nfd;
    }
  return NULL;
}

struct pool_create_owned
{
  gm_pool_t *pool;
  uintptr_t tok;
};

static void
pool_create_cleanup_unwind (void *arg)
{
  struct pool_create_owned *owned = (struct pool_create_owned *) arg;
  if (owned->tok != 0)
    {
      pthread_mutex_lock (&g_pool_slot_lock);
      (void) gm_handle_take_locked (&g_pool_handles, owned->tok);
      pthread_mutex_unlock (&g_pool_slot_lock);
      owned->tok = 0;
    }
  gm_pool_t *pool = owned->pool;
  if (!pool)
    return;
  owned->pool = NULL;
  struct pool_destroy_ctx ctx = { pool, 1, -1 };
  scm_without_guile (shutdown_pool_noguile, &ctx);
  pool_unref (pool);
}

static void
pool_finalizer (SCM obj)
{
  gm_pool_t *pool = NULL;
  pthread_mutex_lock (&g_pool_slot_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_ref (obj, 0);
  if (tok != 0)
    {
      scm_foreign_object_set_x (obj, 0, NULL);
      pool = (gm_pool_t *) gm_handle_take_locked (&g_pool_handles, tok);
    }
  pthread_mutex_unlock (&g_pool_slot_lock);
  scm_remember_upto_here_1 (obj);
  if (!pool)
    return;
  struct pool_destroy_ctx ctx = { pool, 1, -1 };
  scm_without_guile (shutdown_pool_noguile, &ctx);
  pool_unref (pool);
}

static uint64_t
pool_enqueue_from_scm (SCM s_pool, gm_job_t *job, const char *func_name)
{
  int forged = 0;
  gm_pool_t *pool = pool_acquire_checked (s_pool, &forged);
  if (!pool)
    {
      free_job (job);
      if (forged)
        scm_wrong_type_arg_msg (func_name, 1, s_pool, "valid <gm-pool> handle");
      scm_misc_error (func_name, "pool has been destroyed", SCM_EOL);
    }

  pthread_mutex_lock (&pool->lock);
  if (pool->draining || pool->destroying || pool->stopped)
    {
      pthread_mutex_unlock (&pool->lock);
      pool_unref (pool);
      free_job (job);
      scm_misc_error (func_name, "pool has been destroyed", SCM_EOL);
    }
  uint64_t jid = ++pool->next_id;
  job->id = jid;
  if (pool->req_tail)
    pool->req_tail->next = job;
  else
    pool->req_head = job;
  pool->req_tail = job;
  pthread_cond_signal (&pool->cond);
  pthread_mutex_unlock (&pool->lock);
  pool_unref (pool);
  return jid;
}

struct pool_spawn_ctx
{
  gm_pool_t *pool;
  int nthreads;
  int err;
};

static void *
spawn_workers_noguile (void *arg)
{
  struct pool_spawn_ctx *ctx = (struct pool_spawn_ctx *) arg;
  gm_pool_t *pool = ctx->pool;
  ctx->err = 0;

  sigset_t worker_mask, old_mask;
  sigfillset (&worker_mask);
  /* Keep synchronous hardware/fatal fault signals deliverable for diagnostics;
   * block all asynchronous / signalfd / GC / timer signals on pure-C workers. */
  sigdelset (&worker_mask, SIGSEGV);
  sigdelset (&worker_mask, SIGBUS);
  sigdelset (&worker_mask, SIGFPE);
  sigdelset (&worker_mask, SIGILL);
  sigdelset (&worker_mask, SIGABRT);
  sigdelset (&worker_mask, SIGSYS);

  int masked = (pthread_sigmask (SIG_SETMASK, &worker_mask, &old_mask) == 0);
  for (int i = 0; i < ctx->nthreads; i++)
    {
      int rc = pthread_create (&pool->threads[i], NULL, pool_worker_main, pool);
      if (rc != 0)
        {
          ctx->err = rc;
          break;
        }
      pool->nthreads = (size_t) (i + 1);
    }
  if (masked)
    (void) pthread_sigmask (SIG_SETMASK, &old_mask, NULL);
  return NULL;
}

static SCM
gm_pool_create (SCM s_nthreads)
{
  static const char fn[] = "gm-pool-create";
  int nthreads = SCM_UNBNDP (s_nthreads) ? 4 : scm_to_int (s_nthreads);
  if (nthreads < 1)
    nthreads = 1;
  if (nthreads > 32)
    nthreads = 32;

  gm_pool_t *pool = (gm_pool_t *) calloc (1, sizeof (gm_pool_t));
  if (!pool)
    scm_misc_error (fn, "out of memory", SCM_EOL);

  int evfd = eventfd (0, EFD_NONBLOCK | EFD_CLOEXEC);
  if (evfd < 0)
    {
      int saved_err = errno;
      free (pool);
      return scm_from_int (-saved_err);
    }

  atomic_init (&pool->refcount, 1);
  atomic_init (&pool->state, GM_POOL_LIVE);
  atomic_init (&pool->notify_fd, evfd);
  pthread_mutex_init (&pool->lock, NULL);
  pthread_cond_init (&pool->cond, NULL);
  pthread_cond_init (&pool->done_cond, NULL);

  pthread_condattr_t sleep_attr;
  pthread_condattr_init (&sleep_attr);
  int clk_rc = pthread_condattr_setclock (&sleep_attr, CLOCK_MONOTONIC);
  int cond_rc = (clk_rc == 0) ? pthread_cond_init (&pool->sleep_cond, &sleep_attr) : clk_rc;
  pthread_condattr_destroy (&sleep_attr);
  if (cond_rc != 0)
    {
      close (evfd);
      pthread_cond_destroy (&pool->done_cond);
      pthread_cond_destroy (&pool->cond);
      pthread_mutex_destroy (&pool->lock);
      free (pool);
      return scm_from_int (-cond_rc);
    }

  pool->threads = (pthread_t *) calloc ((size_t) nthreads, sizeof (pthread_t));
  if (!pool->threads)
    {
      close (evfd);
      pthread_cond_destroy (&pool->done_cond);
      pthread_cond_destroy (&pool->sleep_cond);
      pthread_cond_destroy (&pool->cond);
      pthread_mutex_destroy (&pool->lock);
      free (pool);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }

  struct pool_spawn_ctx sctx = { pool, nthreads, 0 };
  scm_without_guile (spawn_workers_noguile, &sctx);
  if (sctx.err != 0)
    {
      struct pool_destroy_ctx dctx = { pool, 1, -1 };
      scm_without_guile (shutdown_pool_noguile, &dctx);
      pool_unref (pool);
      return scm_from_int (-sctx.err);
    }

  pthread_mutex_lock (&g_pool_slot_lock);
  uintptr_t tok = gm_handle_register_locked (&g_pool_handles, pool);
  pthread_mutex_unlock (&g_pool_slot_lock);
  if (tok == 0)
    {
      struct pool_destroy_ctx dctx = { pool, 1, -1 };
      scm_without_guile (shutdown_pool_noguile, &dctx);
      pool_unref (pool);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }

  struct pool_create_owned owned = { pool, tok };
  scm_dynwind_begin (0);
  scm_dynwind_unwind_handler (pool_create_cleanup_unwind, &owned, SCM_F_WIND_EXPLICITLY);
  SCM obj = scm_make_foreign_object_1 (pool_type, (void *) tok);
  owned.pool = NULL;
  owned.tok = 0;
  scm_dynwind_end ();
  return obj;
}

static SCM
gm_pool_p (SCM obj)
{
  return scm_from_bool (SCM_STRUCTP (obj) && scm_is_eq (scm_struct_vtable (obj), pool_type));
}

static SCM
gm_pool_notify_fd (SCM s_pool)
{
  static const char fn[] = "gm-pool-notify-fd";
  gm_pool_t *pool = pool_acquire (s_pool, fn);
  int st = pool ? atomic_load_explicit (&pool->state, memory_order_acquire) : GM_POOL_STOPPED;
  int live = (st == GM_POOL_LIVE || st == GM_POOL_DRAINING);
  int fd = pool ? atomic_load_explicit (&pool->notify_fd, memory_order_acquire) : -1;
  if (pool)
    pool_unref (pool);
  if (!live || fd < 0)
    scm_misc_error (fn, "pool has been destroyed", SCM_EOL);
  return scm_from_int (fd);
}

static SCM
gm_pool_dup_notify_fd (SCM s_pool)
{
  static const char fn[] = "gm-pool-dup-notify-fd";
  gm_pool_t *pool = pool_acquire (s_pool, fn);
  if (!pool)
    scm_misc_error (fn, "pool has been destroyed", SCM_EOL);

  int dup_fd = -1;
  int saved_err = 0;
  int dead = 0;

  pthread_mutex_lock (&pool->lock);
  int nfd = atomic_load_explicit (&pool->notify_fd, memory_order_relaxed);
  if (pool->draining || pool->destroying || pool->stopped || nfd < 0)
    {
      dead = 1;
    }
  else
    {
      GM_RETRY_EINTR (dup_fd, fcntl (nfd, F_DUPFD_CLOEXEC, 0));
      if (dup_fd < 0)
        saved_err = errno;
    }
  pthread_mutex_unlock (&pool->lock);
  pool_unref (pool);

  if (dead)
    scm_misc_error (fn, "pool has been destroyed", SCM_EOL);
  if (dup_fd < 0)
    return scm_from_int (-saved_err);
  return scm_from_int (dup_fd);
}

static SCM
gm_pool_submit_read_file_x (SCM s_pool, SCM s_path, SCM s_max_bytes)
{
  static const char fn[] = "gm-pool-submit-read-file!";
  pool_assert_live (s_pool, fn);
  int has_limit = (!SCM_UNBNDP (s_max_bytes) && !scm_is_false (s_max_bytes));
  uint64_t limit = has_limit ? scm_to_uint64 (s_max_bytes) : GM_POOL_DEFAULT_MAX_READ;
  char *path = gm_scm_to_c_bytes (s_path, fn, 2);

  gm_job_t *job = alloc_job (GM_OP_READ_FILE);
  if (!job)
    {
      free (path);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  job->path = path;
  job->limit = limit;
  job->flags = has_limit ? GM_READ_FLAG_HAS_LIMIT : 0;
  return scm_from_uint64 (pool_enqueue_from_scm (s_pool, job, fn));
}

static SCM
gm_pool_submit_write_file_x (SCM s_pool, SCM s_path, SCM s_bv,
                             SCM s_start, SCM s_count, SCM s_atomic)
{
  static const char fn[] = "gm-pool-submit-write-file!";
  pool_assert_live (s_pool, fn);
  int atomic_flag = (!SCM_UNBNDP (s_atomic) && scm_is_true (s_atomic)) ? 1 : 0;

  struct pool_owned_ptrs owned = { NULL, NULL, NULL };
  scm_dynwind_begin (0);
  scm_dynwind_unwind_handler (free_owned_ptrs, &owned, SCM_F_WIND_EXPLICITLY);

  /* Convert path BEFORE taking raw bytevector slice so Whippet GC cannot
   * relocate s_bv while src is live, and dynwind frees owned.p1 if slicing throws. */
  owned.p1 = gm_scm_to_c_bytes (s_path, fn, 2);

  const uint8_t *src = NULL;
  size_t count = 0;
  gm_bytevector_slice (s_bv, 3, s_start, s_count, &src, &count, fn);

  if (count > 0)
    {
      owned.buf = (uint8_t *) malloc (count);
      if (!owned.buf)
        {
          scm_remember_upto_here_1 (s_bv);
          scm_misc_error (fn, "out of memory", SCM_EOL);
        }
      memcpy (owned.buf, src, count);
    }
  scm_remember_upto_here_1 (s_bv);

  gm_job_t *job = alloc_job (GM_OP_WRITE_FILE);
  if (!job)
    scm_misc_error (fn, "out of memory", SCM_EOL);

  job->path = owned.p1;
  job->in_buf = owned.buf;
  job->in_len = count;
  job->flags = atomic_flag;
  owned.p1 = NULL;
  owned.buf = NULL;
  scm_dynwind_end ();

  return scm_from_uint64 (pool_enqueue_from_scm (s_pool, job, fn));
}

static SCM
gm_pool_submit_stat_x (SCM s_pool, SCM s_path, SCM s_follow)
{
  static const char fn[] = "gm-pool-submit-stat!";
  pool_assert_live (s_pool, fn);
  int follow = SCM_UNBNDP (s_follow) ? 1 : scm_is_true (s_follow);
  char *path = gm_scm_to_c_bytes (s_path, fn, 2);

  gm_job_t *job = alloc_job (GM_OP_STAT);
  if (!job)
    {
      free (path);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  job->path = path;
  job->flags = follow;
  return scm_from_uint64 (pool_enqueue_from_scm (s_pool, job, fn));
}

static SCM
gm_pool_submit_readdir_x (SCM s_pool, SCM s_path, SCM s_max_bytes)
{
  static const char fn[] = "gm-pool-submit-readdir!";
  pool_assert_live (s_pool, fn);
  int has_limit = (!SCM_UNBNDP (s_max_bytes) && !scm_is_false (s_max_bytes));
  uint64_t limit = has_limit ? scm_to_uint64 (s_max_bytes) : GM_POOL_DEFAULT_MAX_READDIR;
  char *path = gm_scm_to_c_bytes (s_path, fn, 2);

  gm_job_t *job = alloc_job (GM_OP_READDIR);
  if (!job)
    {
      free (path);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  job->path = path;
  job->limit = limit;
  job->flags = has_limit ? GM_READ_FLAG_HAS_LIMIT : 0;
  return scm_from_uint64 (pool_enqueue_from_scm (s_pool, job, fn));
}

static SCM
gm_pool_submit_getaddrinfo_x (SCM s_pool, SCM s_host, SCM s_service)
{
  static const char fn[] = "gm-pool-submit-getaddrinfo!";
  pool_assert_live (s_pool, fn);

  struct pool_owned_ptrs owned = { NULL, NULL, NULL };
  scm_dynwind_begin (0);
  scm_dynwind_unwind_handler (free_owned_ptrs, &owned, SCM_F_WIND_EXPLICITLY);

  owned.p1 = gm_scm_string_to_c_nulfree (s_host, fn, 2);
  if (!SCM_UNBNDP (s_service) && scm_is_true (s_service))
    owned.p2 = gm_scm_string_to_c_nulfree (s_service, fn, 3);

  gm_job_t *job = alloc_job (GM_OP_GETADDRINFO);
  if (!job)
    scm_misc_error (fn, "out of memory", SCM_EOL);

  job->path = owned.p1;
  job->arg2 = owned.p2;
  owned.p1 = NULL;
  owned.p2 = NULL;
  scm_dynwind_end ();

  return scm_from_uint64 (pool_enqueue_from_scm (s_pool, job, fn));
}

static SCM
gm_pool_submit_fsync_x (SCM s_pool, SCM s_target)
{
  static const char fn[] = "gm-pool-submit-fsync!";
  pool_assert_live (s_pool, fn);

  int dup_fd = -1;
  int dup_err = 0;
  char *path = NULL;
  if (scm_is_exact_integer (s_target))
    {
      int raw_fd = scm_to_int (s_target);
      GM_RETRY_EINTR (dup_fd, fcntl (raw_fd, F_DUPFD_CLOEXEC, 0));
      if (dup_fd < 0)
        dup_err = errno;
    }
  else if (scm_is_string (s_target) || scm_is_bytevector (s_target))
    path = gm_scm_to_c_bytes (s_target, fn, 2);
  else
    scm_wrong_type_arg_msg (fn, 2, s_target, "exact integer, string, or bytevector");

  gm_job_t *job = alloc_job (GM_OP_FSYNC);
  if (!job)
    {
      if (dup_fd >= 0)
        close (dup_fd);
      free (path);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  job->fd = dup_fd;
  job->err = dup_err;
  job->path = path;
  return scm_from_uint64 (pool_enqueue_from_scm (s_pool, job, fn));
}

static SCM
gm_pool_submit_sleep_us_x (SCM s_pool, SCM s_usec)
{
  static const char fn[] = "gm-pool-submit-sleep-us!";
  pool_assert_live (s_pool, fn);
  uint64_t usec = scm_to_uint64 (s_usec);

  gm_job_t *job = alloc_job (GM_OP_SLEEP_US);
  if (!job)
    scm_misc_error (fn, "out of memory", SCM_EOL);
  job->limit = usec;
  return scm_from_uint64 (pool_enqueue_from_scm (s_pool, job, fn));
}

static SCM
nul_entries_to_bv_list (const uint8_t *buf, size_t len)
{
  SCM acc = SCM_EOL;
  size_t off = 0;
  while (off < len)
    {
      const char *s = (const char *) (buf + off);
      size_t rem = len - off;
      size_t slen = strnlen (s, rem);
      SCM bv = scm_c_make_bytevector (slen);
      if (slen > 0)
        memcpy (SCM_BYTEVECTOR_CONTENTS (bv), s, slen);
      acc = scm_cons (bv, acc);
      if (slen == rem)
        break;
      off += slen + 1;
    }
  return scm_reverse_x (acc, SCM_EOL);
}

static SCM
nul_entries_to_lossy_utf8_list (const uint8_t *buf, size_t len)
{
  SCM acc = SCM_EOL;
  size_t off = 0;
  while (off < len)
    {
      const char *s = (const char *) (buf + off);
      size_t rem = len - off;
      size_t slen = strnlen (s, rem);
      acc = scm_cons (gm_utf8_to_scm_lossy (s, slen), acc);
      if (slen == rem)
        break;
      off += slen + 1;
    }
  return scm_reverse_x (acc, SCM_EOL);
}

static SCM
op_to_symbol (gm_op_t op)
{
  switch (op)
    {
    case GM_OP_READ_FILE:   return scm_from_utf8_symbol ("read-file");
    case GM_OP_WRITE_FILE:  return scm_from_utf8_symbol ("write-file");
    case GM_OP_STAT:        return scm_from_utf8_symbol ("stat");
    case GM_OP_READDIR:     return scm_from_utf8_symbol ("readdir");
    case GM_OP_GETADDRINFO: return scm_from_utf8_symbol ("getaddrinfo");
    case GM_OP_FSYNC:       return scm_from_utf8_symbol ("fsync");
    case GM_OP_SLEEP_US:    return scm_from_utf8_symbol ("sleep-us");
    }
  return scm_from_utf8_symbol ("unknown");
}

static SCM
gm_pool_poll_x (SCM s_pool)
{
  static const char fn[] = "gm-pool-poll!";
  gm_pool_t *pool = pool_acquire (s_pool, fn);
  if (!pool)
    scm_misc_error (fn, "pool has been destroyed", SCM_EOL);

  pthread_mutex_lock (&pool->lock);
  if (pool->destroying || pool->stopped)
    {
      pthread_mutex_unlock (&pool->lock);
      pool_unref (pool);
      scm_misc_error (fn, "pool has been destroyed", SCM_EOL);
    }
  gm_job_t *job = pool->done_head;
  if (job)
    {
      pool->done_head = job->next;
      if (!pool->done_head)
        pool->done_tail = NULL;
      job->next = NULL;
    }
  if (!pool->done_head)
    {
      int nfd = atomic_load_explicit (&pool->notify_fd, memory_order_relaxed);
      if (nfd >= 0)
        {
          uint64_t tmp = 0;
          ssize_t ignored;
          GM_RETRY_EINTR (ignored, read (nfd, &tmp, sizeof (tmp)));
          (void) ignored;
        }
    }
  pthread_mutex_unlock (&pool->lock);
  pool_unref (pool);

  if (!job)
    return scm_values (scm_list_4 (SCM_BOOL_F, SCM_BOOL_F, scm_from_int (0), SCM_BOOL_F));

  scm_dynwind_begin (0);
  scm_dynwind_unwind_handler (free_job_unwind, job, SCM_F_WIND_EXPLICITLY);

  SCM s_id = scm_from_uint64 (job->id);
  SCM s_op = op_to_symbol (job->op);
  SCM s_err = scm_from_int (job->err);
  SCM s_payload = SCM_BOOL_F;

  if (job->err == 0)
    {
      switch (job->op)
        {
        case GM_OP_READ_FILE:
          {
            SCM bv = scm_c_make_bytevector (job->out_len);
            if (job->out_len > 0 && job->out_buf)
              memcpy (SCM_BYTEVECTOR_CONTENTS (bv), job->out_buf, job->out_len);
            s_payload = bv;
            break;
          }
        case GM_OP_WRITE_FILE:
          s_payload = scm_from_size_t (job->out_len);
          break;
        case GM_OP_STAT:
          {
            const char *tname = "other";
            if (job->stat_out[4] == 1)
              tname = "regular";
            else if (job->stat_out[4] == 2)
              tname = "directory";
            else if (job->stat_out[4] == 3)
              tname = "symlink";
            SCM v = scm_c_make_vector (5, SCM_BOOL_F);
            scm_c_vector_set_x (v, 0, scm_from_int64 (job->stat_out[0]));
            scm_c_vector_set_x (v, 1, scm_from_int64 (job->stat_out[1]));
            scm_c_vector_set_x (v, 2, scm_from_int64 (job->stat_out[2]));
            scm_c_vector_set_x (v, 3, scm_from_int64 (job->stat_out[3]));
            scm_c_vector_set_x (v, 4, scm_from_utf8_symbol (tname));
            s_payload = v;
            break;
          }
        case GM_OP_READDIR:
          s_payload = nul_entries_to_bv_list (job->out_buf, job->out_len);
          break;
        case GM_OP_GETADDRINFO:
          s_payload = nul_entries_to_lossy_utf8_list (job->out_buf, job->out_len);
          break;
        case GM_OP_FSYNC:
        case GM_OP_SLEEP_US:
          s_payload = SCM_BOOL_T;
          break;
        }
    }
  else if (job->op == GM_OP_GETADDRINFO
           && job->flags == GM_ERR_KIND_GAI
           && job->out_buf)
    {
      s_payload = gm_utf8_to_scm_lossy ((const char *) job->out_buf, job->out_len);
    }

  scm_dynwind_end ();
  return scm_values (scm_list_4 (s_id, s_op, s_err, s_payload));
}

static SCM
gm_pool_begin_shutdown_x (SCM s_pool, SCM s_cancel_queued)
{
  scm_assert_foreign_object_type (pool_type, s_pool);
  int cancel_queued = SCM_UNBNDP (s_cancel_queued) ? 1 : scm_is_true (s_cancel_queued);
  gm_pool_t *pool = pool_acquire (s_pool, "gm-pool-begin-shutdown!");
  if (!pool)
    return SCM_BOOL_F;

  int ok = 0;
  pthread_mutex_lock (&pool->lock);
  if (!pool->destroying && !pool->stopped)
    {
      ok = 1;
      pool->draining = 1;
      if (cancel_queued)
        pool->cancel_queued = 1;
      if (atomic_load_explicit (&pool->state, memory_order_relaxed) == GM_POOL_LIVE)
        atomic_store_explicit (&pool->state, GM_POOL_DRAINING, memory_order_release);

      if (pool->cancel_queued && pool->req_head)
        {
          gm_job_t *q = pool->req_head;
          pool->req_head = NULL;
          pool->req_tail = NULL;
          int moved = 0;
          while (q)
            {
              gm_job_t *nxt = q->next;
              q->next = NULL;
              if (q->op == GM_OP_FSYNC && q->fd >= 0)
                {
                  close (q->fd);
                  q->fd = -1;
                }
              free (q->path);
              q->path = NULL;
              free (q->arg2);
              q->arg2 = NULL;
              free (q->in_buf);
              q->in_buf = NULL;
              q->in_len = 0;
              q->err = ECANCELED;
              if (pool->done_tail)
                pool->done_tail->next = q;
              else
                pool->done_head = q;
              pool->done_tail = q;
              moved = 1;
              q = nxt;
            }
          if (moved)
            {
              int nfd = atomic_load_explicit (&pool->notify_fd, memory_order_relaxed);
              if (nfd >= 0)
                {
                  uint64_t one = 1;
                  ssize_t ignored;
                  GM_RETRY_EINTR (ignored, write (nfd, &one, sizeof (one)));
                  (void) ignored;
                }
            }
        }
      pthread_cond_broadcast (&pool->cond);
      pthread_cond_broadcast (&pool->sleep_cond);
    }
  pthread_mutex_unlock (&pool->lock);
  pool_unref (pool);
  return scm_from_bool (ok);
}

static SCM
gm_pool_destroy_impl (SCM s_pool, int close_notify_fd, const char *func_name)
{
  gm_pool_t *pool = pool_acquire (s_pool, func_name);
  if (!pool)
    return scm_from_int (close_notify_fd ? 0 : -1);
  struct pool_destroy_ctx ctx = { pool, close_notify_fd, -1 };
  scm_without_guile (shutdown_pool_noguile, &ctx);
  pool_unref (pool);
  return scm_from_int (close_notify_fd ? 0 : ctx.detached_fd);
}

static SCM
gm_pool_destroy_x (SCM s_pool)
{
  return gm_pool_destroy_impl (s_pool, 1, "gm-pool-destroy!");
}

static SCM
gm_pool_destroy_detach_fd_x (SCM s_pool)
{
  return gm_pool_destroy_impl (s_pool, 0, "gm-pool-destroy-detach-fd!");
}

void
gm_init_pool (void)
{
  if (!pool_type_init)
    {
      pool_type = scm_permanent_object (
        scm_make_foreign_object_type (scm_from_utf8_symbol ("<gm-pool>"),
                                      scm_list_1 (scm_from_utf8_symbol ("handle")),
                                      pool_finalizer));
      scm_gc_register_root (&pool_type);
      pool_type_init = 1;
    }

  GM_DEF_GSUBR ("gm-pool-create", 0, 1, 0, gm_pool_create);
  GM_DEF_GSUBR ("gm-pool?", 1, 0, 0, gm_pool_p);
  GM_DEF_GSUBR ("gm-pool-notify-fd", 1, 0, 0, gm_pool_notify_fd);
  GM_DEF_GSUBR ("gm-pool-dup-notify-fd", 1, 0, 0, gm_pool_dup_notify_fd);
  GM_DEF_GSUBR ("gm-pool-submit-read-file!", 2, 1, 0, gm_pool_submit_read_file_x);
  GM_DEF_GSUBR ("gm-pool-submit-write-file!", 3, 3, 0, gm_pool_submit_write_file_x);
  GM_DEF_GSUBR ("gm-pool-submit-stat!", 2, 1, 0, gm_pool_submit_stat_x);
  GM_DEF_GSUBR ("gm-pool-submit-readdir!", 2, 1, 0, gm_pool_submit_readdir_x);
  GM_DEF_GSUBR ("gm-pool-submit-getaddrinfo!", 2, 1, 0, gm_pool_submit_getaddrinfo_x);
  GM_DEF_GSUBR ("gm-pool-submit-fsync!", 2, 0, 0, gm_pool_submit_fsync_x);
  GM_DEF_GSUBR ("gm-pool-submit-sleep-us!", 2, 0, 0, gm_pool_submit_sleep_us_x);
  GM_DEF_GSUBR ("gm-pool-poll!", 1, 0, 0, gm_pool_poll_x);
  GM_DEF_GSUBR ("gm-pool-begin-shutdown!", 1, 1, 0, gm_pool_begin_shutdown_x);
  GM_DEF_GSUBR ("gm-pool-destroy!", 1, 0, 0, gm_pool_destroy_x);
  GM_DEF_GSUBR ("gm-pool-destroy-detach-fd!", 1, 0, 0, gm_pool_destroy_detach_fd_x);
}
