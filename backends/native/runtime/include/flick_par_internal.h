/* Internal shared definitions between par_scope.c and par_stream.c (#2540). */
#ifndef FLICK_PAR_INTERNAL_H
#define FLICK_PAR_INTERNAL_H

#include "flick_native.h"
#include "flick_native_par.h"

#ifndef __wasm__

enum {
    FLICK_ST_RANGE = 0u,
    FLICK_ST_FILTER = 1u,
    FLICK_ST_MAP_PAR = 2u,
    FLICK_ST_MAP = 3u,
    FLICK_ST_QUEUE = 4u,
    FLICK_QUEUE_BATCH = 256u,
    FLICK_PAR_MAX_WORKERS = 64u
};

typedef void (*flick_par_job_fn)(void *arg);
int flick_par_worker_spawn_one(flick_par_job_fn fn, void *arg, int allow_spawn);

struct flick_par_stream {
    flick_header_t header;
    uint32_t kind, out_is_ptr;
    int32_t lo, hi, concurrency, unordered;
    flick_par_stream_t *src;
    void *closure_ptr;
    void *queue_ptr;
    flick_par_pred_fn pred_fn;
    flick_par_map_fn map_fn;
};

typedef struct flick_par_pool flick_par_pool_t;
typedef struct flick_par_iter {
    flick_par_stream_t *node;
    int64_t cur, end;
    struct flick_par_iter *up;
    flick_par_pool_t *pool;
    size_t batch_pos, batch_len;
    uint64_t batch[FLICK_QUEUE_BATCH];
} flick_par_iter_t;

/* Pulls up to `max_n` elements in one lock; returns 0 on EOF, (size_t)-1 on error. */
size_t flick_par_queue_take_batch(
    flick_par_queue_t *q,
    uint64_t *dst,
    size_t max_n,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out
);
uint32_t flick_par_queue_elem_is_ptr(const flick_par_queue_t *q);

flick_par_iter_t *flick_par_iter_open(flick_par_stream_t *node);
int flick_par_iter_next(
    flick_par_iter_t *it,
    uint64_t *val_out,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out
);
void flick_par_iter_close(flick_par_iter_t *it);

flick_par_pool_t *flick_par_pool_open(flick_par_stream_t *node);
int flick_par_pool_next(
    flick_par_pool_t *p,
    uint64_t *val_out,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out
);
void flick_par_pool_close(flick_par_pool_t *p);

#endif
#endif
