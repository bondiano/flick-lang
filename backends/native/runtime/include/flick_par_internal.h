/* Internal shared definitions between par_scope.c and par_stream.c (#2540). */
#ifndef FLICK_PAR_INTERNAL_H
#define FLICK_PAR_INTERNAL_H

#include "flick_native.h"
#include "flick_native_par.h"

#ifndef __wasm__
#include <pthread.h>

enum {
    FLICK_ST_RANGE = 0u,
    FLICK_ST_FILTER = 1u,
    FLICK_ST_MAP_PAR = 2u,
    FLICK_ST_MAP = 3u,
    FLICK_ST_QUEUE = 4u,
    FLICK_ST_EMPTY = 5u,
    FLICK_ST_NEVER = 6u,
    FLICK_ST_SINGLE = 7u,
    FLICK_ST_FAIL = 8u,
    FLICK_ST_ARRAY = 9u,
    FLICK_ST_SEQ = 10u,
    FLICK_ST_DROP = 11u,
    FLICK_ST_TAKE = 12u,
    FLICK_ST_SCAN = 13u,
    FLICK_ST_COLLECT = 14u,
    FLICK_ST_CONCAT = 15u,
    FLICK_ST_ZIP = 16u,
    FLICK_ST_ON_START = 17u,
    FLICK_ST_ON_FIRST = 18u,
    FLICK_ST_ON_ERROR = 19u,
    FLICK_ST_ON_EXIT = 20u,
    FLICK_ST_ENSURING = 21u,
    FLICK_ST_CATCH = 22u,
    FLICK_ST_ACQ_REL = 23u,
    FLICK_ST_MERGE = 24u,
    FLICK_ST_RACE = 25u,
    FLICK_ST_FLAT_MAP_PAR = 26u,
    FLICK_ST_GROUP_BY_KEY = 27u,
    FLICK_ST_BROADCAST = 28u,
    FLICK_QUEUE_BATCH = 256u,
    FLICK_PAR_MAX_WORKERS = 64u
};

typedef void (*flick_par_job_fn)(void *arg);
void flick_rc_flush_tls_stats(void);
int flick_par_worker_spawn_one(flick_par_job_fn fn, void *arg, int allow_spawn);
int32_t flick_par_fiber_wait_cond_interruptible(pthread_cond_t *cv, pthread_mutex_t *mu);
void *flick_par_array_from_bits(
    const uint64_t *items,
    uint32_t len,
    uint32_t elem_size,
    uint32_t elem_kind,
    flick_elem_fn elem_drop,
    flick_elem_fn elem_ret,
    flick_elem_box_fn elem_box,
    flick_elem_unbox_fn elem_unbox
);
void flick_par_queue_grow_locked(flick_par_queue_t *q, size_t need);
void flick_par_queue_pump_waiters_locked(flick_par_queue_t *q);

typedef struct sched_inst sched_inst_t;
typedef struct sched_step_out {
    uint64_t out;
    uint32_t out_is_ptr;
    void *delay;
    int32_t done;
} sched_step_out_t;
sched_inst_t *flick_sched_inst_new(void *sched_raw);
void flick_sched_inst_free(sched_inst_t *inst);
sched_step_out_t flick_sched_inst_step(sched_inst_t *inst, double now, uint64_t inp, uint32_t inp_ptr);

typedef struct flick_queue_offer_waiter {
    uint64_t val_bits;
    int32_t accepted;
    int32_t linked;
    struct flick_queue_offer_waiter *prev;
    struct flick_queue_offer_waiter *next;
} flick_queue_offer_waiter_t;

struct flick_par_queue {
    flick_header_t header;
    uint64_t *ring;
    size_t cap, head, tail, count;
    uint32_t elem_is_ptr;
    int32_t bounded, strategy, ended, failed, shutdown_flag;
    int32_t waiters_empty, waiters_full;
    uint64_t err_bits;
    uint32_t err_flags;
    flick_queue_offer_waiter_t *offer_head;
    flick_queue_offer_waiter_t *offer_tail;
    pthread_mutex_t mu;
    pthread_cond_t cv_not_empty, cv_not_full;
};
void *flick_par_exit_static(int32_t code);
void *flick_svc_ctx_empty(void);
void *flick_svc_ctx_single(void *tag_utf16, void *impl_ptr);
void *flick_svc_ctx_lookup_utf16(const void *ctx_raw, const void *tag_utf16);
int32_t flick_dyn_try_run_inherited(
    void *parent_top,
    void *svc_ctx,
    void *memo_map,
    void (*fn)(void *),
    void *ctx,
    uint64_t *err_bits_out,
    uint32_t *err_flags_out
);
int32_t flick_par_unint_delta(int32_t delta);
void *flick_par_scope_open_detached(void);
void flick_par_scope_close_detached(void *scope_ptr, void *exit_obj);
void flick_par_scope_add_post_close(void *scope_ptr, flick_par_close_fn fn, void *closure_ptr);
int32_t flick_par_scope_add_child(void *scope_ptr, flick_par_close_fn fn, void *closure_ptr);
void flick_dyn_discard_signal(uint64_t bits, uint32_t flags);
void *flick_par_cause_join_body_fin(const void *body_ptr, const void *fin_ptr);

typedef struct arena_slot { uint64_t bits; uint32_t is_ptr; } arena_slot_t;

typedef struct flick_par_arena {
    flick_header_t header;
    pthread_mutex_t mu;
    arena_slot_t *slots;
    uint32_t len, cap;
    int32_t closed;
    uint8_t *block;
    int64_t budget;
    int64_t offset;
    int64_t requests;
} flick_par_arena_t;

void *flick_par_arena_make_detached(void);

typedef struct flick_cause_reason {
    flick_header_t header;
    int32_t kind; /* 1=FAIL, 2=INT, 3=DIE */
    uint32_t is_ptr;
    uint64_t bits;
    double fiber_id;
    int32_t has_fiber_id;
    void *frame;
} flick_cause_reason_t;

typedef struct flick_par_exit {
    flick_header_t header;
    int32_t code; /* 0=OK, 1=FAIL, 2=INT, 3=DIE, 4=EMPTY_CAUSE, 5=MULTI_CAUSE */
    uint32_t is_ptr;
    uint64_t bits;
    uint32_t reason_len;
    flick_cause_reason_t **reasons;
    double fiber_id;
    int32_t has_fiber_id;
    void *frame;
} flick_par_exit_t;

flick_cause_reason_t *flick_par_cause_reason_alloc(
    int32_t kind, uint64_t bits, uint32_t is_ptr, int32_t has_fid, double fid
);
void *flick_par_cause_from_thrown(uint64_t eb, uint32_t ef);

typedef struct flick_par_cancel {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t cancelled;
} flick_par_cancel_t;

struct flick_par_stream {
    flick_header_t header;
    uint32_t kind, out_is_ptr;
    int32_t lo, hi, concurrency, unordered;
    flick_par_stream_t *src;
    flick_par_stream_t *src2;
    void *closure_ptr;
    void *closure2;
    void *queue_ptr;
    void *aux_ptr;
    flick_par_pred_fn pred_fn;
    flick_par_map_fn map_fn;
    void *fn1;
    void *fn2;
    int64_t count_n;
    uint64_t init_bits;
    uint32_t extra_flags;
    uint32_t elem_size;
    uint32_t elem_kind;
    void *elem_drop;
    void *elem_ret;
    void *elem_box;
    void *elem_unbox;
};

typedef struct flick_par_pool flick_par_pool_t;
typedef struct flick_par_iter {
    flick_par_stream_t *node;
    int64_t cur, end;
    struct flick_par_iter *up;
    flick_par_pool_t *pool;
    void *ext;
    flick_par_cancel_t *cancel;
    size_t batch_pos, batch_len;
    uint64_t batch[FLICK_QUEUE_BATCH];
} flick_par_iter_t;

flick_par_stream_t *flick_par_stream_alloc(uint32_t kind);
flick_par_iter_t *flick_par_iter_open_cancel(flick_par_stream_t *node, flick_par_cancel_t *cancel);
void flick_par_cancel_init(flick_par_cancel_t *c);
void flick_par_cancel_fire(flick_par_cancel_t *c);
void flick_par_cancel_destroy(flick_par_cancel_t *c);
void flick_par_stream_ext_open(flick_par_iter_t *it);
int flick_par_stream_ext_next(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out
);
void flick_par_stream_ext_close(flick_par_iter_t *it);
void flick_par_stream_hook_open(flick_par_iter_t *it);
int flick_par_stream_hook_next(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out
);
void flick_par_stream_hook_close(flick_par_iter_t *it);
void flick_par_stream_par_open(flick_par_iter_t *it);
int flick_par_stream_par_next(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out
);
void flick_par_stream_par_close(flick_par_iter_t *it);
void flick_par_stream_bcast_open(flick_par_iter_t *it);
int flick_par_stream_bcast_next(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out
);
void flick_par_stream_bcast_close(flick_par_iter_t *it);
int flick_par_stream_iter_next_safe(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_flags_out
);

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
size_t flick_par_pool_next_batch(
    flick_par_pool_t *p,
    uint64_t *dst,
    size_t max_n,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out
);
void flick_par_pool_close(flick_par_pool_t *p);

#endif
#endif
