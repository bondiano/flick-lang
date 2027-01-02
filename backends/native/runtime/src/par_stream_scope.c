/* Scoped POSIX stream combinators: broadcast, partition, and to_queue (`par_stream_scope.c`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

typedef int32_t (*st_part_fn)(void *cl, uint64_t elem, uint64_t *out_val);

static void sc_rel(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) flick_rc_release((flick_header_t *)(uintptr_t)bits);
}
static uint64_t sc_ret(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    return bits;
}

typedef struct sc_env { void *top, *svc, *memo; } sc_env_t;

static sc_env_t sc_capture_env(void) {
    sc_env_t e = { flick_dyn_top_get(), flick_dyn_snapshot_services(), flick_dyn_current_memo() };
    if (e.svc != NULL) (void)flick_rc_retain((flick_header_t *)e.svc);
    if (e.memo != NULL) (void)flick_rc_retain((flick_header_t *)e.memo);
    return e;
}
static void sc_release_env(sc_env_t *e) {
    if (e->svc != NULL) { flick_rc_release((flick_header_t *)e->svc); e->svc = NULL; }
    if (e->memo != NULL) { flick_rc_release((flick_header_t *)e->memo); e->memo = NULL; }
}

typedef struct bcast_hub {
    flick_header_t header;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    uint64_t *items;
    size_t len, cap;
    int32_t done, failed, joined, replay;
    uint64_t err_bits;
    uint32_t err_flags, elem_is_ptr;
    flick_par_cancel_t cancel;
    flick_par_stream_t *src;
    sc_env_t env;
    pthread_t th;
} bcast_hub_t;

static void bcast_join(bcast_hub_t *h) {
    pthread_mutex_lock(&h->mu);
    int need = !h->joined;
    h->joined = 1;
    pthread_mutex_unlock(&h->mu);
    if (need) { flick_par_cancel_fire(&h->cancel); (void)pthread_join(h->th, NULL); }
}

static void bcast_scope_close(void *cl, void *exit_obj) {
    (void)exit_obj;
    bcast_hub_t *h = (bcast_hub_t *)cl;
    bcast_join(h);
}

static void drop_bcast_hub(flick_header_t *hdr) {
    bcast_hub_t *h = (bcast_hub_t *)hdr;
    bcast_join(h);
    for (size_t i = 0u; i < h->len; ++i) sc_rel(h->items[i], h->elem_is_ptr);
    free(h->items);
    if (h->failed) sc_rel(h->err_bits, h->err_flags);
    if (h->src != NULL) flick_rc_release(&h->src->header);
    flick_par_cancel_destroy(&h->cancel);
    pthread_cond_destroy(&h->cv);
    pthread_mutex_destroy(&h->mu);
}

static void bcast_body(void *raw) {
    bcast_hub_t *h = (bcast_hub_t *)raw;
    flick_par_iter_t *it = flick_par_iter_open_cancel(h->src, &h->cancel);
    uint64_t eb = 0u; uint32_t ef = 0u; int failed = 0;
    for (;;) {
        if (__atomic_load_n(&h->cancel.cancelled, __ATOMIC_ACQUIRE) != 0) break;
        uint64_t val = 0u;
        int rc = flick_par_stream_iter_next_safe(it, &val, &eb, &ef);
        if (rc == 0) break;
        if (rc < 0) { failed = 1; break; }
        pthread_mutex_lock(&h->mu);
        if (h->len >= h->cap) { h->cap = h->cap == 0u ? 16u : h->cap * 2u; h->items = (uint64_t *)realloc(h->items, h->cap * sizeof(uint64_t)); if (h->items == NULL) abort(); }
        h->items[h->len++] = val;
        pthread_cond_broadcast(&h->cv);
        pthread_mutex_unlock(&h->mu);
    }
    flick_par_iter_close(it);
    pthread_mutex_lock(&h->mu);
    h->done = 1;
    if (failed) { h->failed = 1; h->err_bits = eb; h->err_flags = ef; }
    pthread_cond_broadcast(&h->cv);
    pthread_mutex_unlock(&h->mu);
}

static void *bcast_thread(void *raw) {
    bcast_hub_t *h = (bcast_hub_t *)raw;
    uint64_t eb = 0u; uint32_t ef = 0u;
    if (flick_dyn_try_run_inherited(h->env.top, h->env.svc, h->env.memo, bcast_body, h, &eb, &ef) != 0) {
        pthread_mutex_lock(&h->mu); h->done = 1; h->failed = 1; h->err_bits = eb; h->err_flags = ef;
        pthread_cond_broadcast(&h->cv); pthread_mutex_unlock(&h->mu);
    }
    sc_release_env(&h->env);
    return NULL;
}

flick_par_stream_t *flick_par_stream_broadcast(flick_par_stream_t *src, int32_t cap, int32_t strategy, int32_t replay) {
    (void)cap; (void)strategy;
    flick_rc_enable_mt();
    bcast_hub_t *h = (bcast_hub_t *)flick_rc_alloc((uint32_t)sizeof(bcast_hub_t), (uint16_t)FLICK_TAG_FOREIGN, drop_bcast_hub);
    if (h == NULL) abort();
    memset((uint8_t *)h + sizeof(flick_header_t), 0, sizeof(bcast_hub_t) - sizeof(flick_header_t));
    pthread_mutex_init(&h->mu, NULL); pthread_cond_init(&h->cv, NULL);
    flick_par_cancel_init(&h->cancel);
    h->replay = replay;
    h->elem_is_ptr = src != NULL ? src->out_is_ptr : 0u;
    h->src = src; h->env = sc_capture_env();
    if (pthread_create(&h->th, NULL, bcast_thread, h) != 0) abort();
    void *scope = flick_par_scope_current();
    if (scope != NULL) { (void)flick_rc_retain(&h->header); flick_par_scope_add_close(scope, bcast_scope_close, h); }
    flick_par_stream_t *out = flick_par_stream_alloc(FLICK_ST_BROADCAST);
    out->aux_ptr = h; out->out_is_ptr = h->elem_is_ptr;
    return out;
}

void flick_par_stream_bcast_open(flick_par_iter_t *it) {
    bcast_hub_t *h = (bcast_hub_t *)it->node->aux_ptr;
    size_t *pos = (size_t *)malloc(sizeof(size_t));
    if (pos == NULL) abort();
    pthread_mutex_lock(&h->mu);
    if (h->replay > 0 && h->len > (size_t)h->replay) *pos = h->len - (size_t)h->replay;
    else if (h->replay == 0) *pos = h->len;
    else *pos = 0u;
    pthread_mutex_unlock(&h->mu);
    it->ext = pos;
}

int flick_par_stream_bcast_next(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out
) {
    bcast_hub_t *h = (bcast_hub_t *)it->node->aux_ptr;
    size_t *pos = (size_t *)it->ext;
    pthread_mutex_lock(&h->mu);
    if (*pos >= h->len && !h->done) {
        flick_par_pool_enter_blocking();
        while (*pos >= h->len && !h->done) pthread_cond_wait(&h->cv, &h->mu);
        flick_par_pool_leave_blocking();
    }
    if (*pos < h->len) {
        uint64_t v = sc_ret(h->items[(*pos)++], h->elem_is_ptr);
        pthread_mutex_unlock(&h->mu);
        *val_out = v; return 1;
    }
    int failed = h->failed;
    uint64_t eb = failed ? sc_ret(h->err_bits, h->err_flags) : 0u;
    uint32_t ef = h->err_flags;
    pthread_mutex_unlock(&h->mu);
    if (failed) { *err_out = eb; *err_is_ptr_out = ef; return -1; }
    return 0;
}

void flick_par_stream_bcast_close(flick_par_iter_t *it) {
    if (it->ext != NULL) { free(it->ext); it->ext = NULL; }
}

typedef struct scoped_pump {
    flick_header_t header;
    flick_par_stream_t *src;
    flick_par_queue_t *q1, *q2;
    st_part_fn part_fn;
    void *part_cl;
    uint32_t ok_ip, err_ip;
    flick_par_cancel_t cancel;
    sc_env_t env;
    pthread_t th;
    pthread_mutex_t mu;
    int32_t joined;
} scoped_pump_t;

static void scoped_pump_join(scoped_pump_t *p) {
    pthread_mutex_lock(&p->mu);
    int need = !p->joined; p->joined = 1;
    pthread_mutex_unlock(&p->mu);
    if (need) {
        flick_par_cancel_fire(&p->cancel);
        if (p->q1 != NULL) (void)flick_par_queue_shutdown(p->q1);
        if (p->q2 != NULL) (void)flick_par_queue_shutdown(p->q2);
        (void)pthread_join(p->th, NULL);
    }
}

static void scoped_pump_close(void *cl, void *exit_obj) {
    (void)exit_obj;
    scoped_pump_t *p = (scoped_pump_t *)cl;
    scoped_pump_join(p);
}

static void drop_scoped_pump(flick_header_t *hdr) {
    scoped_pump_t *p = (scoped_pump_t *)hdr;
    scoped_pump_join(p);
    if (p->src != NULL) flick_rc_release(&p->src->header);
    if (p->q1 != NULL) flick_rc_release(&p->q1->header);
    if (p->q2 != NULL) flick_rc_release(&p->q2->header);
    if (p->part_cl != NULL) flick_rc_release((flick_header_t *)p->part_cl);
    flick_par_cancel_destroy(&p->cancel);
    pthread_mutex_destroy(&p->mu);
}

typedef struct part_ctx { st_part_fn fn; void *cl; uint64_t elem, out_val; int32_t is_ok; } part_ctx_t;
static void part_tramp(void *raw) { part_ctx_t *c = (part_ctx_t *)raw; c->is_ok = c->fn(c->cl, c->elem, &c->out_val); }

static void scoped_pump_body(void *raw) {
    scoped_pump_t *p = (scoped_pump_t *)raw;
    flick_par_iter_t *it = flick_par_iter_open_cancel(p->src, &p->cancel);
    uint64_t eb = 0u; uint32_t ef = 0u; int failed = 0;
    for (;;) {
        if (__atomic_load_n(&p->cancel.cancelled, __ATOMIC_ACQUIRE) != 0) break;
        uint64_t elem = 0u;
        int rc = flick_par_stream_iter_next_safe(it, &elem, &eb, &ef);
        if (rc == 0) break;
        if (rc < 0) { failed = 1; break; }
        if (p->part_fn != NULL) {
            part_ctx_t pc = { p->part_fn, p->part_cl, elem, 0u, 0 };
            if (flick_err_try_call(part_tramp, &pc, &eb, &ef) != 0) { failed = 1; break; }
            if (pc.is_ok != 0) { if (!flick_par_queue_offer(p->q1, pc.out_val)) sc_rel(pc.out_val, p->ok_ip); }
            else { if (!flick_par_queue_offer(p->q2, pc.out_val)) sc_rel(pc.out_val, p->err_ip); }
        } else {
            if (!flick_par_queue_offer(p->q1, elem)) { sc_rel(elem, p->src->out_is_ptr); break; }
        }
    }
    flick_par_iter_close(it);
    if (failed) {
        if (p->q2 != NULL) (void)flick_par_queue_fail(p->q2, sc_ret(eb, ef), ef);
        (void)flick_par_queue_fail(p->q1, eb, ef);
    } else {
        (void)flick_par_queue_end(p->q1);
        if (p->q2 != NULL) (void)flick_par_queue_end(p->q2);
    }
}

static void *scoped_pump_thread(void *raw) {
    scoped_pump_t *p = (scoped_pump_t *)raw;
    uint64_t eb = 0u; uint32_t ef = 0u;
    if (flick_dyn_try_run_inherited(p->env.top, p->env.svc, p->env.memo, scoped_pump_body, p, &eb, &ef) != 0) {
        if (p->q2 != NULL) (void)flick_par_queue_fail(p->q2, sc_ret(eb, ef), ef);
        (void)flick_par_queue_fail(p->q1, eb, ef);
    }
    sc_release_env(&p->env);
    return NULL;
}

static void start_scoped_pump(scoped_pump_t *p) {
    if (pthread_create(&p->th, NULL, scoped_pump_thread, p) != 0) abort();
    void *scope = flick_par_scope_current();
    if (scope != NULL) flick_par_scope_add_close(scope, scoped_pump_close, p);
    else { (void)pthread_detach(p->th); p->joined = 1; }
}

flick_par_queue_t *flick_par_stream_to_queue(flick_par_stream_t *src, int32_t has_cap, int32_t cap, int32_t strategy) {
    flick_rc_enable_mt();
    flick_par_queue_t *q = flick_par_queue_make(has_cap, cap, strategy, src != NULL ? src->out_is_ptr : 0u);
    scoped_pump_t *p = (scoped_pump_t *)flick_rc_alloc((uint32_t)sizeof(scoped_pump_t), (uint16_t)FLICK_TAG_FOREIGN, drop_scoped_pump);
    if (p == NULL) abort();
    memset((uint8_t *)p + sizeof(flick_header_t), 0, sizeof(scoped_pump_t) - sizeof(flick_header_t));
    pthread_mutex_init(&p->mu, NULL); flick_par_cancel_init(&p->cancel);
    p->src = src; p->q1 = (flick_par_queue_t *)flick_rc_retain(&q->header); p->env = sc_capture_env();
    start_scoped_pump(p);
    return q;
}

void flick_par_stream_partition(
    flick_par_stream_t *src, void *part_fn, void *part_cl,
    uint32_t ok_ip, uint32_t err_ip,
    flick_par_stream_t **ok_out, flick_par_stream_t **err_out
) {
    flick_rc_enable_mt();
    flick_par_queue_t *q1 = flick_par_queue_unbounded(ok_ip & 1u);
    flick_par_queue_t *q2 = flick_par_queue_unbounded(err_ip & 1u);
    scoped_pump_t *p = (scoped_pump_t *)flick_rc_alloc((uint32_t)sizeof(scoped_pump_t), (uint16_t)FLICK_TAG_FOREIGN, drop_scoped_pump);
    if (p == NULL) abort();
    memset((uint8_t *)p + sizeof(flick_header_t), 0, sizeof(scoped_pump_t) - sizeof(flick_header_t));
    pthread_mutex_init(&p->mu, NULL); flick_par_cancel_init(&p->cancel);
    p->src = src;
    p->q1 = (flick_par_queue_t *)flick_rc_retain(&q1->header);
    p->q2 = (flick_par_queue_t *)flick_rc_retain(&q2->header);
    p->part_fn = (st_part_fn)(uintptr_t)part_fn; p->part_cl = part_cl;
    p->ok_ip = ok_ip & 1u; p->err_ip = err_ip & 1u; p->env = sc_capture_env();
    start_scoped_pump(p);
    *ok_out = flick_par_stream_from_queue(q1);
    *err_out = flick_par_stream_from_queue(q2);
}
#endif
