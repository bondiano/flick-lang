/*
 * POSIX dynamic effect handler stack and service/layer dispatch (`par_dyn_eff.c`).
 *
 * Handles `Tail`, `Abort`, and tail-or-abort `Control` effect handlers plus
 * `Layer`-provided service contexts directly on the C stack, unwinding through
 * `flick_err_try_call` (`par_scope.c`) so scopes and `Effect.Errors` combinators
 * clean up in exact LIFO order.
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_dict.h"
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

typedef struct flick_svc_entry {
    flick_utf16_t *tag;
    flick_header_t *impl;
} flick_svc_entry_t;

typedef struct flick_svc_ctx {
    flick_header_t header;
    uint32_t len;
    flick_svc_entry_t *entries;
} flick_svc_ctx_t;

static void drop_svc_ctx(flick_header_t *hdr) {
    flick_svc_ctx_t *c = (flick_svc_ctx_t *)hdr;
    if (c->entries != NULL) {
        for (uint32_t i = 0u; i < c->len; ++i) {
            if (c->entries[i].tag != NULL) flick_rc_release(&c->entries[i].tag->header);
            if (c->entries[i].impl != NULL) flick_rc_release(c->entries[i].impl);
        }
        free(c->entries);
        c->entries = NULL;
    }
}

void *flick_svc_ctx_empty(void) {
    flick_svc_ctx_t *c = (flick_svc_ctx_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_svc_ctx_t), (uint16_t)FLICK_TAG_FOREIGN, drop_svc_ctx);
    if (c == NULL) abort();
    c->len = 0u;
    c->entries = NULL;
    return c;
}

void *flick_svc_ctx_single(void *tag_raw, void *impl_raw) {
    flick_utf16_t *tag = (flick_utf16_t *)tag_raw;
    flick_header_t *impl = (flick_header_t *)impl_raw;
    flick_svc_ctx_t *c = (flick_svc_ctx_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_svc_ctx_t), (uint16_t)FLICK_TAG_FOREIGN, drop_svc_ctx);
    if (c == NULL) abort();
    c->entries = (flick_svc_entry_t *)malloc(sizeof(flick_svc_entry_t));
    if (c->entries == NULL) abort();
    c->len = 1u;
    c->entries[0].tag = tag;
    c->entries[0].impl = impl;
    if (tag != NULL) (void)flick_rc_retain(&tag->header);
    if (impl != NULL) (void)flick_rc_retain(impl);
    return c;
}

void *flick_svc_ctx_merge(void *a_raw, void *b_raw) {
    const flick_svc_ctx_t *a = (const flick_svc_ctx_t *)a_raw;
    const flick_svc_ctx_t *b = (const flick_svc_ctx_t *)b_raw;
    uint32_t na = a != NULL ? a->len : 0u;
    uint32_t nb = b != NULL ? b->len : 0u;
    flick_svc_ctx_t *out = (flick_svc_ctx_t *)flick_svc_ctx_empty();
    if (na + nb == 0u) return out;
    out->entries = (flick_svc_entry_t *)malloc((size_t)(na + nb) * sizeof(flick_svc_entry_t));
    if (out->entries == NULL) abort();
    out->len = na + nb;
    for (uint32_t i = 0u; i < na; ++i) {
        out->entries[i] = a->entries[i];
        if (out->entries[i].tag != NULL) (void)flick_rc_retain(&out->entries[i].tag->header);
        if (out->entries[i].impl != NULL) (void)flick_rc_retain(out->entries[i].impl);
    }
    for (uint32_t i = 0u; i < nb; ++i) {
        out->entries[na + i] = b->entries[i];
        if (out->entries[na + i].tag != NULL) (void)flick_rc_retain(&out->entries[na + i].tag->header);
        if (out->entries[na + i].impl != NULL) (void)flick_rc_retain(out->entries[na + i].impl);
    }
    return out;
}

static int utf16_eq_ascii(const flick_utf16_t *u, const char *s) {
    if (u == NULL || s == NULL) return 0;
    size_t slen = strlen(s);
    if ((size_t)u->len != slen) return 0;
    for (size_t i = 0u; i < slen; ++i) {
        if (u->units[i] != (uint16_t)(unsigned char)s[i]) return 0;
    }
    return 1;
}

void *flick_svc_ctx_lookup(const void *ctx_raw, const char *effect_utf8) {
    const flick_svc_ctx_t *c = (const flick_svc_ctx_t *)ctx_raw;
    if (c == NULL || effect_utf8 == NULL) return NULL;
    for (uint32_t i = c->len; i > 0u; --i) {
        if (utf16_eq_ascii(c->entries[i - 1u].tag, effect_utf8)) {
            return c->entries[i - 1u].impl;
        }
    }
    return NULL;
}

void *flick_svc_ctx_lookup_utf16(const void *ctx_raw, const void *tag_raw) {
    const flick_svc_ctx_t *c = (const flick_svc_ctx_t *)ctx_raw;
    const flick_utf16_t *tag = (const flick_utf16_t *)tag_raw;
    if (c == NULL || tag == NULL) return NULL;
    for (uint32_t i = c->len; i > 0u; --i) {
        const flick_utf16_t *t = c->entries[i - 1u].tag;
        if (t != NULL && t->len == tag->len
            && memcmp(t->units, tag->units, (size_t)t->len * sizeof(uint16_t)) == 0) {
            flick_header_t *impl = c->entries[i - 1u].impl;
            if (impl != NULL) (void)flick_rc_retain(impl);
            return impl;
        }
    }
    return NULL;
}

#define FLICK_DYN_MAX_ARGS 16

typedef struct flick_dyn_frame {
    struct flick_dyn_frame *prev;
    pthread_t owner_tid;
    int32_t is_service_ctx;
    const flick_dyn_op_entry_t *entries;
    int32_t entry_count;
    void *svc_ctx;
    void *memo_map;
} flick_dyn_frame_t;

typedef struct flick_dyn_abort {
    void *target_frame;
    int32_t arm_idx; /* >= 0 for Abort arm; -1 for ControlTailOrAbort final result */
    int32_t nargs;
    void *args[FLICK_DYN_MAX_ARGS];
} flick_dyn_abort_t;

typedef struct flick_dyn_arm_fail {
    void *target_frame;
    uint64_t err_bits;
    uint32_t err_flags;
} flick_dyn_arm_fail_t;

static void *closure_entry_ptr(void *cl) {
    const uint8_t *base = (const uint8_t *)cl;
    size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
    return *(void *const *)(base + off);
}

void *flick_dyn_call_thunk0(void *cl) {
    if (cl == NULL) return NULL;
    typedef void *(*thunk0_fn)(void *);
    thunk0_fn fn = (thunk0_fn)(uintptr_t)closure_entry_ptr(cl);
    return fn(cl);
}

void *flick_dyn_call_unary1(void *cl, void *arg) {
    if (cl == NULL) return NULL;
    typedef void *(*unary1_fn)(void *, void *);
    unary1_fn fn = (unary1_fn)(uintptr_t)closure_entry_ptr(cl);
    return fn(cl, arg);
}

void *flick_dyn_call_curried(void *cl, void *const *args, int32_t nargs) {
    if (cl == NULL) return NULL;
    if (nargs <= 0) {
        return flick_dyn_call_thunk0(cl);
    }
    void *cur = cl;
    for (int32_t i = 0; i < nargs; ++i) {
        void *next = flick_dyn_call_unary1(cur, args[i]);
        if (i > 0 && cur != NULL) {
            flick_rc_release((flick_header_t *)cur);
        }
        cur = next;
    }
    return cur;
}

typedef struct tail_arm_ctx {
    flick_dyn_op_fn fn;
    void *env;
    void *const *args;
    int32_t nargs;
    void *frame_ptr;
    void *out;
} tail_arm_ctx_t;

static void tail_arm_tramp(void *raw) {
    tail_arm_ctx_t *c = (tail_arm_ctx_t *)raw;
    c->out = c->fn(c->env, c->args, c->nargs, c->frame_ptr);
}

typedef struct svc_call_ctx {
    void *method_cl;
    void *const *args;
    int32_t nargs;
    void *out;
} svc_call_ctx_t;

static void svc_call_tramp(void *raw) {
    svc_call_ctx_t *c = (svc_call_ctx_t *)raw;
    c->out = flick_dyn_call_curried(c->method_cl, c->args, c->nargs);
}

void flick_dyn_control_abort(void *frame_ptr, void *boxed_result) {
    flick_dyn_abort_t *ab = (flick_dyn_abort_t *)malloc(sizeof(flick_dyn_abort_t));
    if (ab == NULL) abort();
    ab->target_frame = frame_ptr;
    ab->arm_idx = -1;
    ab->nargs = 1;
    ab->args[0] = boxed_result;
    flick_err_throw((uint64_t)(uintptr_t)ab, FLICK_ERR_ABORT_BIT);
}

void flick_dyn_discard_signal(uint64_t bits, uint32_t flags) {
    if (bits == 0u) return;
    if ((flags & FLICK_ERR_ABORT_BIT) != 0u) {
        flick_dyn_abort_t *ab = (flick_dyn_abort_t *)(uintptr_t)bits;
        if (ab->arm_idx < 0 && ab->nargs > 0 && ab->args[0] != NULL) {
            flick_rc_release((flick_header_t *)ab->args[0]);
        }
        free(ab);
    } else if ((flags & FLICK_ERR_ARM_FAIL_BIT) != 0u) {
        flick_dyn_arm_fail_t *af = (flick_dyn_arm_fail_t *)(uintptr_t)bits;
        if ((af->err_flags & FLICK_ERR_PTR_BIT) != 0u && af->err_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)af->err_bits);
        }
        free(af);
    } else if ((flags & FLICK_ERR_LOOP_EXIT_BIT) != 0u) {
        free((void *)(uintptr_t)bits);
    }
}

int32_t flick_dyn_handle_run(
    const flick_dyn_op_entry_t *entries,
    int32_t count,
    void (*body_fn)(void *),
    void *body_ctx,
    int32_t *abort_arm_out,
    void **abort_args_out,
    int32_t *abort_nargs_out,
    uint64_t *err_bits_out,
    uint32_t *err_is_ptr_out
) {
    flick_dyn_frame_t frame;
    frame.prev = (flick_dyn_frame_t *)flick_dyn_top_get();
    frame.owner_tid = pthread_self();
    frame.is_service_ctx = 0;
    frame.entries = entries;
    frame.entry_count = count;
    frame.svc_ctx = NULL;
    frame.memo_map = NULL;
    flick_dyn_top_set(&frame);

    uint64_t eb = 0u;
    uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(body_fn, body_ctx, &eb, &ef);
    flick_dyn_top_set(frame.prev);

    if (failed == 0) {
        return 0;
    }
    if ((ef & FLICK_ERR_ABORT_BIT) != 0u) {
        flick_dyn_abort_t *ab = (flick_dyn_abort_t *)(uintptr_t)eb;
        if (ab != NULL && ab->target_frame == (void *)&frame) {
            int32_t arm_idx = ab->arm_idx;
            int32_t n = ab->nargs;
            if (n > FLICK_DYN_MAX_ARGS) n = FLICK_DYN_MAX_ARGS;
            if (abort_arm_out != NULL) *abort_arm_out = arm_idx;
            if (abort_nargs_out != NULL) *abort_nargs_out = n;
            if (abort_args_out != NULL) {
                for (int32_t i = 0; i < n; ++i) {
                    abort_args_out[i] = ab->args[i];
                }
            }
            free(ab);
            return arm_idx < 0 ? 3 : 2;
        }
        flick_err_throw(eb, ef);
    }
    if ((ef & FLICK_ERR_ARM_FAIL_BIT) != 0u) {
        flick_dyn_arm_fail_t *af = (flick_dyn_arm_fail_t *)(uintptr_t)eb;
        if (af != NULL && af->target_frame == (void *)&frame) {
            uint64_t inner_eb = af->err_bits;
            uint32_t inner_ef = af->err_flags;
            free(af);
            flick_err_throw(inner_eb, inner_ef);
        }
        flick_err_throw(eb, ef);
    }
    if (err_bits_out != NULL) *err_bits_out = eb;
    if (err_is_ptr_out != NULL) *err_is_ptr_out = ef;
    return 1;
}

int32_t flick_dyn_perform(
    uint64_t effect_id,
    uint32_t op_id,
    const char *effect_utf8,
    const char *op_utf8,
    void *const *args,
    int32_t nargs,
    void **out_ptr
) {
    flick_dyn_frame_t *top = (flick_dyn_frame_t *)flick_dyn_top_get();
    for (flick_dyn_frame_t *f = top; f != NULL; f = f->prev) {
        if (!f->is_service_ctx) {
            for (int32_t i = 0; i < f->entry_count; ++i) {
                const flick_dyn_op_entry_t *e = &f->entries[i];
                if (e->effect_id != effect_id || e->op_id != op_id) continue;
                if (e->kind != 0u && !pthread_equal(f->owner_tid, pthread_self())) continue;
                if (e->kind == 1u) {
                    flick_dyn_abort_t *ab = (flick_dyn_abort_t *)malloc(sizeof(flick_dyn_abort_t));
                    if (ab == NULL) abort();
                    ab->target_frame = f;
                    ab->arm_idx = e->arm_idx;
                    int32_t n = nargs > FLICK_DYN_MAX_ARGS ? FLICK_DYN_MAX_ARGS : nargs;
                    ab->nargs = n;
                    for (int32_t k = 0; k < n; ++k) ab->args[k] = args[k];
                    flick_err_throw((uint64_t)(uintptr_t)ab, FLICK_ERR_ABORT_BIT);
                }
                /* Tail or ControlTailOrAbort: run arm with outer handler stack `f->prev`. */
                flick_dyn_top_set(f->prev);
                tail_arm_ctx_t tctx = { e->fn, e->env, args, nargs, f, NULL };
                uint64_t eb = 0u;
                uint32_t ef = 0u;
                int32_t failed = flick_err_try_call(tail_arm_tramp, &tctx, &eb, &ef);
                flick_dyn_top_set(top);
                if (failed != 0) {
                    if ((ef & (FLICK_ERR_ABORT_BIT | FLICK_ERR_ARM_FAIL_BIT | FLICK_ERR_LOOP_EXIT_BIT)) != 0u) {
                        flick_err_throw(eb, ef);
                    }
                    flick_dyn_arm_fail_t *af = (flick_dyn_arm_fail_t *)malloc(sizeof(flick_dyn_arm_fail_t));
                    if (af == NULL) abort();
                    af->target_frame = f;
                    af->err_bits = eb;
                    af->err_flags = ef;
                    flick_err_throw((uint64_t)(uintptr_t)af, FLICK_ERR_ARM_FAIL_BIT);
                }
                if (out_ptr != NULL) *out_ptr = tctx.out;
                return 1;
            }
        } else if (f->svc_ctx != NULL && effect_utf8 != NULL && op_utf8 != NULL) {
            void *impl = flick_svc_ctx_lookup(f->svc_ctx, effect_utf8);
            if (impl == NULL) continue;
            flick_header_t *method = flick_dict_get((const flick_dict_t *)impl, op_utf8);
            if (method == NULL) continue;
            /* Service methods from layers resolve inner effects where they are called (`top`). */
            svc_call_ctx_t sctx = { method, args, nargs, NULL };
            uint64_t eb = 0u;
            uint32_t ef = 0u;
            int32_t failed = flick_err_try_call(svc_call_tramp, &sctx, &eb, &ef);
            flick_rc_release(method);
            if (failed != 0) {
                flick_err_throw(eb, ef);
            }
            if (out_ptr != NULL) *out_ptr = sctx.out;
            return 1;
        }
    }
    return 0;
}

void *flick_dyn_run_with_services(
    void *svc_ctx,
    void *memo_map,
    void (*body_fn)(void *),
    void *body_ctx
) {
    flick_dyn_frame_t frame;
    frame.prev = (flick_dyn_frame_t *)flick_dyn_top_get();
    frame.owner_tid = pthread_self();
    frame.is_service_ctx = 1;
    frame.entries = NULL;
    frame.entry_count = 0;
    frame.svc_ctx = svc_ctx;
    frame.memo_map = memo_map;
    flick_dyn_top_set(&frame);
    uint64_t eb = 0u;
    uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(body_fn, body_ctx, &eb, &ef);
    flick_dyn_top_set(frame.prev);
    if (failed != 0) {
        flick_err_throw(eb, ef);
    }
    return NULL;
}

void *flick_dyn_snapshot_services(void) {
    flick_dyn_frame_t *top = (flick_dyn_frame_t *)flick_dyn_top_get();
    /* Collect service contexts outermost-to-innermost so later (inner) entries override earlier. */
    void *stack[64];
    int32_t count = 0;
    for (flick_dyn_frame_t *f = top; f != NULL && count < 64; f = f->prev) {
        if (f->is_service_ctx && f->svc_ctx != NULL) {
            stack[count++] = f->svc_ctx;
        }
    }
    if (count == 0) return NULL;
    void *acc = stack[count - 1];
    (void)flick_rc_retain((flick_header_t *)acc);
    for (int32_t i = count - 2; i >= 0; --i) {
        void *next = flick_svc_ctx_merge(acc, stack[i]);
        flick_rc_release((flick_header_t *)acc);
        acc = next;
    }
    return acc;
}

void *flick_dyn_current_memo(void) {
    flick_dyn_frame_t *top = (flick_dyn_frame_t *)flick_dyn_top_get();
    for (flick_dyn_frame_t *f = top; f != NULL; f = f->prev) {
        if (f->is_service_ctx && f->memo_map != NULL) {
            (void)flick_rc_retain((flick_header_t *)f->memo_map);
            return f->memo_map;
        }
    }
    return NULL;
}

int32_t flick_dyn_try_run_inherited(
    void *parent_top,
    void *svc_ctx,
    void *memo_map,
    void (*fn)(void *),
    void *ctx,
    uint64_t *err_bits_out,
    uint32_t *err_flags_out
) {
    void *prev_top = flick_dyn_top_get();
    flick_dyn_frame_t *base = (flick_dyn_frame_t *)parent_top;
    flick_dyn_frame_t svc_frame;
    if (svc_ctx != NULL || memo_map != NULL) {
        svc_frame.prev = base;
        svc_frame.owner_tid = pthread_self();
        svc_frame.is_service_ctx = 1;
        svc_frame.entries = NULL;
        svc_frame.entry_count = 0;
        svc_frame.svc_ctx = svc_ctx;
        svc_frame.memo_map = memo_map;
        flick_dyn_top_set(&svc_frame);
    } else {
        flick_dyn_top_set(base);
    }
    int32_t failed = flick_err_try_call(fn, ctx, err_bits_out, err_flags_out);
    flick_dyn_top_set(prev_top);
    return failed;
}

static pthread_once_t g_unint_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_unint_key;
static void unint_init(void) { (void)pthread_key_create(&g_unint_key, NULL); }
int32_t flick_par_unint_delta(int32_t delta) {
    (void)pthread_once(&g_unint_once, unint_init);
    intptr_t cur = (intptr_t)pthread_getspecific(g_unint_key);
    if (delta != 0) {
        intptr_t next = cur + (intptr_t)delta;
        if (next < 0) next = 0;
        (void)pthread_setspecific(g_unint_key, (void *)next);
        return (int32_t)next;
    }
    return (int32_t)cur;
}

typedef struct par_bg_worker {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    flick_par_job_fn fn;
    void *arg;
    uint32_t idx;
    int started;
} par_bg_worker_t;

static pthread_mutex_t g_bg_mu = PTHREAD_MUTEX_INITIALIZER;
static uint64_t g_bg_busy = 0u;
static par_bg_worker_t g_bg_workers[FLICK_PAR_MAX_WORKERS];

static void *par_bg_loop(void *raw) {
    par_bg_worker_t *w = (par_bg_worker_t *)raw;
    for (;;) {
        pthread_mutex_lock(&w->mu);
        while (w->fn == NULL) { pthread_cond_wait(&w->cv, &w->mu); }
        flick_par_job_fn fn = w->fn;
        void *arg = w->arg;
        w->fn = NULL;
        w->arg = NULL;
        pthread_mutex_unlock(&w->mu);
        fn(arg);
        pthread_mutex_lock(&g_bg_mu);
        g_bg_busy &= ~((uint64_t)1u << w->idx);
        pthread_mutex_unlock(&g_bg_mu);
    }
    return NULL;
}

int flick_par_worker_spawn_one(flick_par_job_fn fn, void *arg, int allow_spawn) {
    par_bg_worker_t *w = NULL;
    int fresh = 0;
    pthread_mutex_lock(&g_bg_mu);
    for (uint32_t i = 0u; i < FLICK_PAR_MAX_WORKERS; ++i) {
        if ((g_bg_busy & ((uint64_t)1u << i)) == 0u && g_bg_workers[i].started) {
            g_bg_busy |= ((uint64_t)1u << i);
            w = &g_bg_workers[i];
            break;
        }
    }
    if (w == NULL && allow_spawn) {
        for (uint32_t i = 0u; i < FLICK_PAR_MAX_WORKERS; ++i) {
            if ((g_bg_busy & ((uint64_t)1u << i)) == 0u) {
                g_bg_busy |= ((uint64_t)1u << i);
                w = &g_bg_workers[i];
                fresh = 1;
                w->idx = i;
                w->fn = fn;
                w->arg = arg;
                pthread_mutex_init(&w->mu, NULL);
                pthread_cond_init(&w->cv, NULL);
                break;
            }
        }
    }
    pthread_mutex_unlock(&g_bg_mu);
    if (w == NULL) { return 0; }
    if (fresh) {
        pthread_attr_t attr;
        pthread_attr_init(&attr);
        (void)pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
        (void)pthread_attr_setstacksize(&attr, (size_t)(128u * 1024u));
        pthread_t tid;
        if (pthread_create(&tid, &attr, par_bg_loop, w) != 0) {
            pthread_attr_destroy(&attr);
            pthread_mutex_lock(&g_bg_mu);
            w->fn = NULL;
            w->arg = NULL;
            g_bg_busy &= ~((uint64_t)1u << w->idx);
            pthread_mutex_unlock(&g_bg_mu);
            return 0;
        }
        pthread_attr_destroy(&attr);
        pthread_mutex_lock(&g_bg_mu);
        w->started = 1;
        pthread_mutex_unlock(&g_bg_mu);
    } else {
        pthread_mutex_lock(&w->mu);
        w->fn = fn;
        w->arg = arg;
        pthread_cond_signal(&w->cv);
        pthread_mutex_unlock(&w->mu);
    }
    return 1;
}

#endif /* !__wasm__ */
