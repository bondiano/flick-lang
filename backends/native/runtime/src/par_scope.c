/* POSIX structured scopes (C0-C6, LIFO finalizers, R8 cause joining) and typed errors (#2540). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"
#include "flick_storage.h"

#ifndef __wasm__
#include <pthread.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct flick_err_frame {
    jmp_buf env;
    struct flick_err_frame *prev;
    void *saved_scope;
    void *saved_dyn_top;
    uint64_t err_bits;
    uint32_t err_is_ptr;
} flick_err_frame_t;

static pthread_once_t g_tls_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_err_key, g_scope_key, g_dyn_top_key;

static void par_defect_hook(const struct flick_utf16 *msg) {
    flick_err_frame_t *top = (flick_err_frame_t *)pthread_getspecific(g_err_key);
    if (top != NULL) {
        if (msg != NULL) (void)flick_rc_retain((flick_header_t *)msg);
        flick_err_throw((uint64_t)(uintptr_t)msg, FLICK_ERR_PTR_BIT | FLICK_ERR_DIE_BIT);
    }
}

static void par_tls_init(void) {
    (void)pthread_key_create(&g_err_key, NULL);
    (void)pthread_key_create(&g_scope_key, NULL);
    (void)pthread_key_create(&g_dyn_top_key, NULL);
    flick_posix_set_defect_hook(par_defect_hook);
}
static void par_tls_ensure(void) { (void)pthread_once(&g_tls_once, par_tls_init); }

void *flick_dyn_top_get(void) { par_tls_ensure(); return pthread_getspecific(g_dyn_top_key); }
void flick_dyn_top_set(void *top) { par_tls_ensure(); (void)pthread_setspecific(g_dyn_top_key, top); }
void *flick_par_scope_current(void) { par_tls_ensure(); return pthread_getspecific(g_scope_key); }
void *flick_par_scope_swap(void *next_scope) {
    par_tls_ensure();
    void *prev = pthread_getspecific(g_scope_key);
    (void)pthread_setspecific(g_scope_key, next_scope);
    return prev;
}

int32_t flick_err_try_call(flick_err_body_fn body, void *ctx, uint64_t *err_out, uint32_t *err_is_ptr_out) {
    par_tls_ensure();
    flick_err_frame_t frame;
    frame.prev = (flick_err_frame_t *)pthread_getspecific(g_err_key);
    frame.saved_scope = pthread_getspecific(g_scope_key);
    frame.saved_dyn_top = pthread_getspecific(g_dyn_top_key);
    frame.err_bits = 0u;
    frame.err_is_ptr = 0u;
    (void)pthread_setspecific(g_err_key, &frame);
    if (setjmp(frame.env) == 0) {
        body(ctx);
        (void)pthread_setspecific(g_err_key, frame.prev);
        return 0;
    }
    (void)pthread_setspecific(g_err_key, frame.prev);
    (void)pthread_setspecific(g_scope_key, frame.saved_scope);
    (void)pthread_setspecific(g_dyn_top_key, frame.saved_dyn_top);
    if (err_out != NULL) { *err_out = frame.err_bits; }
    if (err_is_ptr_out != NULL) { *err_is_ptr_out = frame.err_is_ptr; }
    return 1;
}

void flick_err_throw(uint64_t err_bits, uint32_t err_is_ptr) {
    par_tls_ensure();
    flick_err_frame_t *top = (flick_err_frame_t *)pthread_getspecific(g_err_key);
    if (top != NULL) {
        top->err_bits = err_bits;
        top->err_is_ptr = err_is_ptr;
        longjmp(top->env, 1);
    }
    exit(flick_err_report_uncaught(err_bits, err_is_ptr));
}

typedef struct flick_adt2 {
    flick_header_t header;
    int32_t tag;
    void *f0;
    void *f1;
} flick_adt2_t;

static void write_utf16_stderr(const flick_utf16_t *s) {
    for (uint32_t i = 0u; i < s->len; ) {
        uint32_t cp = s->units[i++];
        if (cp >= 0xD800u && cp <= 0xDBFFu && i < s->len && s->units[i] >= 0xDC00u && s->units[i] <= 0xDFFFu)
            cp = 0x10000u + (((cp - 0xD800u) << 10) | (s->units[i++] - 0xDC00u));
        unsigned char b[4]; size_t n = 0u;
        if (cp < 0x80u) b[n++] = (unsigned char)cp;
        else if (cp < 0x800u) { b[n++] = (unsigned char)(0xC0u | (cp >> 6)); b[n++] = (unsigned char)(0x80u | (cp & 63u)); }
        else if (cp < 0x10000u) { b[n++] = (unsigned char)(0xE0u | (cp >> 12)); b[n++] = (unsigned char)(0x80u | ((cp >> 6) & 63u)); b[n++] = (unsigned char)(0x80u | (cp & 63u)); }
        else { b[n++] = (unsigned char)(0xF0u | (cp >> 18)); b[n++] = (unsigned char)(0x80u | ((cp >> 12) & 63u)); b[n++] = (unsigned char)(0x80u | ((cp >> 6) & 63u)); b[n++] = (unsigned char)(0x80u | (cp & 63u)); }
        (void)fwrite(b, 1u, n, stderr);
    }
}

static const flick_utf16_t *extract_err_msg(const flick_header_t *h) {
    if (h == NULL) { return NULL; }
    if (h->tag == FLICK_TAG_UTF16) { return (const flick_utf16_t *)h; }
    if (h->tag == FLICK_TAG_ADT && h->size >= offsetof(flick_adt2_t, f0) + sizeof(void *)) {
        const flick_adt2_t *a = (const flick_adt2_t *)h;
        if (a->f0 != NULL) {
            const flick_header_t *c0 = (const flick_header_t *)a->f0;
            if (c0->tag == FLICK_TAG_UTF16) { return (const flick_utf16_t *)c0; }
            if (c0->tag == FLICK_TAG_ADT) {
                const flick_adt2_t *p = (const flick_adt2_t *)c0;
                if (c0->size >= offsetof(flick_adt2_t, f1) + sizeof(void *) && p->f1 != NULL &&
                    ((const flick_header_t *)p->f1)->tag == FLICK_TAG_UTF16) {
                    return (const flick_utf16_t *)p->f1;
                }
                if (c0->size >= offsetof(flick_adt2_t, f0) + sizeof(void *) && p->f0 != NULL &&
                    ((const flick_header_t *)p->f0)->tag == FLICK_TAG_UTF16) {
                    return (const flick_utf16_t *)p->f0;
                }
            }
        }
    }
    return NULL;
}

int32_t flick_err_report_uncaught(uint64_t err_bits, uint32_t err_is_ptr) {
    const flick_utf16_t *msg = NULL;
    if ((err_is_ptr & 1u) != 0u && err_bits != 0u) {
        msg = extract_err_msg((const flick_header_t *)(uintptr_t)err_bits);
    }
    if ((err_is_ptr & FLICK_ERR_DIE_BIT) != 0u) {
        if (msg != NULL) { write_utf16_stderr(msg); }
        else { (void)fputs("defect", stderr); }
    } else if ((err_is_ptr & FLICK_ERR_INT_BIT) != 0u) {
        (void)fputs("interrupted", stderr);
    } else {
        (void)fputs("error: ", stderr);
        if (msg != NULL) { write_utf16_stderr(msg); }
        else { (void)fputs("unhandled error", stderr); }
    }
    (void)fputc('\n', stderr);
    (void)fflush(stderr);
    if ((err_is_ptr & 1u) != 0u && err_bits != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)err_bits); }
    return 1;
}

typedef struct flick_scope_fin {
    flick_par_close_fn fn;
    void *closure_ptr;
    struct flick_scope_fin *next;
} flick_scope_fin_t;

typedef struct flick_par_scope {
    flick_header_t header;
    pthread_mutex_t mu;
    int32_t state; /* 0=OPEN, 1=CLOSING, 2=FINALIZING, 3=CLOSED */
    void *exit_obj;
    flick_scope_fin_t *child_head;
    flick_scope_fin_t *head;
    flick_scope_fin_t *post_head;
    struct flick_par_scope *parent;
} flick_par_scope_t;

static void init_scope_fields(flick_par_scope_t *sc) {
    sc->header.rc = 1u;
    sc->header.tag = (uint16_t)FLICK_TAG_FOREIGN;
    sc->header.flags = (uint16_t)FLICK_FLAG_STATIC;
    sc->header.size = (uint32_t)sizeof(flick_par_scope_t);
    sc->header.arena_gen = 0u;
    sc->header.drop = NULL;
    pthread_mutex_init(&sc->mu, NULL);
    sc->state = 0;
    sc->exit_obj = NULL;
    sc->child_head = NULL;
    sc->head = NULL;
    sc->post_head = NULL;
    sc->parent = NULL;
}

int32_t flick_par_scope_add_child(void *scope_ptr, flick_par_close_fn fn, void *closure_ptr) {
    flick_par_scope_t *sc = scope_ptr != NULL
        ? (flick_par_scope_t *)scope_ptr
        : (flick_par_scope_t *)flick_par_scope_current();
    if (sc == NULL || fn == NULL) {
        if (closure_ptr != NULL) flick_rc_release((flick_header_t *)closure_ptr);
        return 1;
    }
    pthread_mutex_lock(&sc->mu);
    if (sc->state != 0) {
        pthread_mutex_unlock(&sc->mu);
        if (closure_ptr != NULL) flick_rc_release((flick_header_t *)closure_ptr);
        return 0;
    }
    flick_scope_fin_t *node = (flick_scope_fin_t *)malloc(sizeof(flick_scope_fin_t));
    if (node == NULL) {
        pthread_mutex_unlock(&sc->mu);
        if (closure_ptr != NULL) flick_rc_release((flick_header_t *)closure_ptr);
        abort();
    }
    node->fn = fn;
    node->closure_ptr = closure_ptr;
    node->next = sc->child_head;
    sc->child_head = node;
    pthread_mutex_unlock(&sc->mu);
    return 1;
}

typedef struct scope_fin_ctx {
    flick_par_close_fn fn;
    void *cl;
    void *exit_obj;
} scope_fin_ctx_t;

static void scope_fin_tramp(void *raw) {
    scope_fin_ctx_t *fc = (scope_fin_ctx_t *)raw;
    fc->fn(fc->cl, fc->exit_obj);
}

void *flick_par_scope_fin(flick_par_close_fn fn, void *closure_ptr) {
    flick_scope_fin_t *node = (flick_scope_fin_t *)malloc(sizeof(flick_scope_fin_t));
    if (node == NULL) return NULL;
    node->fn = fn;
    node->closure_ptr = closure_ptr;
    node->next = NULL;
    return node;
}

void flick_par_scope_add_close(void *scope_ptr, flick_par_close_fn fn, void *closure_ptr) {
    flick_par_scope_t *sc = scope_ptr != NULL
        ? (flick_par_scope_t *)scope_ptr
        : (flick_par_scope_t *)flick_par_scope_current();
    if (sc == NULL || fn == NULL) {
        if (closure_ptr != NULL) flick_rc_release((flick_header_t *)closure_ptr);
        return;
    }
    pthread_mutex_lock(&sc->mu);
    if (sc->state >= 2) {
        void *ex = sc->exit_obj != NULL ? sc->exit_obj : flick_par_exit_static(0);
        pthread_mutex_unlock(&sc->mu);
        fn(closure_ptr, ex);
        if (closure_ptr != NULL) flick_rc_release((flick_header_t *)closure_ptr);
        return;
    }
    flick_scope_fin_t *node = (flick_scope_fin_t *)flick_par_scope_fin(fn, closure_ptr);
    if (node == NULL) abort();
    node->next = sc->head;
    sc->head = node;
    pthread_mutex_unlock(&sc->mu);
}

void flick_par_scope_add_post_close(void *scope_ptr, void *fin) {
    flick_par_scope_t *sc = scope_ptr != NULL
        ? (flick_par_scope_t *)scope_ptr
        : (flick_par_scope_t *)flick_par_scope_current();
    flick_scope_fin_t *node = (flick_scope_fin_t *)fin;
    if (sc == NULL) {
        flick_rc_release((flick_header_t *)node->closure_ptr);
        free(node);
        return;
    }
    pthread_mutex_lock(&sc->mu);
    node->next = sc->post_head;
    sc->post_head = node;
    pthread_mutex_unlock(&sc->mu);
}

flick_par_reclaim_t *flick_par_scope_reclaim(void *scope_ptr, flick_par_close_fn fn, const void *pool) {
    flick_par_scope_t *sc = (flick_par_scope_t *)scope_ptr;
    flick_par_reclaim_t *found = NULL;
    pthread_mutex_lock(&sc->mu);
    for (flick_scope_fin_t *cur = sc->post_head; cur != NULL && found == NULL; cur = cur->next) {
        flick_par_reclaim_t *reclaim = (flick_par_reclaim_t *)cur->closure_ptr;
        if (cur->fn == fn && reclaim->pool == pool) found = reclaim;
    }
    pthread_mutex_unlock(&sc->mu);
    return found;
}

typedef struct scope_call_ctx {
    flick_par_scope_body_fn body_fn;
    void *closure_ptr, *scope_ptr, *out_slot;
} scope_call_ctx_t;

static void scope_body_tramp(void *raw) {
    scope_call_ctx_t *c = (scope_call_ctx_t *)raw;
    c->body_fn(c->closure_ptr, c->scope_ptr, c->out_slot);
}

static int32_t is_sig_flag(uint32_t ef) {
    return (ef & (FLICK_ERR_ABORT_BIT | FLICK_ERR_ARM_FAIL_BIT | FLICK_ERR_LOOP_EXIT_BIT)) != 0u ? 1 : 0;
}

static void record_fin_failure(void **acc_cause, uint64_t eb, uint32_t ef) {
    if (is_sig_flag(ef)) {
        flick_dyn_discard_signal(eb, ef);
        return;
    }
    void *cur = flick_par_cause_from_thrown(eb, ef);
    if (*acc_cause == NULL) {
        *acc_cause = cur;
    } else {
        void *comb = flick_par_cause_combine(cur, *acc_cause);
        flick_rc_release((flick_header_t *)*acc_cause);
        flick_rc_release((flick_header_t *)cur);
        *acc_cause = comb;
    }
}

static void run_fin_list(flick_scope_fin_t *list, void *exit_obj, void **acc_cause) {
    for (flick_scope_fin_t *cur = list; cur != NULL; ) {
        flick_scope_fin_t *next = cur->next;
        scope_fin_ctx_t fctx = { cur->fn, cur->closure_ptr, exit_obj };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int32_t ff = flick_err_try_call(scope_fin_tramp, &fctx, &eb, &ef);
        if (ff != 0) record_fin_failure(acc_cause, eb, ef);
        if (cur->closure_ptr != NULL) flick_rc_release((flick_header_t *)cur->closure_ptr);
        free(cur);
        cur = next;
    }
}

static void *run_scope_fins(flick_par_scope_t *sc, void *exit_obj) {
    void *acc_cause = NULL;
    void *prev_sc = flick_par_scope_swap(sc);
    (void)flick_par_unint_delta(1);

    pthread_mutex_lock(&sc->mu);
    sc->state = 1;
    sc->exit_obj = exit_obj;
    flick_scope_fin_t *children = sc->child_head;
    sc->child_head = NULL;
    pthread_mutex_unlock(&sc->mu);
    run_fin_list(children, exit_obj, &acc_cause);

    pthread_mutex_lock(&sc->mu);
    sc->state = 2;
    flick_scope_fin_t *user_fins = sc->head;
    sc->head = NULL;
    pthread_mutex_unlock(&sc->mu);
    run_fin_list(user_fins, exit_obj, &acc_cause);

    pthread_mutex_lock(&sc->mu);
    sc->state = 3;
    flick_scope_fin_t *post_fins = sc->post_head;
    sc->post_head = NULL;
    pthread_mutex_unlock(&sc->mu);
    run_fin_list(post_fins, exit_obj, &acc_cause);

    (void)flick_par_unint_delta(-1);
    (void)flick_par_scope_swap(prev_sc);
    return acc_cause;
}

void *flick_par_scope_open_detached(void) {
    flick_par_scope_t *s = (flick_par_scope_t *)calloc(1u, sizeof(flick_par_scope_t));
    if (s == NULL) abort();
    init_scope_fields(s);
    return s;
}

void flick_par_scope_close_detached(void *scope_ptr, void *exit_obj) {
    if (scope_ptr == NULL) return;
    flick_par_scope_t *sc = (flick_par_scope_t *)scope_ptr;
    void *ex = exit_obj != NULL ? exit_obj : flick_par_exit_static(0);
    void *fin_cause = run_scope_fins(sc, ex);
    pthread_mutex_destroy(&sc->mu);
    free(sc);
    if (fin_cause != NULL) flick_effect_fail_cause(fin_cause);
}

void flick_par_scope_run(flick_par_scope_body_fn body_fn, void *closure_ptr, void *out_slot) {
    flick_par_scope_t scope;
    init_scope_fields(&scope);
    scope.parent = (flick_par_scope_t *)flick_par_scope_swap(&scope);

    scope_call_ctx_t ctx = { body_fn, closure_ptr, &scope, out_slot };
    uint64_t err_bits = 0u;
    uint32_t err_is_ptr = 0u;
    int32_t failed = flick_err_try_call(scope_body_tramp, &ctx, &err_bits, &err_is_ptr);
    (void)flick_par_scope_swap(scope.parent);

    int32_t exit_code = failed == 0 ? 0
        : ((err_is_ptr & (FLICK_ERR_INT_BIT | FLICK_ERR_ABORT_BIT | FLICK_ERR_LOOP_EXIT_BIT)) != 0u ? 2
        : ((err_is_ptr & FLICK_ERR_DIE_BIT) != 0u ? 3 : 1));
    void *exit_obj = flick_par_exit_static(exit_code);
    void *fin_cause = run_scope_fins(&scope, exit_obj);
    pthread_mutex_destroy(&scope.mu);
    if (closure_ptr != NULL) flick_rc_release((flick_header_t *)closure_ptr);

    if (failed != 0) {
        if (fin_cause != NULL) {
            if ((err_is_ptr & (FLICK_ERR_ABORT_BIT | FLICK_ERR_LOOP_EXIT_BIT)) != 0u) {
                if (flick_par_exit_has_dies(fin_cause)) {
                    flick_dyn_discard_signal(err_bits, err_is_ptr);
                    flick_effect_fail_cause(fin_cause);
                }
                flick_rc_release((flick_header_t *)fin_cause);
                flick_err_throw(err_bits, err_is_ptr);
            }
            if (!is_sig_flag(err_is_ptr)) {
                void *body_cause = flick_par_cause_from_thrown(err_bits, err_is_ptr);
                void *joined = flick_par_cause_join_body_fin(body_cause, fin_cause);
                flick_rc_release((flick_header_t *)body_cause);
                flick_rc_release((flick_header_t *)fin_cause);
                flick_effect_fail_cause(joined);
            }
            flick_rc_release((flick_header_t *)fin_cause);
        }
        flick_err_throw(err_bits, err_is_ptr);
    }
    if (fin_cause != NULL) flick_effect_fail_cause(fin_cause);
}
#endif
