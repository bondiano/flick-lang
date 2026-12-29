/*
 * Rich multi-reason `Cause` and `Exit` runtime (`par_cause.c`).
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <stdlib.h>
#include <string.h>

static void rel_bits(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)bits);
    }
}

static void ret_bits(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) {
        (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    }
}

static void drop_reason(flick_header_t *hdr) {
    flick_cause_reason_t *r = (flick_cause_reason_t *)hdr;
    rel_bits(r->bits, r->is_ptr);
    r->bits = 0u;
    if (r->frame != NULL) {
        flick_rc_release((flick_header_t *)r->frame);
        r->frame = NULL;
    }
}

flick_cause_reason_t *flick_par_cause_reason_alloc(
    int32_t kind, uint64_t bits, uint32_t is_ptr, int32_t has_fid, double fid
) {
    flick_cause_reason_t *r = (flick_cause_reason_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_cause_reason_t), (uint16_t)FLICK_TAG_FOREIGN, drop_reason);
    if (r == NULL) abort();
    r->kind = kind;
    r->is_ptr = is_ptr & 1u;
    r->bits = bits;
    r->fiber_id = fid;
    r->has_fiber_id = has_fid ? 1 : 0;
    r->frame = NULL;
    return r;
}

static flick_par_exit_t *make_multi_cause(flick_cause_reason_t **items, uint32_t len) {
    if (len == 0u) {
        free(items);
        return (flick_par_exit_t *)flick_par_exit_new(4, 0u, 0u);
    }
    flick_par_exit_t *c = (flick_par_exit_t *)flick_par_exit_new(5, 0u, 0u);
    c->reason_len = len;
    c->reasons = items;
    return c;
}

static uint32_t collect_reasons(const flick_par_exit_t *c, flick_cause_reason_t ***out_arr) {
    if (c == NULL || c->code == 0 || c->code == 4) {
        *out_arr = NULL;
        return 0u;
    }
    if (c->code == 5) {
        if (c->reason_len == 0u) { *out_arr = NULL; return 0u; }
        flick_cause_reason_t **a = (flick_cause_reason_t **)malloc(
            (size_t)c->reason_len * sizeof(flick_cause_reason_t *));
        if (a == NULL) abort();
        for (uint32_t i = 0u; i < c->reason_len; ++i) {
            a[i] = c->reasons[i];
            if (a[i] != NULL) (void)flick_rc_retain(&a[i]->header);
        }
        *out_arr = a;
        return c->reason_len;
    }
    flick_cause_reason_t **a = (flick_cause_reason_t **)malloc(sizeof(flick_cause_reason_t *));
    if (a == NULL) abort();
    ret_bits(c->bits, c->is_ptr);
    a[0] = flick_par_cause_reason_alloc(c->code, c->bits, c->is_ptr, c->has_fiber_id, c->fiber_id);
    *out_arr = a;
    return 1u;
}

void *flick_par_cause_from_thrown(uint64_t eb, uint32_t ef) {
    if ((ef & FLICK_ERR_CAUSE_BIT) != 0u && eb != 0u) {
        return (void *)(uintptr_t)eb;
    }
    int32_t code = (ef & FLICK_ERR_INT_BIT) != 0u ? 2
        : ((ef & FLICK_ERR_DIE_BIT) != 0u ? 3 : 1);
    return flick_par_exit_new(code, eb, ef & FLICK_ERR_PTR_BIT);
}

void *flick_par_cause_empty(void) { return flick_par_exit_new(4, 0u, 0u); }
void *flick_par_cause_fail(uint64_t err_bits, uint32_t is_ptr) { return flick_par_exit_new(1, err_bits, is_ptr); }
void *flick_par_cause_die(void *msg_utf16) { return flick_par_exit_new(3, (uint64_t)(uintptr_t)msg_utf16, 1u); }

void *flick_par_cause_interrupt(int32_t has_fid, double fid) {
    flick_par_exit_t *ex = (flick_par_exit_t *)flick_par_exit_new(2, 0u, 0u);
    ex->has_fiber_id = has_fid ? 1 : 0;
    ex->fiber_id = fid;
    return ex;
}

void *flick_par_cause_make_fail_reason(uint64_t err_bits, uint32_t is_ptr) {
    return flick_par_cause_reason_alloc(1, err_bits, is_ptr, 0, 0.0);
}
void *flick_par_cause_make_die_reason(void *msg_utf16) {
    return flick_par_cause_reason_alloc(3, (uint64_t)(uintptr_t)msg_utf16, 1u, 0, 0.0);
}
void *flick_par_cause_make_interrupt_reason(int32_t has_fid, double fid) {
    return flick_par_cause_reason_alloc(2, 0u, 0u, has_fid, fid);
}
int32_t flick_par_cause_reason_kind(const void *reason_ptr) {
    return reason_ptr != NULL ? ((const flick_cause_reason_t *)reason_ptr)->kind : 0;
}

void *flick_par_cause_from_reasons(void *reasons_arr) {
    const flick_array_t *arr = (const flick_array_t *)reasons_arr;
    uint32_t n = arr != NULL ? flick_array_len(arr) : 0u;
    if (n == 0u) return flick_par_cause_empty();
    flick_cause_reason_t **items = (flick_cause_reason_t **)malloc(
        (size_t)n * sizeof(flick_cause_reason_t *));
    if (items == NULL) abort();
    for (uint32_t i = 0u; i < n; ++i) {
        items[i] = (flick_cause_reason_t *)flick_array_load_ptr_retained(arr, i);
    }
    return make_multi_cause(items, n);
}

void *flick_par_cause_reasons(const void *cause_ptr) {
    flick_cause_reason_t **items = NULL;
    uint32_t n = collect_reasons((const flick_par_exit_t *)cause_ptr, &items);
    flick_array_t *out = flick_array_new(
        n, n, (uint32_t)sizeof(void *), (uint32_t)FLICK_ELEM_PTR, (uint16_t)FLICK_TAG_LIST);
    for (uint32_t i = 0u; i < n; ++i) {
        flick_array_store_ptr(out, i, &items[i]->header);
    }
    free(items);
    return out;
}

bool flick_par_cause_has_interrupts_only(const void *cause_ptr) {
    const flick_par_exit_t *c = (const flick_par_exit_t *)cause_ptr;
    if (c == NULL || c->code == 0 || c->code == 4) return false;
    if (c->code == 5) {
        if (c->reason_len == 0u) return false;
        for (uint32_t i = 0u; i < c->reason_len; ++i) {
            if (c->reasons[i] == NULL || c->reasons[i]->kind != 2) return false;
        }
        return true;
    }
    return c->code == 2;
}

void *flick_par_cause_combine(const void *other_ptr, const void *self_ptr) {
    flick_cause_reason_t **a = NULL;
    flick_cause_reason_t **b = NULL;
    uint32_t na = collect_reasons((const flick_par_exit_t *)self_ptr, &a);
    uint32_t nb = collect_reasons((const flick_par_exit_t *)other_ptr, &b);
    uint32_t total = na + nb;
    if (total == 0u) { free(a); free(b); return flick_par_cause_empty(); }
    flick_cause_reason_t **items = (flick_cause_reason_t **)malloc(
        (size_t)total * sizeof(flick_cause_reason_t *));
    if (items == NULL) abort();
    for (uint32_t i = 0u; i < na; ++i) items[i] = a[i];
    for (uint32_t i = 0u; i < nb; ++i) items[na + i] = b[i];
    free(a); free(b);
    return make_multi_cause(items, total);
}

static bool reason_same(const flick_cause_reason_t *x, const flick_cause_reason_t *y) {
    if (x == NULL || y == NULL || x->kind != y->kind) return false;
    if (x->kind == 2) return x->has_fiber_id == y->has_fiber_id && x->fiber_id == y->fiber_id;
    if (x->bits == y->bits && x->is_ptr == y->is_ptr) return true;
    if ((x->is_ptr & 1u) != 0u && (y->is_ptr & 1u) != 0u && x->bits != 0u && y->bits != 0u) {
        const flick_header_t *hx = (const flick_header_t *)(uintptr_t)x->bits;
        const flick_header_t *hy = (const flick_header_t *)(uintptr_t)y->bits;
        if (hx->tag == (uint16_t)FLICK_TAG_UTF16 && hy->tag == (uint16_t)FLICK_TAG_UTF16) {
            return flick_utf16_eq((const flick_utf16_t *)hx, (const flick_utf16_t *)hy);
        }
    }
    return false;
}

void *flick_par_cause_join_body_fin(const void *body_ptr, const void *fin_ptr) {
    flick_cause_reason_t **a = NULL;
    flick_cause_reason_t **b = NULL;
    uint32_t na = collect_reasons((const flick_par_exit_t *)body_ptr, &a);
    uint32_t nb = collect_reasons((const flick_par_exit_t *)fin_ptr, &b);
    flick_cause_reason_t **items = (flick_cause_reason_t **)malloc(
        (size_t)(na + nb + 1u) * sizeof(flick_cause_reason_t *));
    if (items == NULL) abort();
    uint32_t w = 0u;
    for (uint32_t i = 0u; i < na; ++i) items[w++] = a[i];
    for (uint32_t j = 0u; j < nb; ++j) {
        bool dup = false;
        for (uint32_t i = 0u; i < na; ++i) {
            if (reason_same(a[i], b[j])) { dup = true; break; }
        }
        if (dup) flick_rc_release(&b[j]->header);
        else items[w++] = b[j];
    }
    free(a); free(b);
    return make_multi_cause(items, w);
}

void *flick_par_cause_map(flick_eff_unary_fn fn, void *cl, const void *cause_ptr, uint32_t out_is_ptr) {
    flick_cause_reason_t **a = NULL;
    uint32_t n = collect_reasons((const flick_par_exit_t *)cause_ptr, &a);
    if (n == 0u) { free(a); return flick_par_cause_empty(); }
    for (uint32_t i = 0u; i < n; ++i) {
        if (a[i]->kind == 1) {
            ret_bits(a[i]->bits, a[i]->is_ptr);
            uint64_t mapped = fn(cl, a[i]->bits);
            flick_cause_reason_t *nr = flick_par_cause_reason_alloc(1, mapped, out_is_ptr, 0, 0.0);
            flick_rc_release(&a[i]->header);
            a[i] = nr;
        }
    }
    return make_multi_cause(a, n);
}

static flick_cause_reason_t *find_first_kind(const flick_par_exit_t *c, int32_t kind) {
    if (c == NULL || c->code == 0 || c->code == 4) return NULL;
    if (c->code == 5) {
        for (uint32_t i = 0u; i < c->reason_len; ++i) {
            if (c->reasons[i] != NULL && c->reasons[i]->kind == kind) {
                (void)flick_rc_retain(&c->reasons[i]->header);
                return c->reasons[i];
            }
        }
        return NULL;
    }
    if (c->code == kind) {
        ret_bits(c->bits, c->is_ptr);
        return flick_par_cause_reason_alloc(c->code, c->bits, c->is_ptr, c->has_fiber_id, c->fiber_id);
    }
    return NULL;
}

void *flick_par_cause_find_fail(const void *c) { return find_first_kind((const flick_par_exit_t *)c, 1); }
void *flick_par_cause_find_die(const void *c) { return find_first_kind((const flick_par_exit_t *)c, 3); }
void *flick_par_cause_find_interrupt(const void *c) { return find_first_kind((const flick_par_exit_t *)c, 2); }

int32_t flick_par_cause_find_error(const void *cause_ptr, uint64_t *bits_out, uint32_t *is_ptr_out) {
    flick_cause_reason_t *r = find_first_kind((const flick_par_exit_t *)cause_ptr, 1);
    if (r == NULL) return 0;
    ret_bits(r->bits, r->is_ptr);
    if (bits_out != NULL) *bits_out = r->bits;
    if (is_ptr_out != NULL) *is_ptr_out = r->is_ptr;
    flick_rc_release(&r->header);
    return 1;
}

static flick_utf16_t *defect_text_from_bits(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) {
        const flick_header_t *h = (const flick_header_t *)(uintptr_t)bits;
        if (h->tag == (uint16_t)FLICK_TAG_UTF16) {
            (void)flick_rc_retain((flick_header_t *)h);
            return (flick_utf16_t *)h;
        }
    }
    return flick_utf16_from_ascii("defect", 6u);
}

void *flick_par_cause_find_defect(const void *cause_ptr) {
    flick_cause_reason_t *r = find_first_kind((const flick_par_exit_t *)cause_ptr, 3);
    if (r == NULL) return NULL;
    flick_utf16_t *txt = defect_text_from_bits(r->bits, r->is_ptr);
    flick_rc_release(&r->header);
    return txt;
}

void *flick_par_cause_interruptors(const void *cause_ptr) {
    flick_cause_reason_t **a = NULL;
    uint32_t n = collect_reasons((const flick_par_exit_t *)cause_ptr, &a);
    uint32_t cnt = 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        if (a[i]->kind == 2 && a[i]->has_fiber_id) cnt += 1u;
    }
    flick_array_t *out = flick_array_new(
        cnt, cnt, (uint32_t)sizeof(double), (uint32_t)FLICK_ELEM_SCALAR, (uint16_t)FLICK_TAG_LIST);
    double *data = (double *)flick_array_data(out);
    uint32_t w = 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        if (a[i]->kind == 2 && a[i]->has_fiber_id) data[w++] = a[i]->fiber_id;
        flick_rc_release(&a[i]->header);
    }
    free(a);
    return out;
}

void *flick_par_cause_pretty(const void *cause_ptr) {
    void *def = flick_par_cause_find_defect(cause_ptr);
    if (def != NULL) return def;
    if (flick_par_exit_has_fails(cause_ptr)) return flick_utf16_from_ascii("Failure", 7u);
    if (flick_par_exit_has_interrupts(cause_ptr)) return flick_utf16_from_ascii("Interrupted", 11u);
    return flick_utf16_from_ascii("Empty", 5u);
}

void *flick_par_cause_pretty_errors(const void *cause_ptr) {
    flick_utf16_t *s = (flick_utf16_t *)flick_par_cause_pretty(cause_ptr);
    flick_array_t *arr = flick_array_new(
        1u, 1u, (uint32_t)sizeof(void *), (uint32_t)FLICK_ELEM_PTR, (uint16_t)FLICK_TAG_LIST);
    flick_array_store_ptr(arr, 0u, &s->header);
    return arr;
}

void *flick_par_cause_annotate(bool overwrite, void *frame_ptr, const void *cause_ptr) {
    (void)overwrite; (void)frame_ptr;
    if (cause_ptr != NULL) (void)flick_rc_retain((flick_header_t *)cause_ptr);
    return (void *)cause_ptr;
}

void *flick_par_cause_elect_mixed(uint64_t eb, uint32_t ef) {
    flick_par_exit_t *c = (flick_par_exit_t *)flick_par_cause_from_thrown(eb, ef);
    flick_cause_reason_t **a = NULL;
    uint32_t n = collect_reasons(c, &a);
    flick_rc_release(&c->header);
    for (uint32_t i = 0u; i < n; ++i) {
        if (a[i]->kind == 1) {
            flick_utf16_t *txt = defect_text_from_bits(a[i]->bits, a[i]->is_ptr);
            flick_cause_reason_t *nr = flick_par_cause_reason_alloc(3, (uint64_t)(uintptr_t)txt, 1u, 0, 0.0);
            flick_rc_release(&a[i]->header);
            a[i] = nr;
        }
    }
    return make_multi_cause(a, n);
}

void *flick_par_exit_map(flick_eff_unary_fn fn, void *cl, const void *exit_ptr, uint32_t out_is_ptr) {
    const flick_par_exit_t *ex = (const flick_par_exit_t *)exit_ptr;
    if (ex == NULL || ex->code != 0) {
        if (ex != NULL) (void)flick_rc_retain((flick_header_t *)ex);
        return (void *)ex;
    }
    ret_bits(ex->bits, ex->is_ptr);
    uint64_t res = fn(cl, ex->bits);
    return flick_par_exit_new(0, res, out_is_ptr);
}

void *flick_par_exit_map_error(flick_eff_unary_fn fn, void *cl, const void *exit_ptr, uint32_t out_is_ptr) {
    const flick_par_exit_t *ex = (const flick_par_exit_t *)exit_ptr;
    if (ex == NULL || ex->code == 0) {
        if (ex != NULL) (void)flick_rc_retain((flick_header_t *)ex);
        return (void *)ex;
    }
    return flick_par_cause_map(fn, cl, exit_ptr, out_is_ptr);
}

static struct {
    flick_header_t header;
    int32_t tag;
    int32_t val;
} g_exit_unit_box = {
    { 1u, (uint16_t)FLICK_TAG_BOX, (uint16_t)FLICK_FLAG_STATIC, 32u, 0u, NULL },
    0,
    0
};

void *flick_par_exit_as_void(const void *exit_ptr) {
    const flick_par_exit_t *ex = (const flick_par_exit_t *)exit_ptr;
    if (ex != NULL && ex->code == 0) {
        return flick_par_exit_new(0, (uint64_t)(uintptr_t)&g_exit_unit_box, 1u);
    }
    if (ex != NULL) (void)flick_rc_retain((flick_header_t *)ex);
    return (void *)ex;
}

void *flick_par_exit_as_void_all(const void *exits_arr) {
    const flick_array_t *arr = (const flick_array_t *)exits_arr;
    uint32_t n = arr != NULL ? flick_array_len(arr) : 0u;
    void *acc = NULL;
    for (uint32_t i = 0u; i < n; ++i) {
        flick_par_exit_t *ex = (flick_par_exit_t *)flick_array_load_ptr_retained(arr, i);
        if (ex != NULL && ex->code != 0) {
            if (acc == NULL) { acc = ex; continue; }
            void *next = flick_par_cause_combine(ex, acc);
            flick_rc_release((flick_header_t *)acc);
            flick_rc_release(&ex->header);
            acc = next;
        } else if (ex != NULL) {
            flick_rc_release(&ex->header);
        }
    }
    return acc != NULL ? acc : flick_par_exit_new(0, (uint64_t)(uintptr_t)&g_exit_unit_box, 1u);
}

#endif /* !__wasm__ */
