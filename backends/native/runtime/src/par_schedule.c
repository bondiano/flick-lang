/* POSIX Schedule engine and Effect.repeat/retry/schedule matching Go/JS semantics. */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_dict.h"
#include "flick_native_duration.h"
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <stdlib.h>

static double sched_pow_int(double x, int32_t n) {
    double acc = 1.0, base = x;
    for (int32_t e = n; e > 0; e >>= 1) {
        if ((e & 1) != 0) acc *= base;
        base *= base;
    }
    return acc;
}

static double sched_fmod(double a, double b) {
    if (b == 0.0 || a != a || b != b) return 0.0;
    double ab = b < 0.0 ? -b : b;
    double q = a / ab;
    if (q >= 4503599627370496.0 || q <= -4503599627370496.0) return 0.0;
    double r = a - (double)(int64_t)q * ab;
    if (a >= 0.0 && r < 0.0) r += ab;
    else if (a < 0.0 && r > 0.0) r -= ab;
    return r;
}

enum {
    SCH_SPACED = 0, SCH_ONCE, SCH_IDENTITY, SCH_DURATION, SCH_DURING,
    SCH_EXPONENTIAL, SCH_FIBONACCI, SCH_FIXED, SCH_WINDOWED,
    SCH_JITTERED, SCH_PASSTHROUGH, SCH_CONCAT, SCH_CONCAT_RES,
    SCH_MAX, SCH_MIN, SCH_UP_TO, SCH_MAP, SCH_TAP, SCH_WHILE,
    SCH_ADD_DELAY, SCH_MOD_DELAY
};

typedef struct flick_sched {
    flick_header_t header;
    int32_t kind;
    int32_t i_arg;
    int32_t has_dur;
    int32_t has_times;
    double f_arg;
    uint32_t aux_u1, aux_u2;
    flick_duration_t *dur;
    struct flick_sched *a;
    struct flick_sched *b;
    flick_array_t *list;
    flick_eff_unary_fn cb_fn;
    void *cb_cl;
} flick_sched_t;

typedef struct sched_counter {
    int32_t n;
    double start, prev;
} sched_counter_t;

typedef struct sched_meta {
    uint64_t input; uint32_t input_is_ptr;
    uint64_t output; uint32_t output_is_ptr;
    flick_duration_t *dur;
    int32_t attempt;
    double start, now, elapsed, since;
} sched_meta_t;

struct sched_inst {
    flick_sched_t *s;
    sched_counter_t ctr;
    double fib_a, fib_b, fx_start, fx_last;
    int32_t side;
    struct sched_inst *sub1;
    struct sched_inst *sub2;
    struct sched_inst **subs;
    uint32_t nsubs;
};

static void drop_sched(flick_header_t *hdr) {
    flick_sched_t *s = (flick_sched_t *)hdr;
    if (s->dur != NULL) flick_rc_release((flick_header_t *)s->dur);
    if (s->a != NULL) flick_rc_release(&s->a->header);
    if (s->b != NULL) flick_rc_release(&s->b->header);
    if (s->list != NULL) flick_rc_release(&s->list->header);
    if (s->cb_cl != NULL) flick_rc_release((flick_header_t *)s->cb_cl);
}

static flick_sched_t *alloc_sched(int32_t kind) {
    flick_sched_t *s = (flick_sched_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_sched_t), (uint16_t)FLICK_TAG_FOREIGN, drop_sched);
    if (s == NULL) abort();
    s->kind = kind; s->i_arg = 0; s->has_dur = 0; s->has_times = 0;
    s->f_arg = 0.0; s->aux_u1 = 0u; s->aux_u2 = 0u;
    s->dur = NULL; s->a = NULL; s->b = NULL; s->list = NULL;
    s->cb_fn = NULL; s->cb_cl = NULL;
    return s;
}

static void *box_i32(int32_t v) {
    typedef struct { flick_header_t h; int32_t tag; int32_t val; } box_i32_t;
    box_i32_t *b = (box_i32_t *)flick_rc_alloc((uint32_t)sizeof(box_i32_t), FLICK_TAG_BOX, NULL);
    b->tag = 0; b->val = v; return b;
}

static void *box_f64(double v) {
    typedef struct { flick_header_t h; int32_t tag; double val; } box_f64_t;
    box_f64_t *b = (box_f64_t *)flick_rc_alloc((uint32_t)sizeof(box_f64_t), FLICK_TAG_BOX, NULL);
    b->tag = 0; b->val = v; return b;
}

static void *box_bits(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u) {
        if (bits != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
        return (void *)(uintptr_t)bits;
    }
    return box_i32((int32_t)bits);
}

static void *make_meta_dict(const sched_meta_t *m) {
    flick_dict_t *d = flick_dict_new(8u);
    static const char *const keys[8] = {
        "attempt", "duration", "elapsed", "elapsedSincePrevious",
        "input", "now", "output", "start"
    };
    void *vals[8] = {
        box_i32(m->attempt),
        m->dur != NULL ? (void *)flick_rc_retain((flick_header_t *)m->dur) : (void *)flick_dur_zero(),
        box_f64(m->elapsed), box_f64(m->since),
        box_bits(m->input, m->input_is_ptr), box_f64(m->now),
        box_bits(m->output, m->output_is_ptr), box_f64(m->start)
    };
    for (int i = 0; i < 8; ++i) {
        flick_dict_set(d, keys[i], (flick_header_t *)vals[i]);
        if (vals[i] != NULL) flick_rc_release((flick_header_t *)vals[i]);
    }
    return d;
}

static sched_meta_t ctr_next(sched_counter_t *c, double now, uint64_t inp, uint32_t inp_ptr) {
    double since = 0.0;
    if (c->n == 0) c->start = now;
    else since = now - c->prev;
    c->prev = now; c->n += 1;
    sched_meta_t m = { inp, inp_ptr, 0u, 0u, NULL, c->n, c->start, now, now - c->start, since };
    return m;
}

sched_inst_t *flick_sched_inst_new(void *sched_raw) {
    flick_sched_t *s = (flick_sched_t *)sched_raw;
    sched_inst_t *inst = (sched_inst_t *)calloc(1u, sizeof(sched_inst_t));
    if (inst == NULL) abort();
    inst->s = s;
    if (s->kind == SCH_FIBONACCI) {
        inst->fib_a = 0.0;
        inst->fib_b = flick_dur_to_millis_f64(s->dur);
    }
    if (s->a != NULL && s->kind != SCH_CONCAT && s->kind != SCH_CONCAT_RES) {
        inst->sub1 = flick_sched_inst_new(s->a);
    }
    if (s->list != NULL) {
        inst->nsubs = s->list->len;
        inst->subs = (sched_inst_t **)calloc(inst->nsubs, sizeof(sched_inst_t *));
        for (uint32_t i = 0u; i < inst->nsubs; ++i) {
            flick_sched_t *sub_s = (flick_sched_t *)flick_array_load_ptr_retained(s->list, i);
            inst->subs[i] = flick_sched_inst_new(sub_s);
            flick_rc_release(&sub_s->header);
        }
    }
    return inst;
}

void flick_sched_inst_free(sched_inst_t *inst) {
    if (inst == NULL) return;
    if (inst->sub1 != NULL) flick_sched_inst_free(inst->sub1);
    if (inst->sub2 != NULL) flick_sched_inst_free(inst->sub2);
    if (inst->subs != NULL) {
        for (uint32_t i = 0u; i < inst->nsubs; ++i) flick_sched_inst_free(inst->subs[i]);
        free(inst->subs);
    }
    free(inst);
}

static void drop_adt1(flick_header_t *hdr) {
    typedef struct { flick_header_t h; int32_t tag; void *p; } adt1_t;
    adt1_t *a = (adt1_t *)hdr;
    if (a->p != NULL) flick_rc_release((flick_header_t *)a->p);
}

static void *make_result_adt(uint32_t tag, uint64_t bits, uint32_t is_ptr) {
    typedef struct { flick_header_t h; int32_t tag; void *p; } adt1_t;
    adt1_t *a = (adt1_t *)flick_rc_alloc((uint32_t)sizeof(adt1_t), FLICK_TAG_ADT, drop_adt1);
    a->tag = (int32_t)tag;
    a->p = box_bits(bits, is_ptr);
    if ((is_ptr & 1u) != 0u && bits != 0u) flick_rc_release((flick_header_t *)(uintptr_t)bits);
    return a;
}

static int zero_millis(double ms) {
    flick_duration_t *d = flick_dur_from_millis_unchecked(ms);
    int z = flick_dur_is_zero(d);
    flick_rc_release((flick_header_t *)d);
    return z;
}

sched_step_out_t flick_sched_inst_step(sched_inst_t *inst, double now, uint64_t inp, uint32_t inp_ptr) {
    flick_sched_t *s = inst->s;
    sched_step_out_t r = { 0u, 0u, NULL, 0 };
    switch (s->kind) {
    case SCH_SPACED: {
        sched_meta_t m = ctr_next(&inst->ctr, now, inp, inp_ptr);
        r.out = (uint64_t)(uint32_t)(m.attempt - 1);
        r.delay = flick_rc_retain((flick_header_t *)s->dur);
        return r;
    }
    case SCH_ONCE: {
        sched_meta_t m = ctr_next(&inst->ctr, now, inp, inp_ptr);
        r.out = 0u;
        r.done = m.attempt > 1 ? 1 : 0;
        r.delay = r.done ? NULL : flick_dur_zero();
        return r;
    }
    case SCH_IDENTITY: {
        if ((inp_ptr & 1u) != 0u && inp != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)inp);
        r.out = inp; r.out_is_ptr = inp_ptr; r.delay = flick_dur_zero();
        return r;
    }
    case SCH_DURATION: {
        sched_meta_t m = ctr_next(&inst->ctr, now, inp, inp_ptr);
        if (m.attempt == 1) {
            r.out = (uint64_t)(uintptr_t)flick_rc_retain((flick_header_t *)s->dur);
            r.out_is_ptr = 1u;
            r.delay = flick_rc_retain((flick_header_t *)s->dur);
            return r;
        }
        r.out = (uint64_t)(uintptr_t)flick_dur_zero(); r.out_is_ptr = 1u; r.done = 1;
        return r;
    }
    case SCH_DURING: {
        sched_meta_t m = ctr_next(&inst->ctr, now, inp, inp_ptr);
        flick_duration_t *el = flick_dur_from_millis_unchecked(m.elapsed);
        r.out = (uint64_t)(uintptr_t)el; r.out_is_ptr = 1u;
        r.done = m.elapsed > flick_dur_to_millis_f64(s->dur) ? 1 : 0;
        r.delay = r.done ? NULL : flick_dur_zero();
        return r;
    }
    case SCH_EXPONENTIAL: {
        sched_meta_t m = ctr_next(&inst->ctr, now, inp, inp_ptr);
        double ms = flick_dur_to_millis_f64(s->dur) * sched_pow_int(s->f_arg, m.attempt - 1);
        flick_duration_t *d = flick_dur_from_millis_unchecked(ms);
        r.out = (uint64_t)(uintptr_t)flick_rc_retain((flick_header_t *)d);
        r.out_is_ptr = 1u; r.delay = d;
        return r;
    }
    case SCH_FIBONACCI: {
        flick_duration_t *d = flick_dur_from_millis_unchecked(inst->fib_b);
        double nx = inst->fib_a + inst->fib_b;
        inst->fib_a = inst->fib_b; inst->fib_b = nx;
        r.out = (uint64_t)(uintptr_t)flick_rc_retain((flick_header_t *)d);
        r.out_is_ptr = 1u; r.delay = d;
        return r;
    }
    case SCH_FIXED: {
        sched_meta_t m = ctr_next(&inst->ctr, now, inp, inp_ptr);
        double w = flick_dur_to_millis_f64(s->dur);
        r.out = (uint64_t)(uint32_t)(m.attempt - 1);
        if (w == 0.0) { r.delay = flick_dur_zero(); return r; }
        if (m.attempt == 1) { inst->fx_start = m.now; inst->fx_last = m.now + w; r.delay = flick_dur_from_millis_unchecked(w); return r; }
        int behind = m.now > inst->fx_last + w;
        double bnd = w - sched_fmod(m.now - inst->fx_start, w);
        double dl = behind ? 0.0 : (zero_millis(bnd) ? w : bnd);
        inst->fx_last = behind ? m.now : m.now + dl;
        r.delay = flick_dur_from_millis_unchecked(dl);
        return r;
    }
    case SCH_WINDOWED: {
        sched_meta_t m = ctr_next(&inst->ctr, now, inp, inp_ptr);
        double w = flick_dur_to_millis_f64(s->dur);
        r.out = (uint64_t)(uint32_t)(m.attempt - 1);
        if (w == 0.0) { r.delay = flick_dur_zero(); return r; }
        double dl = w - sched_fmod(m.elapsed, w);
        if (zero_millis(dl)) dl = w;
        r.delay = flick_dur_from_millis_unchecked(dl);
        return r;
    }
    case SCH_PASSTHROUGH: {
        sched_step_out_t sr = flick_sched_inst_step(inst->sub1, now, inp, inp_ptr);
        if ((sr.out_is_ptr & 1u) != 0u && sr.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)sr.out);
        if ((inp_ptr & 1u) != 0u && inp != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)inp);
        sr.out = inp; sr.out_is_ptr = inp_ptr;
        return sr;
    }
    case SCH_JITTERED: {
        sched_step_out_t sr = flick_sched_inst_step(inst->sub1, now, inp, inp_ptr);
        if (sr.done) return sr;
        double rnd = flick_posix_random_next();
        double ms = flick_dur_to_millis_f64((flick_duration_t *)sr.delay);
        flick_rc_release((flick_header_t *)sr.delay);
        sr.delay = flick_dur_from_millis_unchecked(ms * 0.8 * (1.0 - rnd) + ms * 1.2 * rnd);
        return sr;
    }
    case SCH_UP_TO: {
        sched_step_out_t sr = flick_sched_inst_step(inst->sub1, now, inp, inp_ptr);
        if (sr.done) return sr;
        sched_meta_t m = ctr_next(&inst->ctr, now, inp, inp_ptr);
        int ok = 1;
        if (s->has_times && m.attempt > s->i_arg) ok = 0;
        if (ok && s->has_dur) {
            flick_duration_t *el = flick_dur_from_millis_unchecked(m.elapsed);
            if (flick_dur_cmp(el, s->dur) > 0) ok = 0;
            flick_rc_release((flick_header_t *)el);
        }
        if (!ok) { sr.done = 1; if (sr.delay != NULL) { flick_rc_release((flick_header_t *)sr.delay); sr.delay = NULL; } }
        return sr;
    }
    case SCH_MAX:
    case SCH_MIN: {
        flick_duration_t *pick = NULL;
        int any_done = 0;
        for (uint32_t i = 0u; i < inst->nsubs; ++i) {
            sched_step_out_t sr = flick_sched_inst_step(inst->subs[i], now, inp, inp_ptr);
            if ((sr.out_is_ptr & 1u) != 0u && sr.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)sr.out);
            if (sr.done) {
                any_done = 1;
                if (sr.delay != NULL) flick_rc_release((flick_header_t *)sr.delay);
            } else {
                flick_duration_t *sd = (flick_duration_t *)sr.delay;
                if (pick == NULL) { pick = sd; }
                else {
                    int c = flick_dur_cmp(pick, sd);
                    if ((s->kind == SCH_MAX && c < 0) || (s->kind == SCH_MIN && c > 0)) {
                        flick_rc_release((flick_header_t *)pick); pick = sd;
                    } else { flick_rc_release((flick_header_t *)sd); }
                }
            }
        }
        if ((s->kind == SCH_MAX && any_done) || pick == NULL) {
            if (pick != NULL) flick_rc_release((flick_header_t *)pick);
            r.out = (uint64_t)(uintptr_t)flick_dur_zero(); r.out_is_ptr = 1u; r.done = 1;
            return r;
        }
        r.out = (uint64_t)(uintptr_t)flick_rc_retain((flick_header_t *)pick);
        r.out_is_ptr = 1u; r.delay = pick;
        return r;
    }
    case SCH_CONCAT:
    case SCH_CONCAT_RES: {
        if (inst->side == 0) { inst->side = 1; inst->sub1 = flick_sched_inst_new(s->a); }
        if (inst->side == 1) {
            sched_step_out_t sr = flick_sched_inst_step(inst->sub1, now, inp, inp_ptr);
            if (!sr.done) {
                if (s->kind == SCH_CONCAT_RES) { sr.out = (uint64_t)(uintptr_t)make_result_adt(s->aux_u2, sr.out, sr.out_is_ptr); sr.out_is_ptr = 1u; }
                return sr;
            }
            if ((sr.out_is_ptr & 1u) != 0u && sr.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)sr.out);
            if (sr.delay != NULL) flick_rc_release((flick_header_t *)sr.delay);
            flick_sched_inst_free(inst->sub1); inst->sub1 = NULL;
            inst->side = 2; inst->sub2 = flick_sched_inst_new(s->b);
        }
        sched_step_out_t sr = flick_sched_inst_step(inst->sub2, now, inp, inp_ptr);
        if (s->kind == SCH_CONCAT_RES) { sr.out = (uint64_t)(uintptr_t)make_result_adt(s->aux_u1, sr.out, sr.out_is_ptr); sr.out_is_ptr = 1u; }
        return sr;
    }
    case SCH_MAP:
    case SCH_TAP:
    case SCH_WHILE:
    case SCH_ADD_DELAY:
    case SCH_MOD_DELAY: {
        sched_step_out_t sr = flick_sched_inst_step(inst->sub1, now, inp, inp_ptr);
        if (sr.done && s->kind != SCH_MAP) return sr;
        sched_meta_t m = ctr_next(&inst->ctr, now, inp, inp_ptr);
        m.output = sr.out; m.output_is_ptr = sr.out_is_ptr; m.dur = (flick_duration_t *)sr.delay;
        void *md = make_meta_dict(&m);
        uint64_t cb_out = s->cb_fn(s->cb_cl, (uint64_t)(uintptr_t)md);
        if (s->kind == SCH_MAP) {
            if ((sr.out_is_ptr & 1u) != 0u && sr.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)sr.out);
            sr.out = cb_out; sr.out_is_ptr = s->aux_u1;
        } else if (s->kind == SCH_WHILE) {
            if ((cb_out & 1u) == 0u) { sr.done = 1; if (sr.delay != NULL) { flick_rc_release((flick_header_t *)sr.delay); sr.delay = NULL; } }
        } else if (s->kind == SCH_MOD_DELAY) {
            if (sr.delay != NULL) flick_rc_release((flick_header_t *)sr.delay);
            sr.delay = (flick_duration_t *)(uintptr_t)cb_out;
        } else if (s->kind == SCH_ADD_DELAY) {
            flick_duration_t *add = (flick_duration_t *)(uintptr_t)cb_out;
            flick_duration_t *sum = flick_dur_add(add, (flick_duration_t *)sr.delay);
            flick_rc_release((flick_header_t *)add);
            if (sr.delay != NULL) flick_rc_release((flick_header_t *)sr.delay);
            sr.delay = sum;
        }
        return sr;
    }
    default: r.done = 1; return r;
    }
}

/* ---------------- Public constructors & combinators ---------------- */

void *flick_sched_spaced(void *dur) { flick_sched_t *s = alloc_sched(SCH_SPACED); s->dur = (flick_duration_t *)dur; return s; }
void *flick_sched_forever(void) { return flick_sched_spaced(flick_dur_zero()); }
void *flick_sched_once(void) { return alloc_sched(SCH_ONCE); }
void *flick_sched_identity(void) { return alloc_sched(SCH_IDENTITY); }
void *flick_sched_recurs(int32_t times) { return flick_sched_up_to(0, NULL, 1, times, flick_sched_forever()); }
void *flick_sched_fixed(void *dur) { flick_sched_t *s = alloc_sched(SCH_FIXED); s->dur = (flick_duration_t *)dur; return s; }
void *flick_sched_windowed(void *dur) { flick_sched_t *s = alloc_sched(SCH_WINDOWED); s->dur = (flick_duration_t *)dur; return s; }
void *flick_sched_duration(void *dur) { flick_sched_t *s = alloc_sched(SCH_DURATION); s->dur = (flick_duration_t *)dur; return s; }
void *flick_sched_during(void *dur) { flick_sched_t *s = alloc_sched(SCH_DURING); s->dur = (flick_duration_t *)dur; return s; }
void *flick_sched_exponential(void *base_dur, double factor) { flick_sched_t *s = alloc_sched(SCH_EXPONENTIAL); s->dur = (flick_duration_t *)base_dur; s->f_arg = factor; return s; }
void *flick_sched_fibonacci(void *one_dur) { flick_sched_t *s = alloc_sched(SCH_FIBONACCI); s->dur = (flick_duration_t *)one_dur; return s; }
void *flick_sched_jittered(void *inner) { flick_sched_t *s = alloc_sched(SCH_JITTERED); s->a = (flick_sched_t *)inner; return s; }
void *flick_sched_passthrough(void *inner) { flick_sched_t *s = alloc_sched(SCH_PASSTHROUGH); s->a = (flick_sched_t *)inner; return s; }
void *flick_sched_concat(void *second, void *first) { flick_sched_t *s = alloc_sched(SCH_CONCAT); s->a = (flick_sched_t *)first; s->b = (flick_sched_t *)second; return s; }
void *flick_sched_concat_result(void *second, void *first, uint32_t ok_tag, uint32_t err_tag) {
    flick_sched_t *s = alloc_sched(SCH_CONCAT_RES); s->a = (flick_sched_t *)first; s->b = (flick_sched_t *)second; s->aux_u1 = ok_tag; s->aux_u2 = err_tag; return s;
}
void *flick_sched_combine(void *scheds_arr, int32_t is_max) { flick_sched_t *s = alloc_sched(is_max ? SCH_MAX : SCH_MIN); s->list = (flick_array_t *)scheds_arr; return s; }
void *flick_sched_up_to(int32_t has_dur, void *dur, int32_t has_times, int32_t times, void *inner) {
    flick_sched_t *s = alloc_sched(SCH_UP_TO); s->has_dur = has_dur; s->dur = (flick_duration_t *)dur; s->has_times = has_times; s->i_arg = times; s->a = (flick_sched_t *)inner; return s;
}
void *flick_sched_map(flick_eff_unary_fn fn, void *cl, uint32_t out_is_ptr, void *inner) { flick_sched_t *s = alloc_sched(SCH_MAP); s->cb_fn = fn; s->cb_cl = cl; s->aux_u1 = out_is_ptr; s->a = (flick_sched_t *)inner; return s; }
void *flick_sched_tap(flick_eff_unary_fn fn, void *cl, void *inner) { flick_sched_t *s = alloc_sched(SCH_TAP); s->cb_fn = fn; s->cb_cl = cl; s->a = (flick_sched_t *)inner; return s; }
void *flick_sched_while(flick_eff_unary_fn fn, void *cl, void *inner) { flick_sched_t *s = alloc_sched(SCH_WHILE); s->cb_fn = fn; s->cb_cl = cl; s->a = (flick_sched_t *)inner; return s; }
void *flick_sched_add_delay(flick_eff_unary_fn fn, void *cl, void *inner) { flick_sched_t *s = alloc_sched(SCH_ADD_DELAY); s->cb_fn = fn; s->cb_cl = cl; s->a = (flick_sched_t *)inner; return s; }
void *flick_sched_modify_delay(flick_eff_unary_fn fn, void *cl, void *inner) { flick_sched_t *s = alloc_sched(SCH_MOD_DELAY); s->cb_fn = fn; s->cb_cl = cl; s->a = (flick_sched_t *)inner; return s; }
#endif
