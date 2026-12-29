/*
 * Exact millisecond / nanosecond / infinite `Duration` implementation matching
 * JS Effect `Duration` and Go `runtime-go/flickrt/duration.go`. Freestanding C99.
 */
#include "flick_native_duration.h"
#include "flick_native_ext.h"

enum { DUR_MILLIS = 0, DUR_NANOS = 1, DUR_INF = 2 };

struct flick_duration {
    flick_header_t header;
    int32_t tag;
    double millis;
    flick_bigint_t *nanos;
};

static uint64_t dur_f64_bits(double x) {
    union { double d; uint64_t u; } c; c.d = x; return c.u;
}
static double dur_bits_f64(uint64_t u) {
    union { double d; uint64_t u; } c; c.u = u; return c.d;
}
static bool dur_isnan(double x) { return x != x; }
static bool dur_isinf(double x) {
    return (dur_f64_bits(x) & UINT64_C(0x7FFFFFFFFFFFFFFF)) == UINT64_C(0x7FF0000000000000);
}
static double dur_fabs(double x) { return dur_bits_f64(dur_f64_bits(x) & UINT64_C(0x7FFFFFFFFFFFFFFF)); }
static double dur_trunc(double x) {
    uint64_t b = dur_f64_bits(x);
    int32_t exp = (int32_t)((b >> 52u) & UINT64_C(0x7FF)) - 1023;
    if (exp < 0) return dur_bits_f64(b & UINT64_C(0x8000000000000000));
    if (exp >= 52) return x;
    uint64_t mask = ~((UINT64_C(1) << (uint32_t)(52 - exp)) - UINT64_C(1));
    return dur_bits_f64(b & mask);
}
static double dur_round_away(double x) {
    double a = dur_fabs(x);
    double t = dur_trunc(a);
    if (a - t >= 0.5) t += 1.0;
    return (dur_f64_bits(x) >> 63u) ? -t : t;
}

static void drop_dur(flick_header_t *hdr) {
    flick_duration_t *d = (flick_duration_t *)hdr;
    if (d->nanos != NULL) flick_rc_release(&d->nanos->header);
}

static flick_duration_t *alloc_dur(int32_t tag, double ms, flick_bigint_t *ns) {
    flick_duration_t *d = (flick_duration_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_duration_t), FLICK_TAG_FOREIGN, drop_dur);
    if (d == NULL) return NULL;
    d->tag = tag;
    d->millis = ms;
    d->nanos = ns;
    return d;
}

static flick_utf16_t *err_cstr(const char *s) {
    uint32_t n = 0u;
    while (s[n] != '\0') n++;
    return flick_utf16_from_ascii(s, n);
}

static flick_bigint_t *bi_from_f64_round(double x) {
    int32_t ok = 0;
    flick_bigint_t *b = flick_bigint_from_f64(dur_round_away(x), &ok);
    return (ok && b != NULL) ? b : flick_bigint_from_i64(0);
}
static flick_bigint_t *bi_exact_int(double x) {
    int32_t ok = 0;
    flick_bigint_t *b = flick_bigint_from_f64(x, &ok);
    return (ok && b != NULL) ? b : flick_bigint_from_i64(0);
}
static void bi_rel(flick_bigint_t *b) { if (b != NULL) flick_rc_release(&b->header); }
static flick_duration_t *dur_fail(flick_utf16_t **err_out, const char *msg) {
    if (err_out != NULL) *err_out = err_cstr(msg);
    return NULL;
}

flick_duration_t *flick_dur_zero(void) { return alloc_dur(DUR_MILLIS, 0.0, NULL); }
flick_duration_t *flick_dur_infinity(void) {
    return alloc_dur(DUR_INF, dur_bits_f64(UINT64_C(0x7FF0000000000000)), NULL);
}

flick_duration_t *flick_dur_from_millis_unchecked(double ms) {
    if (dur_isnan(ms) || ms == 0.0) return flick_dur_zero();
    if (dur_isinf(ms)) return ms > 0.0 ? flick_dur_infinity() : flick_dur_zero();
    if (ms != dur_trunc(ms)) {
        flick_bigint_t *ns = bi_from_f64_round(ms * 1e6);
        if (ns->sign == 0) { bi_rel(ns); return flick_dur_zero(); }
        return alloc_dur(DUR_NANOS, ms, ns);
    }
    return alloc_dur(DUR_MILLIS, ms, NULL);
}

static flick_duration_t *dur_from_nanos_owned(flick_bigint_t *ns) {
    if (ns == NULL || ns->sign == 0) { bi_rel(ns); return flick_dur_zero(); }
    return alloc_dur(DUR_NANOS, 0.0, ns);
}

static flick_bigint_t *dur_to_nanos_owned(const flick_duration_t *d) {
    if (d == NULL) return flick_bigint_from_i64(0);
    if (d->tag == DUR_NANOS && d->nanos != NULL) {
        (void)flick_rc_retain(&d->nanos->header);
        return d->nanos;
    }
    if (d->millis == dur_trunc(d->millis)) {
        flick_bigint_t *m = bi_exact_int(d->millis), *mil = flick_bigint_from_i64(1000000);
        flick_bigint_t *res = flick_bigint_mul(m, mil);
        bi_rel(m); bi_rel(mil);
        return res;
    }
    return bi_from_f64_round(d->millis * 1e6);
}

flick_duration_t *flick_dur_from_unit(double n, double millis_per, const char *unit, flick_utf16_t **err_out) {
    (void)unit;
    if (dur_isnan(n)) return dur_fail(err_out, "NaN is not a duration");
    if (n < 0.0) return dur_fail(err_out, "duration is negative");
    double ms = n * millis_per;
    if (dur_isinf(ms)) return dur_fail(err_out, "duration overflows");
    return flick_dur_from_millis_unchecked(ms);
}

flick_duration_t *flick_dur_from_nanos(const flick_bigint_t *ns, flick_utf16_t **err_out) {
    if (ns == NULL) return flick_dur_zero();
    if (ns->sign < 0) return dur_fail(err_out, "nanos: negative");
    if (ns->sign == 0) return flick_dur_zero();
    (void)flick_rc_retain(&((flick_bigint_t *)ns)->header);
    return alloc_dur(DUR_NANOS, 0.0, (flick_bigint_t *)ns);
}

flick_duration_t *flick_dur_from_micros(const flick_bigint_t *us, flick_utf16_t **err_out) {
    if (us == NULL) return flick_dur_zero();
    if (us->sign < 0) return dur_fail(err_out, "micros: negative");
    if (us->sign == 0) return flick_dur_zero();
    flick_bigint_t *k = flick_bigint_from_i64(1000), *ns = flick_bigint_mul(us, k);
    bi_rel(k);
    return dur_from_nanos_owned(ns);
}

double flick_dur_to_millis_f64(const flick_duration_t *d) {
    if (d == NULL) return 0.0;
    if (d->tag == DUR_INF) return dur_bits_f64(UINT64_C(0x7FF0000000000000));
    if (d->tag == DUR_NANOS && d->nanos != NULL) return flick_bigint_to_f64(d->nanos) / 1e6;
    return d->millis;
}

int32_t flick_dur_tag(const flick_duration_t *d) {
    return d != NULL ? d->tag : DUR_MILLIS;
}

double flick_dur_raw_millis(const flick_duration_t *d) {
    return d != NULL ? d->millis : 0.0;
}

flick_bigint_t *flick_dur_raw_nanos(const flick_duration_t *d) {
    return dur_to_nanos_owned(d);
}

int32_t flick_dur_is_finite(const flick_duration_t *d) {
    return (d != NULL && d->tag != DUR_INF) ? 1 : 0;
}

int32_t flick_dur_is_zero(const flick_duration_t *d) {
    if (d == NULL) return 1;
    if (d->tag == DUR_INF) return 0;
    if (d->tag == DUR_NANOS) return (d->nanos == NULL || d->nanos->sign == 0) ? 1 : 0;
    return d->millis == 0.0 ? 1 : 0;
}

int32_t flick_dur_is_positive(const flick_duration_t *d) {
    if (d == NULL) return 0;
    if (d->tag == DUR_INF) return 1;
    if (d->tag == DUR_NANOS) return (d->nanos != NULL && d->nanos->sign > 0) ? 1 : 0;
    return d->millis > 0.0 ? 1 : 0;
}

int32_t flick_dur_to_millis_opt(const flick_duration_t *d, double *out) {
    if (d == NULL || d->tag == DUR_INF) return 0;
    if (out != NULL) *out = flick_dur_to_millis_f64(d);
    return 1;
}

flick_bigint_t *flick_dur_to_nanos_opt(const flick_duration_t *d) {
    if (d == NULL || d->tag == DUR_INF) return NULL;
    return dur_to_nanos_owned(d);
}

int32_t flick_dur_to_hr_time(const flick_duration_t *d, double *sec_out, double *ns_out) {
    if (d == NULL || d->tag == DUR_INF) return 0;
    flick_bigint_t *n = dur_to_nanos_owned(d);
    flick_bigint_t *b = flick_bigint_from_i64(1000000000);
    flick_bigint_t *s = flick_bigint_div(n, b);
    flick_bigint_t *r = flick_bigint_rem(n, b);
    if (sec_out) *sec_out = flick_bigint_to_f64(s);
    if (ns_out) *ns_out = flick_bigint_to_f64(r);
    flick_rc_release(&n->header);
    flick_rc_release(&b->header);
    flick_rc_release(&s->header);
    flick_rc_release(&r->header);
    return 1;
}

static int32_t bi_saturate_i32(const flick_bigint_t *b) {
    if (b == NULL || b->sign == 0) return 0;
    if (b->len > 1u || b->limbs[0] > 0x7FFFFFFFu) return INT32_MAX;
    return (int32_t)b->limbs[0];
}

void flick_dur_parts(const flick_duration_t *d, int32_t out6[6]) {
    if (d == NULL || d->tag == DUR_INF) {
        for (int i = 0; i < 6; ++i) out6[i] = INT32_MAX;
        return;
    }
    static const int64_t pers[6] = {
        INT64_C(86400000000000), INT64_C(3600000000000), INT64_C(60000000000),
        INT64_C(1000000000), INT64_C(1000000), INT64_C(1)
    };
    static const int64_t mods[6] = { 0, 24, 60, 60, 1000, 1000000 };
    flick_bigint_t *n = dur_to_nanos_owned(d);
    for (int i = 0; i < 6; ++i) {
        flick_bigint_t *p = flick_bigint_from_i64(pers[i]);
        flick_bigint_t *q = flick_bigint_div(n, p);
        flick_rc_release(&p->header);
        if (mods[i] > 0) {
            flick_bigint_t *m = flick_bigint_from_i64(mods[i]);
            flick_bigint_t *r = flick_bigint_rem(q, m);
            flick_rc_release(&m->header);
            flick_rc_release(&q->header);
            q = r;
        }
        out6[i] = bi_saturate_i32(q);
        flick_rc_release(&q->header);
    }
    flick_rc_release(&n->header);
}

flick_duration_t *flick_dur_add(const flick_duration_t *a, const flick_duration_t *b) {
    if (a == NULL || b == NULL) return flick_dur_zero();
    if (a->tag == DUR_INF || b->tag == DUR_INF) return flick_dur_infinity();
    if (a->tag == DUR_MILLIS && b->tag == DUR_MILLIS) return flick_dur_from_millis_unchecked(a->millis + b->millis);
    flick_bigint_t *na = dur_to_nanos_owned(a), *nb = dur_to_nanos_owned(b), *sum = flick_bigint_add(na, nb);
    bi_rel(na); bi_rel(nb);
    return dur_from_nanos_owned(sum);
}

flick_duration_t *flick_dur_sub(const flick_duration_t *self, const flick_duration_t *that, flick_utf16_t **err_out) {
    if (self == NULL || that == NULL) return flick_dur_zero();
    if (self->tag == DUR_INF) return (that->tag == DUR_INF) ? flick_dur_zero() : flick_dur_infinity();
    if (that->tag == DUR_INF) return dur_fail(err_out, "subtract: the result is negative");
    if (self->tag == DUR_MILLIS && that->tag == DUR_MILLIS) {
        double diff = self->millis - that->millis;
        if (diff < 0.0) return dur_fail(err_out, "subtract: the result is negative");
        return flick_dur_from_millis_unchecked(diff);
    }
    flick_bigint_t *na = dur_to_nanos_owned(self), *nb = dur_to_nanos_owned(that), *diff = flick_bigint_sub(na, nb);
    bi_rel(na); bi_rel(nb);
    if (diff->sign < 0) { bi_rel(diff); return dur_fail(err_out, "subtract: the result is negative"); }
    return dur_from_nanos_owned(diff);
}

flick_duration_t *flick_dur_times(const flick_duration_t *self, double k, flick_utf16_t **err_out) {
    if (dur_isnan(k) || k < 0.0) return dur_fail(err_out, "times: negative or NaN");
    if (self == NULL) return flick_dur_zero();
    if (self->tag == DUR_INF) return k == 0.0 ? flick_dur_zero() : flick_dur_infinity();
    if (self->tag == DUR_MILLIS) {
        if (dur_isinf(k)) return self->millis == 0.0 ? flick_dur_zero() : flick_dur_infinity();
        return flick_dur_from_millis_unchecked(self->millis * k);
    }
    if (dur_isinf(k)) return (self->nanos == NULL || self->nanos->sign == 0) ? flick_dur_zero() : flick_dur_infinity();
    if (k == dur_trunc(k)) {
        flick_bigint_t *bk = bi_exact_int(k), *p = flick_bigint_mul(self->nanos, bk);
        bi_rel(bk);
        return dur_from_nanos_owned(p);
    }
    double num = k;
    uint32_t shift = 0u;
    while (num != dur_trunc(num) && shift < 1075u) { num *= 2.0; shift++; }
    flick_bigint_t *bnum = bi_exact_int(num), *p = flick_bigint_mul(self->nanos, bnum);
    bi_rel(bnum);
    flick_bigint_t *one = flick_bigint_from_i64(1), *bsh = flick_bigint_from_i64((int64_t)shift);
    flick_bigint_t *den = flick_bigint_shl(one, bsh);
    flick_bigint_t *q = flick_bigint_div(p, den), *r = flick_bigint_rem(p, den), *r2 = flick_bigint_add(r, r);
    if (flick_bigint_cmp(r2, den) >= 0) {
        flick_bigint_t *q1 = flick_bigint_add(q, one);
        bi_rel(q); q = q1;
    }
    bi_rel(r2); bi_rel(r); bi_rel(den); bi_rel(bsh); bi_rel(one); bi_rel(p);
    return dur_from_nanos_owned(q);
}

flick_duration_t *flick_dur_divide(const flick_duration_t *self, double by, flick_utf16_t **err_out) {
    if (by <= 0.0 || dur_isinf(by) || dur_isnan(by)) return dur_fail(err_out, "divide: invalid divisor");
    if (self == NULL) return flick_dur_zero();
    if (self->tag == DUR_INF) return flick_dur_infinity();
    if (self->tag == DUR_MILLIS) return flick_dur_from_millis_unchecked(self->millis / by);
    if (by != dur_trunc(by)) return dur_fail(err_out, "divide: non-integer divisor for nanos");
    flick_bigint_t *bby = bi_exact_int(by), *q = flick_bigint_div(self->nanos, bby);
    bi_rel(bby);
    return dur_from_nanos_owned(q);
}

int32_t flick_dur_cmp(const flick_duration_t *a, const flick_duration_t *b) {
    if (a == b) return 0;
    int ai = (a != NULL && a->tag == DUR_INF) ? 1 : 0, bi = (b != NULL && b->tag == DUR_INF) ? 1 : 0;
    if (ai || bi) return ai - bi;
    if (a->tag == DUR_MILLIS && b->tag == DUR_MILLIS) return a->millis < b->millis ? -1 : (a->millis > b->millis ? 1 : 0);
    flick_bigint_t *na = dur_to_nanos_owned(a), *nb = dur_to_nanos_owned(b);
    int32_t c = flick_bigint_cmp(na, nb);
    bi_rel(na); bi_rel(nb);
    return c;
}

static uint32_t append_cstr(char *buf, uint32_t pos, const char *s) {
    while (*s != '\0') buf[pos++] = *s++;
    return pos;
}

static uint32_t append_u64(char *buf, uint32_t pos, uint64_t v) {
    char tmp[32];
    uint32_t n = 0u;
    do { tmp[n++] = (char)('0' + (v % 10u)); v /= 10u; } while (v > 0u);
    while (n > 0u) buf[pos++] = tmp[--n];
    return pos;
}

flick_utf16_t *flick_dur_format(const flick_duration_t *d) {
    if (d == NULL || flick_dur_is_zero(d)) return flick_utf16_from_ascii("0", 1u);
    if (d->tag == DUR_INF) return flick_utf16_from_ascii("Infinity", 8u);
    int32_t p[6];
    flick_dur_parts(d, p);
    char buf[128];
    uint32_t pos = 0u;
    static const char *const suf[6] = { "d", "h", "m", "s", "ms", "ns" };
    flick_bigint_t *n = dur_to_nanos_owned(d), *day_ns = flick_bigint_from_i64(INT64_C(86400000000000));
    flick_bigint_t *days_bi = flick_bigint_div(n, day_ns);
    bi_rel(day_ns); bi_rel(n);
    if (days_bi->sign > 0) {
        flick_utf16_t *du = flick_utf16_from_f64(flick_bigint_to_f64(days_bi));
        for (uint32_t i = 0u; du != NULL && i < du->len && pos < 90u; ++i) buf[pos++] = (char)du->units[i];
        if (du != NULL) flick_rc_release(&du->header);
        pos = append_cstr(buf, pos, "d");
    }
    bi_rel(days_bi);
    for (int i = 1; i < 6; ++i) {
        if (p[i] != 0) {
            if (pos > 0u) buf[pos++] = ' ';
            pos = append_u64(buf, pos, (uint64_t)(uint32_t)p[i]);
            pos = append_cstr(buf, pos, suf[i]);
        }
    }
    return flick_utf16_from_ascii(buf, pos);
}

static bool u16_eq_ascii(const uint16_t *u, uint32_t len, const char *s) {
    uint32_t i = 0u;
    while (i < len && s[i] != '\0') {
        if (u[i] != (uint16_t)(unsigned char)s[i]) return false;
        ++i;
    }
    return i == len && s[i] == '\0';
}

static flick_bigint_t *parse_nanos_scaled(const flick_utf16_t *num, int64_t scale) {
    uint32_t dot = num->len;
    for (uint32_t i = 0u; i < num->len; ++i) {
        if (num->units[i] == '.') { dot = i; break; }
    }
    if (dot == num->len) {
        flick_bigint_t *w = flick_bigint_parse_utf16(num);
        if (w == NULL) return NULL;
        flick_bigint_t *sc = flick_bigint_from_i64(scale);
        flick_bigint_t *res = flick_bigint_mul(w, sc);
        flick_rc_release(&w->header); flick_rc_release(&sc->header);
        return res;
    }
    bool neg = num->len > 0u && num->units[0] == '-';
    uint32_t w0 = neg ? 1u : 0u, flen = num->len - dot - 1u;
    flick_utf16_t *ws = flick_utf16_slice(num, w0, dot);
    flick_utf16_t *fs = flick_utf16_slice(num, dot + 1u, num->len);
    flick_bigint_t *w = flick_bigint_parse_utf16(ws);
    flick_bigint_t *f = flick_bigint_parse_utf16(fs);
    flick_rc_release(&ws->header); flick_rc_release(&fs->header);
    if (w == NULL || f == NULL) {
        if (w != NULL) flick_rc_release(&w->header);
        if (f != NULL) flick_rc_release(&f->header);
        return NULL;
    }
    flick_bigint_t *ten = flick_bigint_from_i64(10), *den = flick_bigint_from_i64(1);
    for (uint32_t i = 0u; i < flen; ++i) {
        flick_bigint_t *nx = flick_bigint_mul(den, ten);
        flick_rc_release(&den->header); den = nx;
    }
    flick_bigint_t *wd = flick_bigint_mul(w, den), *wf = flick_bigint_add(wd, f);
    flick_bigint_t *sc = flick_bigint_from_i64(scale), *nb = flick_bigint_mul(wf, sc);
    flick_bigint_t *q = flick_bigint_div(nb, den), *r = flick_bigint_rem(nb, den);
    flick_bigint_t *r2 = flick_bigint_add(r, r);
    if (flick_bigint_cmp(r2, den) >= 0) {
        flick_bigint_t *one = flick_bigint_from_i64(1), *q1 = flick_bigint_add(q, one);
        flick_rc_release(&one->header); flick_rc_release(&q->header); q = q1;
    }
    flick_bigint_t *rels[9] = { r2, r, nb, sc, wf, wd, den, ten, w };
    for (int i = 0; i < 9; ++i) flick_rc_release(&rels[i]->header);
    flick_rc_release(&f->header);
    if (neg && q->sign > 0) {
        flick_bigint_t *nq = flick_bigint_neg(q);
        flick_rc_release(&q->header); q = nq;
    }
    return q;
}

typedef struct dur_unit_entry { const char *s1; const char *s2; int64_t ns; double ms; } dur_unit_entry_t;

flick_duration_t *flick_dur_from_input(const flick_utf16_t *text, flick_utf16_t **err_out) {
    if (text == NULL || text->len == 0u) { if (err_out) *err_out = err_cstr("not a duration"); return NULL; }
    if (u16_eq_ascii(text->units, text->len, "Infinity")) return flick_dur_infinity();
    bool has_sp = false;
    for (uint32_t k = 0u; k < text->len; ++k) if (text->units[k] == ' ') { has_sp = true; break; }
    if (!has_sp) { if (err_out) *err_out = err_cstr("not a duration"); return NULL; }
    uint32_t i = (text->units[0] == '-') ? 1u : 0u, d0 = i;
    while (i < text->len && text->units[i] >= '0' && text->units[i] <= '9') i++;
    if (i == d0) { if (err_out) *err_out = err_cstr("not a duration"); return NULL; }
    if (i < text->len && text->units[i] == '.') {
        uint32_t f0 = ++i;
        while (i < text->len && text->units[i] >= '0' && text->units[i] <= '9') i++;
        if (i == f0) { if (err_out) *err_out = err_cstr("not a duration"); return NULL; }
    }
    uint32_t num_end = i, s0 = i;
    while (i < text->len && (text->units[i] == ' ' || (text->units[i] >= '\t' && text->units[i] <= '\r'))) i++;
    if (i == s0) { if (err_out) *err_out = err_cstr("not a duration"); return NULL; }
    static const dur_unit_entry_t units[8] = {
        { "nano", "nanos", 1, 0.0 }, { "micro", "micros", 1000, 0.0 },
        { "milli", "millis", 0, 1.0 }, { "second", "seconds", 0, 1000.0 },
        { "minute", "minutes", 0, 60000.0 }, { "hour", "hours", 0, 3600000.0 },
        { "day", "days", 0, 86400000.0 }, { "week", "weeks", 0, 604800000.0 },
    };
    const uint16_t *u = text->units + i;
    uint32_t ulen = text->len - i;
    int hit = -1;
    for (int k = 0; k < 8; ++k) {
        if (u16_eq_ascii(u, ulen, units[k].s1) || u16_eq_ascii(u, ulen, units[k].s2)) { hit = k; break; }
    }
    if (hit < 0) { if (err_out) *err_out = err_cstr("not a duration"); return NULL; }
    flick_utf16_t *num_s = flick_utf16_slice(text, 0u, num_end);
    if (units[hit].ns != 0) {
        flick_bigint_t *ns = parse_nanos_scaled(num_s, units[hit].ns);
        flick_rc_release(&num_s->header);
        if (ns == NULL) { if (err_out) *err_out = err_cstr("not a duration"); return NULL; }
        if (ns->sign < 0) {
            flick_rc_release(&ns->header);
            if (err_out) *err_out = err_cstr("from_input: the result is negative");
            return NULL;
        }
        return dur_from_nanos_owned(ns);
    }
    double val = 0.0;
    int32_t ok = flick_utf16_to_f64(num_s, &val);
    flick_rc_release(&num_s->header);
    if (!ok || dur_isnan(val)) { if (err_out) *err_out = err_cstr("not a duration"); return NULL; }
    if (val < 0.0) { if (err_out) *err_out = err_cstr("from_input: the result is negative"); return NULL; }
    return flick_dur_from_millis_unchecked(val * units[hit].ms);
}
