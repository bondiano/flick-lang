/*
 * Flat-arena fast parser for canonical/common `.fln` documents.
 * Returns NULL on syntax edge cases (tabs, block comments, triple quotes,
 * suffixes, qualified ctors, errors) so callers fall back to Flick's full parser.
 */
#include "flick_native_json.h"
#include "flick_native_ext.h"

#ifdef __wasm__
static void *fp_alloc(size_t n) { return flick_wasm_calloc(1u, n); }
static void fp_free(void *p) { flick_wasm_free(p); }
static void fp_copy(void *d, const void *s, size_t n) {
    uint8_t *dp = (uint8_t *)d; const uint8_t *sp = (const uint8_t *)s;
    for (size_t i = 0u; i < n; ++i) dp[i] = sp[i];
}
#else
#include <stdlib.h>
#include <string.h>
static void *fp_alloc(size_t n) { return malloc(n); }
static void fp_free(void *p) { free(p); }
static void fp_copy(void *d, const void *s, size_t n) { if (n > 0u) memcpy(d, s, n); }
#endif

typedef struct fln_parser {
    const uint16_t *u;
    uint32_t len, pos, depth;
    flick_fln_doc_t *doc;
} fln_parser_t;

static bool fp_dig(uint16_t c) { return c >= '0' && c <= '9'; }
static bool fp_low(uint16_t c) { return (c >= 'a' && c <= 'z') || c == '_'; }
static bool fp_upp(uint16_t c) { return c >= 'A' && c <= 'Z'; }
static bool fp_id0(uint16_t c) { return fp_low(c) || fp_upp(c); }
static bool fp_id1(uint16_t c) { return fp_id0(c) || fp_dig(c); }

static int32_t fp_add(fln_parser_t *p, flick_fln_node_t nd) {
    flick_fln_doc_t *d = p->doc;
    if (d->node_len >= 100000u) return -1;
    if (d->node_len >= d->node_cap) {
        uint32_t nc = d->node_cap < 32u ? 32u : d->node_cap * 2u;
        flick_fln_node_t *a = (flick_fln_node_t *)fp_alloc((size_t)nc * sizeof(*a));
        if (!a) return -1;
        if (d->node_len) fp_copy(a, d->nodes, (size_t)d->node_len * sizeof(*a));
        if (d->nodes) fp_free(d->nodes);
        d->nodes = a; d->node_cap = nc;
    }
    int32_t idx = (int32_t)d->node_len;
    d->nodes[d->node_len++] = nd;
    return idx;
}

static uint32_t fp_children(fln_parser_t *p, const int32_t *vals, uint32_t n) {
    flick_fln_doc_t *d = p->doc;
    uint32_t start = d->child_len;
    if (!n) return start;
    if (d->child_len + n > d->child_cap) {
        uint32_t nc = d->child_cap < 64u ? 64u : d->child_cap * 2u;
        while (nc < d->child_len + n) nc *= 2u;
        int32_t *a = (int32_t *)fp_alloc((size_t)nc * sizeof(int32_t));
        if (!a) return UINT32_MAX;
        if (d->child_len) fp_copy(a, d->children, (size_t)d->child_len * sizeof(int32_t));
        if (d->children) fp_free(d->children);
        d->children = a; d->child_cap = nc;
    }
    fp_copy(d->children + start, vals, (size_t)n * sizeof(int32_t));
    d->child_len += n;
    return start;
}

static bool fp_grow_i32(int32_t **buf, uint32_t len, uint32_t *cap, int32_t *stk, uint32_t need) {
    if (len + need <= *cap) return true;
    uint32_t nc = *cap * 2u;
    int32_t *nx = (int32_t *)fp_alloc((size_t)nc * sizeof(int32_t));
    if (!nx) return false;
    fp_copy(nx, *buf, (size_t)len * sizeof(int32_t));
    if (*buf != stk) fp_free(*buf);
    *buf = nx; *cap = nc;
    return true;
}

static bool fp_ws(fln_parser_t *p, bool *saw_nl) {
    bool nl = false;
    while (p->pos < p->len) {
        uint16_t c = p->u[p->pos];
        if (c == ' ') p->pos++;
        else if (c == '\n') { p->pos++; nl = true; }
        else if (c == '\r' && p->pos + 1u < p->len && p->u[p->pos + 1u] == '\n') { p->pos += 2u; nl = true; }
        else if (c == '\t') return false;
        else if (c == '/' && p->pos + 1u < p->len && p->u[p->pos + 1u] == '/') {
            p->pos += 2u; while (p->pos < p->len && p->u[p->pos] != '\n') p->pos++;
        } else if (c == '/' && p->pos + 1u < p->len && p->u[p->pos + 1u] == '*') return false;
        else break;
    }
    if (saw_nl) *saw_nl = nl;
    return true;
}

static int32_t fp_str(fln_parser_t *p) {
    if (p->pos + 2u < p->len && p->u[p->pos + 1u] == '"' && p->u[p->pos + 2u] == '"') return -1;
    uint32_t s = ++p->pos;
    while (p->pos < p->len) {
        uint16_t c = p->u[p->pos];
        if (c == '"') {
            flick_fln_node_t nd = { FLICK_FK_STRING, 0u, 0u, s, p->pos - s, 0u, { 0 } };
            p->pos++;
            return fp_add(p, nd);
        }
        if (c == '\\' || c == '\n' || c == '\r') return -1;
        p->pos++;
    }
    return -1;
}

static int32_t fp_num(fln_parser_t *p) {
    uint32_t s = p->pos;
    bool neg = (p->pos < p->len && p->u[p->pos] == '-');
    if (neg) p->pos++;
    if (p->pos >= p->len || !fp_dig(p->u[p->pos])) return -1;
    if (p->u[p->pos] == '0' && p->pos + 1u < p->len) {
        uint16_t nx = p->u[p->pos + 1u];
        if (nx == 'x' || nx == 'X' || nx == 'o' || nx == 'O' || nx == 'b' || nx == 'B') return -1;
    }
    uint64_t acc = 0u; uint32_t digs = 0u;
    while (p->pos < p->len && fp_dig(p->u[p->pos])) {
        if (digs++ >= 18u) return -1;
        acc = acc * 10u + (uint64_t)(p->u[p->pos++] - '0');
    }
    if (p->pos < p->len && p->u[p->pos] == '_') return -1;
    if (p->pos + 1u < p->len && p->u[p->pos] == '.' && fp_dig(p->u[p->pos + 1u])) {
        p->pos++;
        while (p->pos < p->len && fp_dig(p->u[p->pos])) p->pos++;
        if (p->pos < p->len && (p->u[p->pos] == '_' || p->u[p->pos] == 'e'
            || p->u[p->pos] == 'E' || fp_id0(p->u[p->pos]))) return -1;
        uint32_t n = p->pos - s; double dv = 0.0;
#ifdef __wasm__
        flick_utf16_t *sl = flick_utf16_from_units(p->u + s, n);
        bool ok = flick_utf16_to_f64(sl, &dv) != 0;
        if (sl) flick_rc_release(&sl->header);
        if (!ok) return -1;
#else
        char tmp[128]; if (n >= sizeof(tmp)) return -1;
        for (uint32_t i = 0u; i < n; ++i) tmp[i] = (char)(uint8_t)p->u[s + i];
        tmp[n] = '\0'; dv = strtod(tmp, NULL);
#endif
        flick_fln_node_t nd = { FLICK_FK_FLOAT, 0u, 0u, s, n, 0u, { 0 } };
        nd.val.f64 = dv;
        return fp_add(p, nd);
    }
    if (p->pos < p->len && (p->u[p->pos] == 'e' || p->u[p->pos] == 'E' || fp_id0(p->u[p->pos]))) {
        return -1;
    }
    flick_fln_node_t nd = { FLICK_FK_INT, 0u, 0u, s, p->pos - s, 0u, { 0 } };
    nd.val.i64 = neg ? -(int64_t)acc : (int64_t)acc;
    return fp_add(p, nd);
}

static bool fp_word(const fln_parser_t *p, uint32_t s, uint32_t e, const char *w) {
    uint32_t n = e - s;
    for (uint32_t i = 0u; i < n; ++i) {
        if (!w[i] || p->u[s + i] != (uint16_t)(uint8_t)w[i]) return false;
    }
    return w[n] == '\0';
}

static bool fp_is_assign(const fln_parser_t *p, uint32_t q) {
    if (q >= p->len || !fp_id0(p->u[q])) return false;
    while (q < p->len && fp_id1(p->u[q])) q++;
    while (q < p->len && (p->u[q] == ' ' || p->u[q] == '\n')) q++;
    return q < p->len && p->u[q] == '=' && (q + 1u >= p->len || p->u[q + 1u] != '=');
}

static bool fp_arg_start(const fln_parser_t *p, uint32_t q) {
    if (q >= p->len) return false;
    uint16_t c = p->u[q];
    if (c == '(' || c == '[' || c == '{' || c == '"' || fp_dig(c)) return true;
    if (fp_upp(c)) return !fp_is_assign(p, q);
    if (fp_low(c)) {
        uint32_t e = q; while (e < p->len && fp_id1(p->u[e])) e++;
        return (fp_word(p, q, e, "true") || fp_word(p, q, e, "false")) && !fp_is_assign(p, q);
    }
    return false;
}

static int32_t fp_val(fln_parser_t *p);
static int32_t fp_atom(fln_parser_t *p);

static int32_t fp_list(fln_parser_t *p) {
    p->pos++;
    if (!fp_ws(p, NULL)) return -1;
    if (p->pos < p->len && p->u[p->pos] == ']') {
        p->pos++; flick_fln_node_t nd = { FLICK_FK_LIST, 0u, 0u, 0u, 0u, 0u, { 0 } };
        return fp_add(p, nd);
    }
    int32_t stk[32], *buf = stk; uint32_t len = 0u, cap = 32u;
    for (;;) {
        int32_t e = fp_val(p);
        if (e < 0 || !fp_grow_i32(&buf, len, &cap, stk, 1u)) goto fail;
        buf[len++] = e;
        if (!fp_ws(p, NULL)) goto fail;
        if (p->pos < p->len && p->u[p->pos] == ',') {
            p->pos++;
            if (!fp_ws(p, NULL)) goto fail;
            if (p->pos < p->len && p->u[p->pos] == ']') { p->pos++; break; }
            continue;
        }
        if (p->pos < p->len && p->u[p->pos] == ']') { p->pos++; break; }
        goto fail;
    }
    uint32_t st = fp_children(p, buf, len);
    if (buf != stk) fp_free(buf);
    if (st == UINT32_MAX) return -1;
    flick_fln_node_t nd = { FLICK_FK_LIST, 0u, 0u, st, len, 0u, { 0 } };
    return fp_add(p, nd);
fail:
    if (buf != stk) fp_free(buf);
    return -1;
}

static int32_t fp_rec(fln_parser_t *p) {
    p->pos++;
    if (!fp_ws(p, NULL)) return -1;
    if (p->pos < p->len && p->u[p->pos] == '}') {
        p->pos++; flick_fln_node_t nd = { FLICK_FK_RECORD, 0u, 0u, 0u, 0u, 0u, { 0 } };
        return fp_add(p, nd);
    }
    int32_t stk[32], *buf = stk; uint32_t len = 0u, cap = 32u;
    for (;;) {
        if (p->pos >= p->len || !fp_id0(p->u[p->pos])) goto fail;
        uint32_t ks = p->pos;
        while (p->pos < p->len && fp_id1(p->u[p->pos])) p->pos++;
        uint32_t kl = p->pos - ks;
        flick_fln_node_t knd = { FLICK_FK_STRING, 0u, 0u, ks, kl, 0u, { 0 } };
        int32_t ki = fp_add(p, knd);
        if (ki < 0) goto fail;
        for (uint32_t i = 0u; i < len; i += 2u) {
            const flick_fln_node_t *pr = &p->doc->nodes[buf[i]];
            if (pr->len == kl) {
                bool eq = true;
                for (uint32_t j = 0u; j < kl; ++j) if (p->u[pr->start + j] != p->u[ks + j]) { eq = false; break; }
                if (eq) goto fail;
            }
        }
        if (!fp_ws(p, NULL) || p->pos >= p->len || p->u[p->pos] != '=') goto fail;
        p->pos++;
        if (!fp_ws(p, NULL)) goto fail;
        int32_t vi = fp_val(p);
        if (vi < 0 || !fp_grow_i32(&buf, len, &cap, stk, 2u)) goto fail;
        buf[len++] = ki; buf[len++] = vi;
        bool nl = false;
        if (!fp_ws(p, &nl)) goto fail;
        if (p->pos < p->len && (p->u[p->pos] == ';' || p->u[p->pos] == ',')) {
            p->pos++;
            if (!fp_ws(p, NULL)) goto fail;
            if (p->pos < p->len && p->u[p->pos] == '}') { p->pos++; break; }
            continue;
        }
        if (p->pos < p->len && p->u[p->pos] == '}') { p->pos++; break; }
        if (nl) continue;
        goto fail;
    }
    uint32_t st = fp_children(p, buf, len);
    if (buf != stk) fp_free(buf);
    if (st == UINT32_MAX) return -1;
    flick_fln_node_t nd = { FLICK_FK_RECORD, 0u, 0u, st, len / 2u, 0u, { 0 } };
    return fp_add(p, nd);
fail:
    if (buf != stk) fp_free(buf);
    return -1;
}

static int32_t fp_paren(fln_parser_t *p) {
    p->pos++;
    if (!fp_ws(p, NULL)) return -1;
    if (p->pos < p->len && p->u[p->pos] == ')') {
        p->pos++; flick_fln_node_t nd = { FLICK_FK_UNIT, 0u, 0u, 0u, 0u, 0u, { 0 } };
        return fp_add(p, nd);
    }
    int32_t first = fp_val(p);
    if (first < 0 || !fp_ws(p, NULL)) return -1;
    if (p->pos < p->len && p->u[p->pos] == ')') { p->pos++; return first; }
    if (p->pos >= p->len || p->u[p->pos] != ',') return -1;
    int32_t items[32]; uint32_t len = 0u; items[len++] = first;
    while (p->pos < p->len && p->u[p->pos] == ',') {
        p->pos++;
        if (!fp_ws(p, NULL)) return -1;
        if (p->pos < p->len && p->u[p->pos] == ')') { p->pos++; goto done; }
        if (len >= 32u) return -1;
        int32_t nx = fp_val(p);
        if (nx < 0 || !fp_ws(p, NULL)) return -1;
        items[len++] = nx;
    }
    if (p->pos >= p->len || p->u[p->pos] != ')') return -1;
    p->pos++;
done: {
    uint32_t st = fp_children(p, items, len);
    if (st == UINT32_MAX) return -1;
    flick_fln_node_t nd = { FLICK_FK_TUPLE, 0u, 0u, st, len, 0u, { 0 } };
    return fp_add(p, nd);
}
}

static int32_t fp_atom(fln_parser_t *p) {
    if (p->depth >= 64u || p->pos >= p->len) return -1;
    uint16_t c = p->u[p->pos];
    if (c == '{') { p->depth++; int32_t r = fp_rec(p); p->depth--; return r; }
    if (c == '[') { p->depth++; int32_t r = fp_list(p); p->depth--; return r; }
    if (c == '(') { p->depth++; int32_t r = fp_paren(p); p->depth--; return r; }
    if (c == '"') return fp_str(p);
    if (fp_dig(c)) return fp_num(p);
    if (fp_low(c)) {
        uint32_t s = p->pos; while (p->pos < p->len && fp_id1(p->u[p->pos])) p->pos++;
        if (fp_word(p, s, p->pos, "true")) {
            flick_fln_node_t nd = { FLICK_FK_BOOL, 1u, 0u, 0u, 0u, 0u, { 0 } }; return fp_add(p, nd);
        }
        if (fp_word(p, s, p->pos, "false")) {
            flick_fln_node_t nd = { FLICK_FK_BOOL, 0u, 0u, 0u, 0u, 0u, { 0 } }; return fp_add(p, nd);
        }
        return -1;
    }
    if (fp_upp(c)) {
        uint32_t s = p->pos; while (p->pos < p->len && fp_id1(p->u[p->pos])) p->pos++;
        if (p->pos < p->len && p->u[p->pos] == '.') return -1;
        uint32_t nl = p->pos - s; if (nl > 65535u) return -1;
        flick_fln_node_t nd = { FLICK_FK_CON, 0u, (uint16_t)nl, 0u, 0u, s, { 0 } };
        return fp_add(p, nd);
    }
    return -1;
}

static int32_t fp_val(fln_parser_t *p) {
    if (p->depth >= 64u || !fp_ws(p, NULL) || p->pos >= p->len) return -1;
    uint16_t c = p->u[p->pos];
    if (c == '-') return fp_num(p);
    if (fp_upp(c)) {
        uint32_t s = p->pos; while (p->pos < p->len && fp_id1(p->u[p->pos])) p->pos++;
        if (p->pos < p->len && p->u[p->pos] == '.') return -1;
        uint32_t nl = p->pos - s; if (nl > 65535u) return -1;
        int32_t args[16]; uint32_t alen = 0u;
        for (;;) {
            uint32_t saved = p->pos; bool nl_seen = false;
            if (!fp_ws(p, &nl_seen)) return -1;
            if (nl_seen || !fp_arg_start(p, p->pos)) { p->pos = saved; break; }
            if (alen >= 16u) return -1;
            p->depth++; int32_t a = fp_atom(p); p->depth--;
            if (a < 0) return -1;
            args[alen++] = a;
        }
        uint32_t st = fp_children(p, args, alen);
        if (st == UINT32_MAX) return -1;
        flick_fln_node_t nd = { FLICK_FK_CON, 0u, (uint16_t)nl, st, alen, s, { 0 } };
        return fp_add(p, nd);
    }
    return fp_atom(p);
}

void flick_fln_doc_drop(flick_header_t *hdr) {
    flick_fln_doc_t *d = (flick_fln_doc_t *)hdr;
    if (d->src) { flick_rc_release(&d->src->header); d->src = NULL; }
    if (d->nodes) { fp_free(d->nodes); d->nodes = NULL; }
    if (d->children) { fp_free(d->children); d->children = NULL; }
}

flick_fln_doc_t *flick_fln_parse(const flick_utf16_t *text) {
    if (!text) return NULL;
    flick_fln_doc_t *d = (flick_fln_doc_t *)flick_rc_alloc((uint32_t)sizeof(*d), FLICK_TAG_FLN, flick_fln_doc_drop);
    if (!d) return NULL;
    d->src = (flick_utf16_t *)flick_rc_retain(&((flick_utf16_t *)text)->header);
    uint32_t est = text->len / 12u + 16u;
    d->nodes = (flick_fln_node_t *)fp_alloc((size_t)est * sizeof(flick_fln_node_t));
    d->node_cap = d->nodes ? est : 0u; d->node_len = 0u;
    d->children = (int32_t *)fp_alloc((size_t)(est * 2u) * sizeof(int32_t));
    d->child_cap = d->children ? est * 2u : 0u; d->child_len = 0u;
    d->root = -1;
    fln_parser_t p = { text->units, text->len, 0u, 0u, d };
    int32_t r = fp_val(&p);
    if (r < 0 || !fp_ws(&p, NULL) || p.pos != p.len) { flick_rc_release(&d->header); return NULL; }
    d->root = r;
    return d;
}

int32_t flick_fln_root(const flick_fln_doc_t *d) { return d ? d->root : -1; }
int32_t flick_fln_node_kind(const flick_fln_doc_t *d, int32_t n) { return (d && n >= 0 && (uint32_t)n < d->node_len) ? (int32_t)d->nodes[n].kind : -1; }
bool flick_fln_node_bool(const flick_fln_doc_t *d, int32_t n) { return (d && n >= 0 && (uint32_t)n < d->node_len) && d->nodes[n].flags != 0u; }
int64_t flick_fln_node_i64(const flick_fln_doc_t *d, int32_t n) { return (d && n >= 0 && (uint32_t)n < d->node_len) ? d->nodes[n].val.i64 : 0; }
double flick_fln_node_f64(const flick_fln_doc_t *d, int32_t n) { return (d && n >= 0 && (uint32_t)n < d->node_len) ? d->nodes[n].val.f64 : 0.0; }
flick_utf16_t *flick_fln_node_utf16(const flick_fln_doc_t *d, int32_t n) {
    if (!d || !d->src || n < 0 || (uint32_t)n >= d->node_len) return flick_utf16_from_units(NULL, 0u);
    return flick_utf16_from_units(d->src->units + d->nodes[n].start, d->nodes[n].len);
}
int32_t flick_fln_node_len(const flick_fln_doc_t *d, int32_t n) { return (d && n >= 0 && (uint32_t)n < d->node_len) ? (int32_t)d->nodes[n].len : 0; }
int32_t flick_fln_child(const flick_fln_doc_t *d, int32_t n, int32_t i) {
    return (d && n >= 0 && (uint32_t)n < d->node_len && i >= 0 && (uint32_t)i < d->nodes[n].len)
        ? d->children[d->nodes[n].start + (uint32_t)i] : -1;
}
int32_t flick_fln_rec_key(const flick_fln_doc_t *d, int32_t n, int32_t i) {
    return (d && n >= 0 && (uint32_t)n < d->node_len && i >= 0 && (uint32_t)i < d->nodes[n].len)
        ? d->children[d->nodes[n].start + (uint32_t)i * 2u] : -1;
}
int32_t flick_fln_rec_val(const flick_fln_doc_t *d, int32_t n, int32_t i) {
    return (d && n >= 0 && (uint32_t)n < d->node_len && i >= 0 && (uint32_t)i < d->nodes[n].len)
        ? d->children[d->nodes[n].start + (uint32_t)i * 2u + 1u] : -1;
}
bool flick_fln_key_eq_ascii(const flick_fln_doc_t *d, int32_t k, const char *s, uint32_t len) {
    if (!d || !d->src || k < 0 || (uint32_t)k >= d->node_len || d->nodes[k].len != len) return false;
    const uint16_t *u = d->src->units + d->nodes[k].start;
    for (uint32_t i = 0u; i < len; ++i) if (u[i] != (uint16_t)(uint8_t)s[i]) return false;
    return true;
}
bool flick_fln_con_eq_ascii(const flick_fln_doc_t *d, int32_t c, const char *s, uint32_t len) {
    if (!d || !d->src || c < 0 || (uint32_t)c >= d->node_len) return false;
    const flick_fln_node_t *nd = &d->nodes[c];
    if (nd->kind != FLICK_FK_CON || (uint32_t)nd->name_len != len) return false;
    const uint16_t *u = d->src->units + nd->name_start;
    for (uint32_t i = 0u; i < len; ++i) if (u[i] != (uint16_t)(uint8_t)s[i]) return false;
    return true;
}
