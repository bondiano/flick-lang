/*
 * Flat-arena RFC 8259 JSON parser and zero-copy node accessors for `flick/native`.
 * Freestanding-safe on both native x86_64 and wasm32.
 */
#include "flick_native_json.h"
#include "flick_native_ext.h"

#ifdef __wasm__
static void *jp_alloc(size_t n) { return flick_wasm_calloc(1u, n); }
static void jp_free(void *p) { flick_wasm_free(p); }
static void jp_copy_bytes(void *d, const void *s, size_t n) {
    uint8_t *dp = (uint8_t *)d;
    const uint8_t *sp = (const uint8_t *)s;
    for (size_t i = 0u; i < n; ++i) dp[i] = sp[i];
}
#else
#include <stdlib.h>
#include <string.h>
static void *jp_alloc(size_t n) { return malloc(n); }
static void jp_free(void *p) { free(p); }
static void jp_copy_bytes(void *d, const void *s, size_t n) {
    if (n > 0u) memcpy(d, s, n);
}
#endif

typedef struct json_parser {
    const uint16_t *u;
    uint32_t len;
    uint32_t pos;
    flick_json_doc_t *doc;
    const char *err;
    uint32_t depth;
} json_parser_t;

static int32_t jp_add_node(json_parser_t *p, flick_json_node_t nd) {
    flick_json_doc_t *d = p->doc;
    if (d->node_len >= d->node_cap) {
        uint32_t nc = d->node_cap < 32u ? 32u : d->node_cap * 2u;
        flick_json_node_t *arr = (flick_json_node_t *)jp_alloc(
            (size_t)nc * sizeof(flick_json_node_t)
        );
        if (arr == NULL) { p->err = "out of memory"; return -1; }
        if (d->node_len > 0u) {
            jp_copy_bytes(arr, d->nodes, (size_t)d->node_len * sizeof(flick_json_node_t));
        }
        if (d->nodes != NULL && d->nodes != d->inline_nodes) jp_free(d->nodes);
        d->nodes = arr;
        d->node_cap = nc;
    }
    int32_t idx = (int32_t)d->node_len;
    d->nodes[d->node_len++] = nd;
    return idx;
}

static uint32_t jp_reserve_children(json_parser_t *p, const int32_t *vals, uint32_t count) {
    flick_json_doc_t *d = p->doc;
    uint32_t start = d->child_len;
    if (count == 0u) return start;
    if (d->child_len + count > d->child_cap) {
        uint32_t nc = d->child_cap < 64u ? 64u : d->child_cap * 2u;
        while (nc < d->child_len + count) nc *= 2u;
        int32_t *arr = (int32_t *)jp_alloc((size_t)nc * sizeof(int32_t));
        if (arr == NULL) { p->err = "out of memory"; return 0u; }
        if (d->child_len > 0u) {
            jp_copy_bytes(arr, d->children, (size_t)d->child_len * sizeof(int32_t));
        }
        if (d->children != NULL && d->children != d->inline_children) jp_free(d->children);
        d->children = arr;
        d->child_cap = nc;
    }
    jp_copy_bytes(d->children + start, vals, (size_t)count * sizeof(int32_t));
    d->child_len += count;
    return start;
}

static void jp_skip_ws(json_parser_t *p) {
    while (p->pos < p->len) {
        uint16_t c = p->u[p->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') p->pos += 1u;
        else break;
    }
}

static bool jp_is_hex(uint16_t c) {
    return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
}

static int32_t jp_parse_string(json_parser_t *p) {
    if (p->pos >= p->len || p->u[p->pos] != '"') {
        p->err = "expected string";
        return -1;
    }
    p->pos += 1u;
    uint32_t start = p->pos;
    uint8_t escaped = 0u;
    while (p->pos < p->len) {
        uint16_t c = p->u[p->pos];
        if (c == '"') {
            uint32_t slen = p->pos - start;
            p->pos += 1u;
            flick_json_node_t nd = { FLICK_JK_STRING, escaped, 0u, start, slen, 0.0 };
            return jp_add_node(p, nd);
        }
        if (c < 0x20u) { p->err = "unescaped control character in string"; return -1; }
        if (c == '\\') {
            escaped = 1u;
            p->pos += 1u;
            if (p->pos >= p->len) { p->err = "unterminated escape"; return -1; }
            uint16_t e = p->u[p->pos];
            if (e == '"' || e == '\\' || e == '/' || e == 'b' || e == 'f'
                || e == 'n' || e == 'r' || e == 't') {
                p->pos += 1u;
            } else if (e == 'u') {
                if (p->pos + 4u >= p->len
                    || !jp_is_hex(p->u[p->pos + 1u]) || !jp_is_hex(p->u[p->pos + 2u])
                    || !jp_is_hex(p->u[p->pos + 3u]) || !jp_is_hex(p->u[p->pos + 4u])) {
                    p->err = "invalid unicode escape";
                    return -1;
                }
                p->pos += 5u;
            } else {
                p->err = "invalid escape sequence";
                return -1;
            }
        } else {
            p->pos += 1u;
        }
    }
    p->err = "unterminated string";
    return -1;
}

static int32_t jp_parse_number(json_parser_t *p) {
    uint32_t start = p->pos;
    bool neg = false;
    if (p->pos < p->len && p->u[p->pos] == '-') { neg = true; p->pos += 1u; }
    if (p->pos >= p->len) { p->err = "unexpected end in number"; return -1; }
    uint64_t fast_int = 0u;
    bool fast_ok = true;
    uint32_t digits = 0u;
    if (p->u[p->pos] == '0') {
        p->pos += 1u;
        digits = 1u;
    } else if (p->u[p->pos] >= '1' && p->u[p->pos] <= '9') {
        while (p->pos < p->len && p->u[p->pos] >= '0' && p->u[p->pos] <= '9') {
            if (digits < 15u) fast_int = fast_int * 10u + (uint64_t)(p->u[p->pos] - '0');
            else fast_ok = false;
            digits += 1u;
            p->pos += 1u;
        }
    } else {
        p->err = "invalid number";
        return -1;
    }
    bool is_float = false;
    if (p->pos < p->len && p->u[p->pos] == '.') {
        is_float = true;
        p->pos += 1u;
        uint32_t fdigits = 0u;
        while (p->pos < p->len && p->u[p->pos] >= '0' && p->u[p->pos] <= '9') {
            fdigits += 1u;
            p->pos += 1u;
        }
        if (fdigits == 0u) { p->err = "expected fractional digits"; return -1; }
    }
    if (p->pos < p->len && (p->u[p->pos] == 'e' || p->u[p->pos] == 'E')) {
        is_float = true;
        p->pos += 1u;
        if (p->pos < p->len && (p->u[p->pos] == '+' || p->u[p->pos] == '-')) p->pos += 1u;
        uint32_t edigits = 0u;
        while (p->pos < p->len && p->u[p->pos] >= '0' && p->u[p->pos] <= '9') {
            edigits += 1u;
            p->pos += 1u;
        }
        if (edigits == 0u) { p->err = "expected exponent digits"; return -1; }
    }
    double val = 0.0;
    if (!is_float && fast_ok) {
        val = neg ? -(double)fast_int : (double)fast_int;
    } else {
        uint32_t n = p->pos - start;
#ifdef __wasm__
        flick_utf16_t *slice = flick_utf16_from_units(p->u + start, n);
        (void)flick_utf16_to_f64(slice, &val);
        if (slice != NULL) flick_rc_release(&slice->header);
#else
        char tmp[128];
        char *buf = tmp;
        if (n >= sizeof(tmp)) buf = (char *)jp_alloc((size_t)n + 1u);
        for (uint32_t i = 0u; i < n; ++i) buf[i] = (char)(uint8_t)p->u[start + i];
        buf[n] = '\0';
        val = strtod(buf, NULL);
        if (buf != tmp) jp_free(buf);
#endif
    }
    flick_json_node_t nd = { FLICK_JK_NUMBER, 0u, 0u, start, p->pos - start, val };
    return jp_add_node(p, nd);
}

static int32_t jp_parse_value(json_parser_t *p);

static int32_t jp_parse_array(json_parser_t *p) {
    p->pos += 1u;
    jp_skip_ws(p);
    if (p->pos < p->len && p->u[p->pos] == ']') {
        p->pos += 1u;
        flick_json_node_t nd = { FLICK_JK_ARRAY, 0u, 0u, 0u, 0u, 0.0 };
        return jp_add_node(p, nd);
    }
    int32_t stack_buf[32];
    int32_t *elems = stack_buf;
    uint32_t len = 0u;
    uint32_t cap = 32u;
    for (;;) {
        int32_t elem = jp_parse_value(p);
        if (elem < 0) { if (elems != stack_buf) jp_free(elems); return -1; }
        if (len >= cap) {
            uint32_t nc = cap * 2u;
            int32_t *next = (int32_t *)jp_alloc((size_t)nc * sizeof(int32_t));
            if (next == NULL) {
                if (elems != stack_buf) jp_free(elems);
                p->err = "out of memory";
                return -1;
            }
            jp_copy_bytes(next, elems, (size_t)len * sizeof(int32_t));
            if (elems != stack_buf) jp_free(elems);
            elems = next;
            cap = nc;
        }
        elems[len++] = elem;
        jp_skip_ws(p);
        if (p->pos < p->len && p->u[p->pos] == ',') { p->pos += 1u; jp_skip_ws(p); continue; }
        if (p->pos < p->len && p->u[p->pos] == ']') { p->pos += 1u; break; }
        if (elems != stack_buf) jp_free(elems);
        p->err = "expected ',' or ']'";
        return -1;
    }
    uint32_t start = jp_reserve_children(p, elems, len);
    if (elems != stack_buf) jp_free(elems);
    if (p->err != NULL) return -1;
    flick_json_node_t nd = { FLICK_JK_ARRAY, 0u, 0u, start, len, 0.0 };
    return jp_add_node(p, nd);
}

static int32_t jp_parse_object(json_parser_t *p) {
    p->pos += 1u;
    jp_skip_ws(p);
    if (p->pos < p->len && p->u[p->pos] == '}') {
        p->pos += 1u;
        flick_json_node_t nd = { FLICK_JK_OBJECT, 0u, 0u, 0u, 0u, 0.0 };
        return jp_add_node(p, nd);
    }
    int32_t stack_buf[32];
    int32_t *pairs = stack_buf;
    uint32_t len = 0u;
    uint32_t cap = 32u;
    for (;;) {
        int32_t k = jp_parse_string(p);
        if (k < 0) { if (pairs != stack_buf) jp_free(pairs); return -1; }
        jp_skip_ws(p);
        if (p->pos >= p->len || p->u[p->pos] != ':') {
            if (pairs != stack_buf) jp_free(pairs);
            p->err = "expected ':'";
            return -1;
        }
        p->pos += 1u;
        jp_skip_ws(p);
        int32_t v = jp_parse_value(p);
        if (v < 0) { if (pairs != stack_buf) jp_free(pairs); return -1; }
        if (len + 2u > cap) {
            uint32_t nc = cap * 2u;
            int32_t *next = (int32_t *)jp_alloc((size_t)nc * sizeof(int32_t));
            if (next == NULL) {
                if (pairs != stack_buf) jp_free(pairs);
                p->err = "out of memory";
                return -1;
            }
            jp_copy_bytes(next, pairs, (size_t)len * sizeof(int32_t));
            if (pairs != stack_buf) jp_free(pairs);
            pairs = next;
            cap = nc;
        }
        pairs[len++] = k;
        pairs[len++] = v;
        jp_skip_ws(p);
        if (p->pos < p->len && p->u[p->pos] == ',') { p->pos += 1u; jp_skip_ws(p); continue; }
        if (p->pos < p->len && p->u[p->pos] == '}') { p->pos += 1u; break; }
        if (pairs != stack_buf) jp_free(pairs);
        p->err = "expected ',' or '}'";
        return -1;
    }
    uint32_t start = jp_reserve_children(p, pairs, len);
    if (pairs != stack_buf) jp_free(pairs);
    if (p->err != NULL) return -1;
    flick_json_node_t nd = { FLICK_JK_OBJECT, 0u, 0u, start, len / 2u, 0.0 };
    return jp_add_node(p, nd);
}

static bool jp_match_lit(json_parser_t *p, const char *lit, uint32_t n) {
    if (p->pos + n > p->len) return false;
    for (uint32_t i = 0u; i < n; ++i) {
        if (p->u[p->pos + i] != (uint16_t)(uint8_t)lit[i]) return false;
    }
    p->pos += n;
    return true;
}

static int32_t jp_parse_value(json_parser_t *p) {
    if (p->depth >= 512u) { p->err = "JSON nesting too deep"; return -1; }
    jp_skip_ws(p);
    if (p->pos >= p->len) { p->err = "unexpected end of JSON input"; return -1; }
    uint16_t c = p->u[p->pos];
    if (c == '"') return jp_parse_string(p);
    if (c == '{') { p->depth += 1u; int32_t r = jp_parse_object(p); p->depth -= 1u; return r; }
    if (c == '[') { p->depth += 1u; int32_t r = jp_parse_array(p); p->depth -= 1u; return r; }
    if (c == 't' && jp_match_lit(p, "true", 4u)) {
        flick_json_node_t nd = { FLICK_JK_BOOL, 1u, 0u, 0u, 0u, 0.0 };
        return jp_add_node(p, nd);
    }
    if (c == 'f' && jp_match_lit(p, "false", 5u)) {
        flick_json_node_t nd = { FLICK_JK_BOOL, 0u, 0u, 0u, 0u, 0.0 };
        return jp_add_node(p, nd);
    }
    if (c == 'n' && jp_match_lit(p, "null", 4u)) {
        flick_json_node_t nd = { FLICK_JK_NULL, 0u, 0u, 0u, 0u, 0.0 };
        return jp_add_node(p, nd);
    }
    if (c == '-' || (c >= '0' && c <= '9')) return jp_parse_number(p);
    p->err = "unexpected token in JSON";
    return -1;
}

static bool jp_parse_into(flick_json_doc_t *doc, const flick_utf16_t *text, const char **err_out) {
    json_parser_t p;
    p.u = text != NULL ? text->units : NULL;
    p.len = text != NULL ? text->len : 0u;
    p.pos = 0u;
    p.doc = doc;
    p.err = NULL;
    p.depth = 0u;
    uint32_t est = p.len / 10u + 16u;
    if (est <= FLICK_JSON_INLINE_NODES) {
        doc->nodes = doc->inline_nodes; doc->node_cap = FLICK_JSON_INLINE_NODES;
    } else {
        doc->nodes = (flick_json_node_t *)jp_alloc((size_t)est * sizeof(flick_json_node_t));
        doc->node_cap = doc->nodes != NULL ? est : 0u;
    }
    doc->node_len = 0u;
    if (est * 2u <= FLICK_JSON_INLINE_CHILDREN) {
        doc->children = doc->inline_children; doc->child_cap = FLICK_JSON_INLINE_CHILDREN;
    } else {
        doc->children = (int32_t *)jp_alloc((size_t)(est * 2u) * sizeof(int32_t));
        doc->child_cap = doc->children != NULL ? est * 2u : 0u;
    }
    doc->child_len = 0u;
    int32_t root = jp_parse_value(&p);
    if (root >= 0) {
        jp_skip_ws(&p);
        if (p.pos != p.len) { p.err = "unexpected trailing characters in JSON"; root = -1; }
    }
    if (root < 0) {
        if (err_out != NULL) *err_out = p.err != NULL ? p.err : "invalid JSON";
        return false;
    }
    doc->root = root;
    return true;
}

flick_json_doc_t *flick_json_parse(const flick_utf16_t *text, flick_utf16_t **err_out) {
    flick_json_doc_t *doc = (flick_json_doc_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_json_doc_t), FLICK_TAG_JSON, flick_json_doc_drop
    );
    if (doc == NULL) return NULL;
    doc->raw = NULL;
    doc->src = text != NULL
        ? (flick_utf16_t *)flick_rc_retain(&((flick_utf16_t *)text)->header) : NULL;
    doc->nodes = NULL; doc->node_len = 0u; doc->node_cap = 0u;
    doc->children = NULL; doc->child_len = 0u; doc->child_cap = 0u;
    doc->root = -1;
    const char *err = NULL;
    if (!jp_parse_into(doc, text, &err)) {
        if (err_out != NULL) {
            uint32_t elen = 0u;
            while (err[elen] != '\0') ++elen;
            *err_out = flick_utf16_from_ascii(err, elen);
        }
        flick_rc_release(&doc->header);
        return NULL;
    }
    return doc;
}

int32_t flick_json_root(flick_json_doc_t *doc) {
    if (doc == NULL) return -1;
    if (doc->root < 0 && doc->raw != NULL) {
        doc->src = (flick_utf16_t *)flick_rc_retain(&doc->raw->header);
        (void)jp_parse_into(doc, doc->raw, NULL);
    }
    return doc->root;
}

int32_t flick_json_node_kind(const flick_json_doc_t *doc, int32_t node) {
    if (doc == NULL || node < 0 || (uint32_t)node >= doc->node_len) return -1;
    return (int32_t)doc->nodes[node].kind;
}

bool flick_json_node_bool(const flick_json_doc_t *doc, int32_t node) {
    if (doc == NULL || node < 0 || (uint32_t)node >= doc->node_len) return false;
    return doc->nodes[node].flags != 0u;
}

double flick_json_node_f64(const flick_json_doc_t *doc, int32_t node) {
    if (doc == NULL || node < 0 || (uint32_t)node >= doc->node_len) return 0.0;
    return doc->nodes[node].num;
}

bool flick_json_node_i32(const flick_json_doc_t *doc, int32_t node, int32_t *out) {
    if (doc == NULL || node < 0 || (uint32_t)node >= doc->node_len) return false;
    const flick_json_node_t *nd = &doc->nodes[node];
    if (nd->kind != FLICK_JK_NUMBER) return false;
    double v = nd->num;
    if (v < -2147483648.0 || v > 2147483647.0) return false;
    int32_t iv = (int32_t)v;
    if ((double)iv != v) return false;
    if (out != NULL) *out = iv;
    return true;
}

bool flick_json_node_i64(const flick_json_doc_t *doc, int32_t node, int64_t *out) {
    if (doc == NULL || node < 0 || (uint32_t)node >= doc->node_len) return false;
    const flick_json_node_t *nd = &doc->nodes[node];
    if (nd->kind != FLICK_JK_NUMBER) return false;
    double v = nd->num;
    if (v < -9007199254740991.0 || v > 9007199254740991.0) return false;
    int64_t iv = (int64_t)v;
    if ((double)iv != v) return false;
    if (out != NULL) *out = iv;
    return true;
}

static uint16_t hex_digit(uint16_t c) {
    if (c >= '0' && c <= '9') return (uint16_t)(c - '0');
    if (c >= 'a' && c <= 'f') return (uint16_t)(10u + (c - 'a'));
    return (uint16_t)(10u + (c - 'A'));
}

flick_utf16_t *flick_json_node_utf16(const flick_json_doc_t *doc, int32_t node) {
    if (doc == NULL || doc->src == NULL || node < 0 || (uint32_t)node >= doc->node_len) {
        return flick_utf16_from_units(NULL, 0u);
    }
    const flick_json_node_t *nd = &doc->nodes[node];
    const uint16_t *u = doc->src->units + nd->start;
    if (nd->flags == 0u) return flick_utf16_from_units(u, nd->len);
    flick_utf16_t *out = flick_utf16_from_units(NULL, nd->len);
    if (out == NULL) return NULL;
    uint32_t pos = 0u;
    for (uint32_t i = 0u; i < nd->len; ++i) {
        if (u[i] == '\\' && i + 1u < nd->len) {
            uint16_t e = u[++i];
            if (e == '"' || e == '\\' || e == '/') out->units[pos++] = e;
            else if (e == 'b') out->units[pos++] = '\b';
            else if (e == 'f') out->units[pos++] = '\f';
            else if (e == 'n') out->units[pos++] = '\n';
            else if (e == 'r') out->units[pos++] = '\r';
            else if (e == 't') out->units[pos++] = '\t';
            else if (e == 'u' && i + 4u < nd->len) {
                uint16_t cp = (uint16_t)(
                    (hex_digit(u[i + 1u]) << 12u) | (hex_digit(u[i + 2u]) << 8u)
                    | (hex_digit(u[i + 3u]) << 4u) | hex_digit(u[i + 4u])
                );
                out->units[pos++] = cp;
                i += 4u;
            }
        } else {
            out->units[pos++] = u[i];
        }
    }
    out->len = pos;
    out->units[pos] = 0u;
    return out;
}

int32_t flick_json_node_len(const flick_json_doc_t *doc, int32_t node) {
    if (doc == NULL || node < 0 || (uint32_t)node >= doc->node_len) return 0;
    return (int32_t)doc->nodes[node].len;
}

int32_t flick_json_array_elem(const flick_json_doc_t *doc, int32_t node, int32_t idx) {
    if (doc == NULL || node < 0 || (uint32_t)node >= doc->node_len) return -1;
    const flick_json_node_t *nd = &doc->nodes[node];
    if (idx < 0 || (uint32_t)idx >= nd->len) return -1;
    return doc->children[nd->start + (uint32_t)idx];
}

int32_t flick_json_obj_key(const flick_json_doc_t *doc, int32_t node, int32_t pair_idx) {
    if (doc == NULL || node < 0 || (uint32_t)node >= doc->node_len) return -1;
    const flick_json_node_t *nd = &doc->nodes[node];
    if (pair_idx < 0 || (uint32_t)pair_idx >= nd->len) return -1;
    return doc->children[nd->start + (uint32_t)pair_idx * 2u];
}

int32_t flick_json_obj_val(const flick_json_doc_t *doc, int32_t node, int32_t pair_idx) {
    if (doc == NULL || node < 0 || (uint32_t)node >= doc->node_len) return -1;
    const flick_json_node_t *nd = &doc->nodes[node];
    if (pair_idx < 0 || (uint32_t)pair_idx >= nd->len) return -1;
    return doc->children[nd->start + (uint32_t)pair_idx * 2u + 1u];
}

bool flick_json_key_eq_ascii(
    const flick_json_doc_t *doc, int32_t key_node, const char *ascii, uint32_t len
) {
    if (doc == NULL || doc->src == NULL || key_node < 0 || (uint32_t)key_node >= doc->node_len) {
        return false;
    }
    const flick_json_node_t *nd = &doc->nodes[key_node];
    if (nd->kind != FLICK_JK_STRING) return false;
    if (nd->flags == 0u) {
        if (nd->len != len) return false;
        const uint16_t *u = doc->src->units + nd->start;
        for (uint32_t i = 0u; i < len; ++i) {
            if (u[i] != (uint16_t)(uint8_t)ascii[i]) return false;
        }
        return true;
    }
    flick_utf16_t *s = flick_json_node_utf16(doc, key_node);
    bool ok = s != NULL && s->len == len;
    for (uint32_t i = 0u; ok && i < len; ++i) {
        if (s->units[i] != (uint16_t)(uint8_t)ascii[i]) ok = false;
    }
    if (s != NULL) flick_rc_release(&s->header);
    return ok;
}
