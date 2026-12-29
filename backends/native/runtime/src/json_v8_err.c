/*
 * V8-compatible JSON parse error message formatting (`json_v8_err.c`).
 * Freestanding-safe on both native x86_64 and wasm32.
 */
#include "flick_native_schema.h"

static bool u16_eq_ascii(const uint16_t *u, uint32_t len, const char *s) {
    uint32_t i = 0u;
    while (s[i] != '\0') {
        if (i >= len || u[i] != (uint16_t)(uint8_t)s[i]) return false;
        ++i;
    }
    return i == len;
}

static void push_u32(flick_json_buf_t *b, uint32_t v) {
    flick_jbuf_push_u64(b, (uint64_t)v);
}

static void push_units(flick_json_buf_t *b, const uint16_t *u, uint32_t n) {
    if (n == 0u) return;
    flick_utf16_t *tmp = flick_utf16_from_units(u, n);
    if (tmp != NULL) {
        flick_jbuf_push_utf16_raw(b, tmp);
        flick_rc_release(&tmp->header);
    }
}

flick_utf16_t *flick_json_v8_err(
    const uint16_t *u, uint32_t len, uint32_t pos, const char *problem
) {
    uint16_t stack[512];
    flick_json_buf_t b;
    flick_jbuf_init(&b, stack, 512u);
    flick_jbuf_push_ascii(&b, "not JSON: ", 10u);
    if (problem != NULL) {
        uint32_t plen = 0u;
        while (problem[plen] != '\0') ++plen;
        flick_jbuf_push_ascii(&b, problem, plen);
        bool ends_json = plen >= 4u && problem[plen - 4u] == 'J' && problem[plen - 3u] == 'S'
            && problem[plen - 2u] == 'O' && problem[plen - 1u] == 'N';
        if (ends_json) flick_jbuf_push_ascii(&b, " at position ", 13u);
        else flick_jbuf_push_ascii(&b, " in JSON at position ", 21u);
        uint32_t p = pos <= len ? pos : len;
        uint32_t line = 1u;
        uint32_t last_nl = 0u;
        bool has_nl = false;
        for (uint32_t i = 0u; i < p; ++i) {
            if (u[i] == '\n') { line += 1u; last_nl = i + 1u; has_nl = true; }
        }
        uint32_t col = (has_nl ? (p - last_nl) : p) + 1u;
        push_u32(&b, p);
        flick_jbuf_push_ascii(&b, " (line ", 7u);
        push_u32(&b, line);
        flick_jbuf_push_ascii(&b, " column ", 8u);
        push_u32(&b, col);
        flick_jbuf_push_ascii(&b, ")", 1u);
        return flick_jbuf_finish_utf16(&b);
    }
    if (pos >= len) {
        flick_jbuf_push_ascii(&b, "Unexpected end of JSON input", 28u);
        return flick_jbuf_finish_utf16(&b);
    }
    if (u16_eq_ascii(u, len, "NaN") || u16_eq_ascii(u, len, "Infinity")
        || u16_eq_ascii(u, len, "undefined") || u16_eq_ascii(u, len, "[object Object]")) {
        flick_jbuf_push_ascii(&b, "\"", 1u);
        push_units(&b, u, len);
        flick_jbuf_push_ascii(&b, "\" is not valid JSON", 19u);
        return flick_jbuf_finish_utf16(&b);
    }
    flick_jbuf_push_ascii(&b, "Unexpected token '", 18u);
    push_units(&b, u + pos, 1u);
    flick_jbuf_push_ascii(&b, "', ", 3u);
    const uint32_t ctx = 10u;
    if (len < 2u * ctx + 1u) {
        flick_jbuf_push_ascii(&b, "\"", 1u);
        push_units(&b, u, len);
        flick_jbuf_push_ascii(&b, "\"", 1u);
    } else if (pos < ctx) {
        flick_jbuf_push_ascii(&b, "\"", 1u);
        push_units(&b, u, pos + ctx);
        flick_jbuf_push_ascii(&b, "\"...", 4u);
    } else if (pos < len - ctx) {
        flick_jbuf_push_ascii(&b, "...\"", 4u);
        push_units(&b, u + (pos - ctx), 2u * ctx);
        flick_jbuf_push_ascii(&b, "\"...", 4u);
    } else {
        flick_jbuf_push_ascii(&b, "...\"", 4u);
        push_units(&b, u + (pos - ctx), len - (pos - ctx));
        flick_jbuf_push_ascii(&b, "\"", 1u);
    }
    flick_jbuf_push_ascii(&b, " is not valid JSON", 18u);
    return flick_jbuf_finish_utf16(&b);
}

static bool node_has_nonfinite(const flick_json_doc_t *doc, int32_t idx) {
    if (idx < 0 || (uint32_t)idx >= doc->node_len) return false;
    const flick_json_node_t *nd = &doc->nodes[idx];
    if (nd->kind == FLICK_JK_NUMBER) {
        union { double d; uint64_t u; } cv; cv.d = nd->num;
        return (cv.u & UINT64_C(0x7FFFFFFFFFFFFFFF)) >= UINT64_C(0x7FF0000000000000);
    }
    if (nd->kind == FLICK_JK_ARRAY) {
        for (uint32_t i = 0u; i < nd->len; ++i) {
            if (node_has_nonfinite(doc, doc->children[nd->start + i])) return true;
        }
    } else if (nd->kind == FLICK_JK_OBJECT) {
        for (uint32_t i = 0u; i < nd->len; ++i) {
            if (node_has_nonfinite(doc, doc->children[nd->start + i * 2u + 1u])) return true;
        }
    }
    return false;
}

bool flick_json_validate_doc(
    flick_json_doc_t *doc, flick_utf16_t **path_out, flick_utf16_t **msg_out
) {
    int32_t root = flick_json_root(doc);
    if (root < 0) {
        *path_out = flick_utf16_from_ascii("(root)", 6u);
        *msg_out = flick_utf16_from_ascii("expected JSON value, got null", 29u);
        return false;
    }
    if (!node_has_nonfinite(doc, root)) return true;
    const flick_json_node_t *nd = &doc->nodes[root];
    *path_out = flick_utf16_from_ascii("(root)", 6u);
    if (nd->kind == FLICK_JK_ARRAY) *msg_out = flick_utf16_from_ascii("expected JSON value, got an array", 33u);
    else if (nd->kind == FLICK_JK_OBJECT) *msg_out = flick_utf16_from_ascii("expected JSON value, got an object", 34u);
    else if (nd->kind == FLICK_JK_NUMBER) {
        if (nd->num < 0.0) *msg_out = flick_utf16_from_ascii("expected JSON value, got -Infinity", 34u);
        else if (nd->num > 0.0) *msg_out = flick_utf16_from_ascii("expected JSON value, got Infinity", 33u);
        else *msg_out = flick_utf16_from_ascii("expected JSON value, got NaN", 28u);
    } else {
        *msg_out = flick_utf16_from_ascii("expected JSON value", 19u);
    }
    return false;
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

static bool json_str_eq(
    const flick_json_doc_t *da, int32_t na, const flick_json_doc_t *db, int32_t nb
) {
    flick_utf16_t *sa = flick_json_node_utf16(da, na);
    flick_utf16_t *sb = flick_json_node_utf16(db, nb);
    bool eq = sa != NULL && sb != NULL && flick_utf16_eq(sa, sb);
    if (sa != NULL) flick_rc_release(&sa->header);
    if (sb != NULL) flick_rc_release(&sb->header);
    return eq;
}

static bool json_node_eq(
    const flick_json_doc_t *da, int32_t ia,
    const flick_json_doc_t *db, int32_t ib,
    int depth
) {
    if (depth > 256 || ia < 0 || ib < 0
        || (uint32_t)ia >= da->node_len || (uint32_t)ib >= db->node_len) {
        return false;
    }
    const flick_json_node_t *na = &da->nodes[ia];
    const flick_json_node_t *nb = &db->nodes[ib];
    if (na->kind != nb->kind) return false;
    switch (na->kind) {
    case FLICK_JK_NULL: return true;
    case FLICK_JK_BOOL: return (na->flags != 0u) == (nb->flags != 0u);
    case FLICK_JK_NUMBER: return na->num == nb->num;
    case FLICK_JK_STRING: return json_str_eq(da, ia, db, ib);
    case FLICK_JK_ARRAY: {
        if (na->len != nb->len) return false;
        for (uint32_t i = 0u; i < na->len; ++i) {
            if (!json_node_eq(
                    da, da->children[na->start + i], db, db->children[nb->start + i], depth + 1
                )) {
                return false;
            }
        }
        return true;
    }
    case FLICK_JK_OBJECT: {
        uint32_t uniq_a = 0u;
        for (uint32_t i = 0u; i < na->len; ++i) {
            int32_t ka = da->children[na->start + i * 2u];
            bool shadowed = false;
            for (uint32_t k = i + 1u; k < na->len; ++k) {
                if (json_str_eq(da, ka, da, da->children[na->start + k * 2u])) {
                    shadowed = true;
                    break;
                }
            }
            if (shadowed) continue;
            uniq_a += 1u;
            int32_t vb = -1;
            for (uint32_t j = nb->len; j > 0u; --j) {
                if (json_str_eq(da, ka, db, db->children[nb->start + (j - 1u) * 2u])) {
                    vb = db->children[nb->start + (j - 1u) * 2u + 1u];
                    break;
                }
            }
            if (vb < 0 || !json_node_eq(da, da->children[na->start + i * 2u + 1u], db, vb, depth + 1)) {
                return false;
            }
        }
        uint32_t uniq_b = 0u;
        for (uint32_t j = 0u; j < nb->len; ++j) {
            int32_t kb = db->children[nb->start + j * 2u];
            bool shadowed = false;
            for (uint32_t k = j + 1u; k < nb->len; ++k) {
                if (json_str_eq(db, kb, db, db->children[nb->start + k * 2u])) {
                    shadowed = true;
                    break;
                }
            }
            if (!shadowed) uniq_b += 1u;
        }
        return uniq_a == uniq_b;
    }
    default: return false;
    }
}

int32_t flick_json_doc_eq(const flick_header_t *a, const flick_header_t *b) {
    if (a == b) return 1;
    if (a == NULL || b == NULL) return 0;
    flick_json_doc_t *da = (flick_json_doc_t *)(uintptr_t)a;
    flick_json_doc_t *db = (flick_json_doc_t *)(uintptr_t)b;
    int32_t ra = flick_json_root(da);
    int32_t rb = flick_json_root(db);
    return json_node_eq(da, ra, db, rb, 0) ? 1 : 0;
}
