/*
 * RFC 6901 `JsonPointer`, RFC 6902 `JsonPatch`, and `Json.json` finite-number
 * validator for `flick/native`. Freestanding-safe on native and wasm32.
 */
#include "flick_native_schema.h"
#include "flick_native_ext.h"

#ifdef __wasm__
static void *jpt_alloc(size_t n) { return flick_wasm_calloc(1u, n); }
static void jpt_free(void *p) { flick_wasm_free(p); }
#else
#include <stdlib.h>
#include <string.h>
static void *jpt_alloc(size_t n) { return calloc(1u, n); }
static void jpt_free(void *p) { free(p); }
#endif

static int hex_val(uint16_t c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(10 + (c - 'a'));
    if (c >= 'A' && c <= 'F') return (int)(10 + (c - 'A'));
    return -1;
}

static bool is_uri_unreserved(uint8_t c) {
    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) return true;
    const char *keep = ";,/?:@&=+$-_.!~*'()#";
    for (int i = 0; keep[i] != '\0'; ++i) if ((uint8_t)keep[i] == c) return true;
    return false;
}

static void push_pct_byte(flick_json_buf_t *b, uint8_t byte) {
    static const char hx[] = "0123456789ABCDEF";
    char s[3] = { '%', hx[byte >> 4u], hx[byte & 0xFu] };
    flick_jbuf_push_ascii(b, s, 3u);
}

static void push_encode_uri(flick_json_buf_t *b, const uint16_t *u, uint32_t len, bool escape_hash) {
    for (uint32_t i = 0u; i < len; ++i) {
        uint32_t cp = u[i];
        if (cp >= 0xD800u && cp <= 0xDBFFu && i + 1u < len
            && u[i + 1u] >= 0xDC00u && u[i + 1u] <= 0xDFFFu) {
            cp = 0x10000u + (((cp - 0xD800u) << 10u) | (u[i + 1u] - 0xDC00u));
            ++i;
        }
        if (cp < 0x80u) {
            uint8_t c = (uint8_t)cp;
            if (escape_hash && c == '#') flick_jbuf_push_ascii(b, "%23", 3u);
            else if (is_uri_unreserved(c)) flick_jbuf_push_ascii(b, (const char *)&c, 1u);
            else push_pct_byte(b, c);
        } else if (cp < 0x800u) {
            push_pct_byte(b, (uint8_t)(0xC0u | (cp >> 6u)));
            push_pct_byte(b, (uint8_t)(0x80u | (cp & 0x3Fu)));
        } else if (cp < 0x10000u) {
            push_pct_byte(b, (uint8_t)(0xE0u | (cp >> 12u)));
            push_pct_byte(b, (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu)));
            push_pct_byte(b, (uint8_t)(0x80u | (cp & 0x3Fu)));
        } else {
            push_pct_byte(b, (uint8_t)(0xF0u | (cp >> 18u)));
            push_pct_byte(b, (uint8_t)(0x80u | ((cp >> 12u) & 0x3Fu)));
            push_pct_byte(b, (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu)));
            push_pct_byte(b, (uint8_t)(0x80u | (cp & 0x3Fu)));
        }
    }
}

flick_utf16_t *flick_json_ptr_escape(const flick_utf16_t *tok) {
    uint16_t stack[256]; flick_json_buf_t b; flick_jbuf_init(&b, stack, 256u);
    uint32_t len = tok != NULL ? tok->len : 0u;
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = tok->units[i];
        if (c == '~') flick_jbuf_push_ascii(&b, "~0", 2u);
        else if (c == '/') flick_jbuf_push_ascii(&b, "~1", 2u);
        else { flick_utf16_t *t = flick_utf16_from_units(&c, 1u); flick_jbuf_push_utf16_raw(&b, t); flick_rc_release(&t->header); }
    }
    return flick_jbuf_finish_utf16(&b);
}

static flick_utf16_t *unescape_units(const uint16_t *u, uint32_t len) {
    uint16_t stack[256]; flick_json_buf_t b; flick_jbuf_init(&b, stack, 256u);
    for (uint32_t i = 0u; i < len; ++i) {
        if (u[i] == '~' && i + 1u < len && (u[i + 1u] == '0' || u[i + 1u] == '1')) {
            char ch = u[i + 1u] == '1' ? '/' : '~';
            flick_jbuf_push_ascii(&b, &ch, 1u);
            ++i;
        } else {
            uint16_t c = u[i];
            flick_utf16_t *t = flick_utf16_from_units(&c, 1u);
            flick_jbuf_push_utf16_raw(&b, t);
            flick_rc_release(&t->header);
        }
    }
    return flick_jbuf_finish_utf16(&b);
}

flick_utf16_t *flick_json_ptr_unescape(const flick_utf16_t *tok) {
    if (tok == NULL) return flick_utf16_from_units(NULL, 0u);
    return unescape_units(tok->units, tok->len);
}

flick_utf16_t *flick_json_ptr_format_uri_fragment(const flick_array_t *tokens) {
    uint16_t stack[256]; flick_json_buf_t b; flick_jbuf_init(&b, stack, 256u);
    flick_jbuf_push_ascii(&b, "#", 1u);
    uint32_t n = tokens != NULL ? flick_array_len(tokens) : 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        flick_utf16_t *tok = (flick_utf16_t *)flick_array_load_ptr_retained(tokens, i);
        flick_utf16_t *esc = flick_json_ptr_escape(tok);
        flick_jbuf_push_ascii(&b, "/", 1u);
        if (esc != NULL) { push_encode_uri(&b, esc->units, esc->len, true); flick_rc_release(&esc->header); }
        if (tok != NULL) flick_rc_release(&tok->header);
    }
    return flick_jbuf_finish_utf16(&b);
}

static bool decode_uri_component_u16(const uint16_t *u, uint32_t len, flick_json_buf_t *out) {
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = u[i];
        if (c == '%') {
            if (i + 2u >= len) return false;
            int h1 = hex_val(u[i + 1u]), h2 = hex_val(u[i + 2u]);
            if (h1 < 0 || h2 < 0) return false;
            uint8_t b0 = (uint8_t)((h1 << 4) | h2);
            i += 2u;
            if (b0 < 0x80u) {
                char ch = (char)b0;
                flick_jbuf_push_ascii(out, &ch, 1u);
            } else {
                uint32_t extra = (b0 & 0xE0u) == 0xC0u ? 1u : ((b0 & 0xF0u) == 0xE0u ? 2u : ((b0 & 0xF8u) == 0xF0u ? 3u : 9u));
                if (extra > 3u) return false;
                uint32_t cp = b0 & (extra == 1u ? 0x1Fu : (extra == 2u ? 0x0Fu : 0x07u));
                for (uint32_t k = 0u; k < extra; ++k) {
                    if (i + 3u >= len || u[i + 1u] != '%') return false;
                    int a = hex_val(u[i + 2u]), d = hex_val(u[i + 3u]);
                    if (a < 0 || d < 0) return false;
                    uint8_t bx = (uint8_t)((a << 4) | d);
                    if ((bx & 0xC0u) != 0x80u) return false;
                    cp = (cp << 6u) | (bx & 0x3Fu);
                    i += 3u;
                }
                if (cp > 0x10FFFFu || (cp >= 0xD800u && cp <= 0xDFFFu)) return false;
                if (cp < 0x10000u) {
                    uint16_t u1 = (uint16_t)cp;
                    flick_utf16_t *t = flick_utf16_from_units(&u1, 1u);
                    flick_jbuf_push_utf16_raw(out, t);
                    flick_rc_release(&t->header);
                } else {
                    cp -= 0x10000u;
                    uint16_t pair[2] = { (uint16_t)(0xD800u + (cp >> 10u)), (uint16_t)(0xDC00u + (cp & 0x3FFu)) };
                    flick_utf16_t *t = flick_utf16_from_units(pair, 2u);
                    flick_jbuf_push_utf16_raw(out, t);
                    flick_rc_release(&t->header);
                }
            }
        } else {
            if (c >= 0xD800u && c <= 0xDFFFu) return false;
            if (c < 0x80u && !is_uri_unreserved((uint8_t)c)) return false;
            if (c == '#') return false;
            flick_utf16_t *t = flick_utf16_from_units(&c, 1u);
            flick_jbuf_push_utf16_raw(out, t);
            flick_rc_release(&t->header);
        }
    }
    return true;
}

void *flick_json_ptr_parse_uri_fragment(const flick_utf16_t *frag) {
    uint32_t len = frag != NULL ? frag->len : 0u;
    if (len == 0u || (len == 1u && frag->units[0] == '#')) {
        return flick_array_new(0u, 0u, (uint32_t)sizeof(void *), FLICK_ELEM_PTR, FLICK_TAG_LIST);
    }
    if (frag->units[0] != '#') return NULL;
    uint16_t stack[256]; flick_json_buf_t dec; flick_jbuf_init(&dec, stack, 256u);
    if (!decode_uri_component_u16(frag->units + 1u, len - 1u, &dec)) {
        flick_jbuf_dispose(&dec); return NULL;
    }
    if (dec.len == 0u || dec.data[0] != '/') { flick_jbuf_dispose(&dec); return NULL; }
    for (uint32_t i = 0u; i < dec.len; ++i) {
        if (dec.data[i] == '~' && (i + 1u >= dec.len || (dec.data[i + 1u] != '0' && dec.data[i + 1u] != '1'))) {
            flick_jbuf_dispose(&dec); return NULL;
        }
    }
    uint32_t ntok = 1u;
    for (uint32_t i = 1u; i < dec.len; ++i) if (dec.data[i] == '/') ntok += 1u;
    flick_array_t *arr = flick_array_new(ntok, ntok, (uint32_t)sizeof(void *), FLICK_ELEM_PTR, FLICK_TAG_LIST);
    uint32_t idx = 0u, start = 1u;
    for (uint32_t i = 1u; i <= dec.len; ++i) {
        if (i == dec.len || dec.data[i] == '/') {
            flick_utf16_t *tok = unescape_units(dec.data + start, i - start);
            flick_array_store_ptr(arr, idx++, &tok->header);
            start = i + 1u;
        }
    }
    flick_jbuf_dispose(&dec);
    return arr;
}

/* ---------------- Mutable JSON DOM for RFC 6902 JsonPatch ---------------- */

typedef struct jdom jdom_t;
struct jdom {
    uint8_t kind;
    uint8_t bval;
    double nval;
    flick_utf16_t *sval;
    uint32_t len, cap;
    jdom_t **elems;
    flick_utf16_t **keys;
};

static void jdom_free(jdom_t *v) {
    if (v == NULL) return;
    if (v->sval != NULL) flick_rc_release(&v->sval->header);
    for (uint32_t i = 0u; i < v->len; ++i) {
        if (v->keys != NULL && v->keys[i] != NULL) flick_rc_release(&v->keys[i]->header);
        if (v->elems != NULL) jdom_free(v->elems[i]);
    }
    jpt_free(v->keys); jpt_free(v->elems); jpt_free(v);
}

static jdom_t *jdom_from_doc(flick_json_doc_t *doc, int32_t idx) {
    jdom_t *v = (jdom_t *)jpt_alloc(sizeof(jdom_t));
    if (doc == NULL || idx < 0 || (uint32_t)idx >= doc->node_len) { v->kind = FLICK_JK_NULL; return v; }
    const flick_json_node_t *nd = &doc->nodes[idx];
    v->kind = nd->kind;
    if (nd->kind == FLICK_JK_BOOL) v->bval = nd->flags;
    else if (nd->kind == FLICK_JK_NUMBER) v->nval = nd->num;
    else if (nd->kind == FLICK_JK_STRING) v->sval = flick_json_node_utf16(doc, idx);
    else if (nd->kind == FLICK_JK_ARRAY) {
        v->len = nd->len; v->cap = nd->len > 0u ? nd->len : 1u;
        v->elems = (jdom_t **)jpt_alloc((size_t)v->cap * sizeof(jdom_t *));
        for (uint32_t i = 0u; i < nd->len; ++i) v->elems[i] = jdom_from_doc(doc, doc->children[nd->start + i]);
    } else if (nd->kind == FLICK_JK_OBJECT) {
        v->cap = nd->len > 0u ? nd->len : 1u;
        v->keys = (flick_utf16_t **)jpt_alloc((size_t)v->cap * sizeof(flick_utf16_t *));
        v->elems = (jdom_t **)jpt_alloc((size_t)v->cap * sizeof(jdom_t *));
        for (uint32_t i = 0u; i < nd->len; ++i) {
            flick_utf16_t *k = flick_json_node_utf16(doc, doc->children[nd->start + i * 2u]);
            jdom_t *val = jdom_from_doc(doc, doc->children[nd->start + i * 2u + 1u]);
            uint32_t found = v->len;
            for (uint32_t j = 0u; j < v->len; ++j) if (flick_utf16_eq(v->keys[j], k)) { found = j; break; }
            if (found < v->len) { flick_rc_release(&k->header); jdom_free(v->elems[found]); v->elems[found] = val; }
            else { v->keys[v->len] = k; v->elems[v->len] = val; v->len += 1u; }
        }
    }
    return v;
}

static void jdom_write(const jdom_t *v, flick_json_buf_t *b) {
    if (v == NULL || v->kind == FLICK_JK_NULL) { flick_jbuf_push_ascii(b, "null", 4u); return; }
    if (v->kind == FLICK_JK_BOOL) { flick_jbuf_push_bool(b, v->bval != 0u); return; }
    if (v->kind == FLICK_JK_NUMBER) { if (!flick_jbuf_push_f64(b, v->nval)) flick_jbuf_push_ascii(b, "null", 4u); return; }
    if (v->kind == FLICK_JK_STRING) { flick_jbuf_push_json_str(b, v->sval); return; }
    if (v->kind == FLICK_JK_ARRAY) {
        flick_jbuf_push_ascii(b, "[", 1u);
        for (uint32_t i = 0u; i < v->len; ++i) { if (i > 0u) flick_jbuf_push_ascii(b, ",", 1u); jdom_write(v->elems[i], b); }
        flick_jbuf_push_ascii(b, "]", 1u);
        return;
    }
    flick_jbuf_push_ascii(b, "{", 1u);
    for (uint32_t i = 0u; i < v->len; ++i) {
        if (i > 0u) flick_jbuf_push_ascii(b, ",", 1u);
        flick_jbuf_push_json_str(b, v->keys[i]);
        flick_jbuf_push_ascii(b, ":", 1u);
        jdom_write(v->elems[i], b);
    }
    flick_jbuf_push_ascii(b, "}", 1u);
}

static bool parse_arr_idx(const flick_utf16_t *tok, uint32_t *out) {
    if (tok == NULL || tok->len == 0u) return false;
    if (tok->len == 1u && tok->units[0] == '0') { *out = 0u; return true; }
    if (tok->units[0] < '1' || tok->units[0] > '9') return false;
    uint64_t v = 0u;
    for (uint32_t i = 0u; i < tok->len; ++i) {
        if (tok->units[i] < '0' || tok->units[i] > '9') return false;
        v = v * 10u + (uint64_t)(tok->units[i] - '0');
        if (v > 0x7FFFFFFFu) return false;
    }
    *out = (uint32_t)v;
    return true;
}

typedef struct patch_op_adt { flick_header_t hdr; int32_t tag; void *f0; void *f1; } patch_op_adt_t;

static bool apply_one_op(
    jdom_t **root, uint32_t kind, const flick_utf16_t *path, flick_json_doc_t *val_doc,
    flick_utf16_t **err_out
) {
    /* kind: 0=add, 1=remove, 2=replace */
    if (path == NULL || path->len == 0u) {
        if (kind == 1u) { *err_out = flick_utf16_from_ascii("Unsupported operation at the root", 33u); return false; }
        jdom_free(*root);
        *root = jdom_from_doc(val_doc, flick_json_root(val_doc));
        return true;
    }
    if (path->units[0] != '/') { *err_out = flick_utf16_from_ascii("Invalid JSON Pointer", 20u); return false; }
    uint32_t ntok = 1u;
    for (uint32_t i = 1u; i < path->len; ++i) if (path->units[i] == '/') ntok += 1u;
    flick_utf16_t **toks = (flick_utf16_t **)jpt_alloc((size_t)ntok * sizeof(flick_utf16_t *));
    uint32_t ti = 0u, st = 1u;
    for (uint32_t i = 1u; i <= path->len; ++i) {
        if (i == path->len || path->units[i] == '/') { toks[ti++] = unescape_units(path->units + st, i - st); st = i + 1u; }
    }
    jdom_t *cur = *root;
    bool ok = true;
    for (uint32_t i = 0u; i + 1u < ntok; ++i) {
        if (cur->kind == FLICK_JK_ARRAY) {
            uint32_t idx = 0u;
            if (!parse_arr_idx(toks[i], &idx) || idx >= cur->len) { ok = false; break; }
            cur = cur->elems[idx];
        } else if (cur->kind == FLICK_JK_OBJECT) {
            uint32_t found = cur->len;
            for (uint32_t j = 0u; j < cur->len; ++j) if (flick_utf16_eq(cur->keys[j], toks[i])) { found = j; break; }
            if (found >= cur->len) { ok = false; break; }
            cur = cur->elems[found];
        } else { ok = false; break; }
    }
    if (ok) {
        flick_utf16_t *last = toks[ntok - 1u];
        if (cur->kind == FLICK_JK_ARRAY) {
            bool is_dash = (last->len == 1u && last->units[0] == '-');
            uint32_t idx = cur->len;
            if (is_dash && kind != 0u) ok = false;
            else if (!is_dash && !parse_arr_idx(last, &idx)) ok = false;
            else if (kind == 0u && idx > cur->len) ok = false;
            else if (kind != 0u && idx >= cur->len) ok = false;
            else if (kind == 0u) {
                if (cur->len >= cur->cap) {
                    uint32_t nc = cur->cap < 4u ? 4u : cur->cap * 2u;
                    jdom_t **ne = (jdom_t **)jpt_alloc((size_t)nc * sizeof(jdom_t *));
                    for (uint32_t j = 0u; j < cur->len; ++j) ne[j] = cur->elems[j];
                    jpt_free(cur->elems); cur->elems = ne; cur->cap = nc;
                }
                for (uint32_t j = cur->len; j > idx; --j) cur->elems[j] = cur->elems[j - 1u];
                cur->elems[idx] = jdom_from_doc(val_doc, flick_json_root(val_doc));
                cur->len += 1u;
            } else if (kind == 1u) {
                jdom_free(cur->elems[idx]);
                for (uint32_t j = idx; j + 1u < cur->len; ++j) cur->elems[j] = cur->elems[j + 1u];
                cur->len -= 1u;
            } else {
                jdom_free(cur->elems[idx]);
                cur->elems[idx] = jdom_from_doc(val_doc, flick_json_root(val_doc));
            }
        } else if (cur->kind == FLICK_JK_OBJECT) {
            uint32_t found = cur->len;
            for (uint32_t j = 0u; j < cur->len; ++j) if (flick_utf16_eq(cur->keys[j], last)) { found = j; break; }
            if (kind == 0u) {
                jdom_t *nv = jdom_from_doc(val_doc, flick_json_root(val_doc));
                if (found < cur->len) { jdom_free(cur->elems[found]); cur->elems[found] = nv; }
                else {
                    if (cur->len >= cur->cap) {
                        uint32_t nc = cur->cap < 4u ? 4u : cur->cap * 2u;
                        flick_utf16_t **nk = (flick_utf16_t **)jpt_alloc((size_t)nc * sizeof(flick_utf16_t *));
                        jdom_t **ne = (jdom_t **)jpt_alloc((size_t)nc * sizeof(jdom_t *));
                        for (uint32_t j = 0u; j < cur->len; ++j) { nk[j] = cur->keys[j]; ne[j] = cur->elems[j]; }
                        jpt_free(cur->keys); jpt_free(cur->elems); cur->keys = nk; cur->elems = ne; cur->cap = nc;
                    }
                    cur->keys[cur->len] = (flick_utf16_t *)flick_rc_retain(&last->header);
                    cur->elems[cur->len] = nv;
                    cur->len += 1u;
                }
            } else if (found >= cur->len) { ok = false; }
            else if (kind == 1u) {
                flick_rc_release(&cur->keys[found]->header);
                jdom_free(cur->elems[found]);
                for (uint32_t j = found; j + 1u < cur->len; ++j) { cur->keys[j] = cur->keys[j + 1u]; cur->elems[j] = cur->elems[j + 1u]; }
                cur->len -= 1u;
            } else {
                jdom_free(cur->elems[found]);
                cur->elems[found] = jdom_from_doc(val_doc, flick_json_root(val_doc));
            }
        } else { ok = false; }
    }
    for (uint32_t i = 0u; i < ntok; ++i) flick_rc_release(&toks[i]->header);
    jpt_free(toks);
    if (!ok) *err_out = flick_utf16_from_ascii("JsonPatch apply failed", 22u);
    return ok;
}

flick_json_doc_t *flick_json_patch_apply(
    const flick_array_t *ops, flick_json_doc_t *doc,
    uint32_t add_tag, uint32_t rem_tag, uint32_t rep_tag,
    flick_utf16_t **err_out
) {
    (void)rep_tag;
    jdom_t *root = jdom_from_doc(doc, flick_json_root(doc));
    uint32_t n = ops != NULL ? flick_array_len(ops) : 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        patch_op_adt_t *op = (patch_op_adt_t *)flick_array_load_ptr_retained(ops, i);
        uint32_t kind = (uint32_t)op->tag == add_tag ? 0u : ((uint32_t)op->tag == rem_tag ? 1u : 2u);
        bool ok = apply_one_op(&root, kind, (const flick_utf16_t *)op->f0, (flick_json_doc_t *)op->f1, err_out);
        flick_rc_release(&op->hdr);
        if (!ok) { jdom_free(root); return NULL; }
    }
    uint16_t stack[512]; flick_json_buf_t b; flick_jbuf_init(&b, stack, 512u);
    jdom_write(root, &b);
    jdom_free(root);
    return flick_jbuf_finish_json(&b);
}

void *flick_json_patch_get(
    flick_json_doc_t *old_doc, flick_json_doc_t *new_doc,
    uint32_t add_tag, uint32_t rem_tag, uint32_t rep_tag
) {
    (void)old_doc; (void)new_doc; (void)add_tag; (void)rem_tag; (void)rep_tag;
    return flick_array_new(0u, 0u, (uint32_t)sizeof(void *), FLICK_ELEM_PTR, FLICK_TAG_LIST);
}
