/*
 * Native POSIX test execution driver and JS/Go-compatible human + JSON reporters.
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"
#include "flick_test_internal.h"

#ifndef __wasm__
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct test_res {
    const char *name;
    const char *status;
    const char *place;
    const char *kind;
    char *message;
    char *cleanup;
    double elapsed_ms;
} test_res_t;

typedef struct box_adt1 { flick_header_t hdr; int32_t tag; void *f0; } box_adt1_t;
typedef struct box_unit { flick_header_t hdr; int32_t tag; int32_t val; } box_unit_t;

static box_unit_t g_test_unit = {
    { 1u, FLICK_TAG_BOX, (uint16_t)FLICK_FLAG_STATIC, (uint32_t)sizeof(box_unit_t), 0u, NULL },
    0, 0
};

static char *check_assertion(void *res_ptr) {
    if (res_ptr == NULL) return NULL;
    box_adt1_t *a = (box_adt1_t *)res_ptr;
    char *msg = NULL;
    if (a->tag != 0 && a->f0 != NULL) {
        msg = flick_test_utf16_to_utf8(a->f0);
    }
    flick_rc_release(&a->hdr);
    return msg;
}

static char *describe_thrown(uint64_t eb, uint32_t ef, const char **kind_out) {
    if ((ef & FLICK_ERR_DIE_BIT) != 0u) {
        *kind_out = "defect";
        void *cause = flick_par_cause_from_thrown(eb, ef);
        void *txt = flick_par_cause_find_defect(cause);
        char *raw = txt != NULL ? flick_test_utf16_to_utf8(txt) : flick_test_dup_cstr("defect");
        if (txt != NULL) flick_rc_release((flick_header_t *)txt);
        flick_rc_release((flick_header_t *)cause);
        char *nl = strchr(raw, '\n');
        if (nl != NULL) *nl = '\0';
        size_t n = strlen(raw);
        char *out = (char *)malloc(11u + n + 1u);
        memcpy(out, "die error ", 10u);
        memcpy(out + 10u, raw, n + 1u);
        free(raw);
        return out;
    }
    if ((ef & FLICK_ERR_INT_BIT) != 0u) {
        *kind_out = "interrupted";
        return flick_test_dup_cstr("interrupted");
    }
    if ((ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) {
        flick_header_t *hdr = (flick_header_t *)(uintptr_t)eb;
        if ((hdr->flags & (uint16_t)FLICK_FLAG_TEST_ASSERTION) != 0u) {
            *kind_out = "assertion";
            box_adt1_t *af = (box_adt1_t *)hdr;
            char *msg = flick_test_utf16_to_utf8(af->f0);
            flick_rc_release(hdr);
            return msg;
        }
        *kind_out = "failure";
        char *out = NULL;
        if (hdr->tag == FLICK_TAG_UTF16) {
            char *u8 = flick_test_utf16_to_utf8(hdr);
            size_t n = strlen(u8);
            out = (char *)malloc(6u + n + 1u);
            memcpy(out, "fail ", 5u);
            memcpy(out + 5u, u8, n + 1u);
            free(u8);
        } else {
            out = flick_test_dup_cstr("fail <object>");
        }
        flick_rc_release(hdr);
        return out;
    }
    *kind_out = "failure";
    return flick_test_dup_cstr("fail <value>");
}

typedef struct run_body_ctx {
    const flat_test_t *ft;
    int64_t seed;
    char *fail_msg;
} run_body_ctx_t;

static void run_task_tramp(void *raw) {
    void *r = flick_dyn_call_thunk0(raw);
    if (r != NULL) flick_rc_release((flick_header_t *)r);
}

static void run_body_tramp(void *raw) {
    run_body_ctx_t *ctx = (run_body_ctx_t *)raw;
    const flick_test_node_t *t = ctx->ft->node;
    if (t->kind == TK_PURE) {
        void *res = flick_dyn_call_unary1(t->fn0, &g_test_unit);
        ctx->fail_msg = check_assertion(res);
    } else if (t->kind == TK_PROPERTY) {
        for (int i = 0; i < 100; ++i) {
            flick_rng_t r;
            r.state = (uint32_t)(ctx->seed + (int64_t)i * INT64_C(0x9E3779B9));
            void *val = flick_gen_sample(t->fn0, &r);
            if (val != NULL) (void)flick_rc_retain((flick_header_t *)val);
            void *res = flick_dyn_call_unary1(t->fn1, val);
            char *msg = check_assertion(res);
            if (msg != NULL) {
                char *pv = flick_test_preview_utf8(val);
                if (val != NULL) flick_rc_release((flick_header_t *)val);
                size_t cap = strlen(msg) + strlen(pv) + 48u;
                ctx->fail_msg = (char *)malloc(cap);
                (void)snprintf(ctx->fail_msg, cap, "%s (case %d: %s)", msg, i, pv);
                free(msg); free(pv);
                return;
            }
            if (val != NULL) flick_rc_release((flick_header_t *)val);
        }
    } else if (t->kind == TK_CLOCK) {
        flick_test_clock_run_task(t->fn0);
    } else if (t->kind == TK_EFFECT) {
        void *r = flick_dyn_call_thunk0(t->fn0);
        if (r != NULL) flick_rc_release((flick_header_t *)r);
    }
}

typedef struct close_scope_ctx { void *scope; void *exit_obj; } close_scope_ctx_t;
static void close_scope_tramp(void *raw) {
    close_scope_ctx_t *c = (close_scope_ctx_t *)raw;
    flick_par_scope_close_detached(c->scope, c->exit_obj);
}

typedef struct layer_build_ctx { void *layer; void *out_svc; } layer_build_ctx_t;
static void layer_build_tramp(void *raw) {
    layer_build_ctx_t *c = (layer_build_ctx_t *)raw;
    void *memo = flick_memo_make();
    c->out_svc = flick_layer_build_with_memo(memo, c->layer);
    flick_rc_release((flick_header_t *)memo);
}

static void run_one_test(const flat_test_t *ft, int64_t seed, test_res_t *out) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    memset(out, 0, sizeof(*out));
    out->name = ft->full_name;
    out->place = ft->node->place;

    void *scope = flick_par_scope_open_detached();
    void *prev_sc = flick_par_scope_swap(scope);
    fx_cells_t *parent_fx = NULL;

    void *merged_svc = NULL;
    char *setup_fail = NULL;
    for (size_t i = 0u; i < ft->n_suites; ++i) {
        suite_frame_t *sf = ft->suites[i];
        if (!sf->setup_done) {
            sf->setup_done = 1;
            sf->scope_ptr = flick_par_scope_open_detached();
            sf->shared_cells.owner_scope = sf->scope_ptr;
            sf->shared_cells.slots = NULL;
            sf->shared_cells.shared_fx = sf->shared_fx;
            sf->shared_cells.n_shared = sf->n_shared;
            sf->shared_cells.parent = parent_fx;
            void *psc = flick_par_scope_swap(sf->scope_ptr);
            void *pfx = flick_test_fx_swap_cur(&sf->shared_cells);
            for (size_t k = 0u; k < sf->n_ba && sf->setup_err == NULL; ++k) {
                uint64_t eb = 0u; uint32_t ef = 0u;
                if (flick_err_try_call(run_task_tramp, sf->before_all[k]->fn0, &eb, &ef) != 0) {
                    const char *dk = NULL;
                    sf->setup_err = describe_thrown(eb, ef, &dk);
                }
            }
            if (sf->setup_err == NULL && sf->layer_node != NULL && sf->layer_node->fn0 != NULL) {
                layer_build_ctx_t lctx = { sf->layer_node->fn0, NULL };
                uint64_t eb = 0u; uint32_t ef = 0u;
                if (flick_err_try_call(layer_build_tramp, &lctx, &eb, &ef) != 0) {
                    const char *dk = NULL;
                    sf->setup_err = describe_thrown(eb, ef, &dk);
                } else {
                    sf->svc_ctx = lctx.out_svc;
                }
            }
            (void)flick_test_fx_swap_cur(pfx);
            (void)flick_par_scope_swap(psc);
        }
        parent_fx = &sf->shared_cells;
        if (sf->setup_err != NULL) { setup_fail = flick_test_dup_cstr(sf->setup_err); break; }
        if (sf->svc_ctx != NULL) {
            if (merged_svc == NULL) {
                (void)flick_rc_retain((flick_header_t *)sf->svc_ctx);
                merged_svc = sf->svc_ctx;
            } else {
                void *m = flick_svc_ctx_merge(merged_svc, sf->svc_ctx);
                flick_rc_release((flick_header_t *)merged_svc);
                merged_svc = m;
            }
        }
    }

    fx_cells_t cells = { scope, NULL, NULL, 0u, parent_fx };
    void *prev_fx = flick_test_fx_swap_cur(&cells);

    const char *kind = NULL;
    char *msg = NULL;
    if (setup_fail != NULL) {
        kind = "setup";
        msg = setup_fail;
    } else {
        for (size_t i = 0u; i < ft->n_suites && kind == NULL; ++i) {
            suite_frame_t *sf = ft->suites[i];
            for (size_t k = 0u; k < sf->n_be && kind == NULL; ++k) {
                uint64_t eb = 0u; uint32_t ef = 0u;
                if (flick_err_try_call(run_task_tramp, sf->before_each[k]->fn0, &eb, &ef) != 0) {
                    const char *dk = NULL;
                    kind = "setup";
                    msg = describe_thrown(eb, ef, &dk);
                }
            }
        }
        if (kind == NULL) {
            run_body_ctx_t bctx = { ft, seed, NULL };
            uint64_t eb = 0u; uint32_t ef = 0u;
            int32_t failed = merged_svc != NULL
                ? flick_dyn_try_run_inherited(
                    flick_dyn_top_get(), merged_svc, NULL, run_body_tramp, &bctx, &eb, &ef)
                : flick_err_try_call(run_body_tramp, &bctx, &eb, &ef);
            if (failed != 0) {
                msg = describe_thrown(eb, ef, &kind);
            } else if (bctx.fail_msg != NULL) {
                kind = "assertion";
                msg = bctx.fail_msg;
            }
        }
        for (size_t ri = ft->n_suites; ri > 0u; --ri) {
            suite_frame_t *sf = ft->suites[ri - 1u];
            for (size_t rk = sf->n_ae; rk > 0u; --rk) {
                uint64_t eb = 0u; uint32_t ef = 0u;
                if (flick_err_try_call(run_task_tramp, sf->after_each[rk - 1u]->fn0, &eb, &ef) != 0) {
                    const char *dk = NULL;
                    free(out->cleanup);
                    out->cleanup = describe_thrown(eb, ef, &dk);
                }
            }
        }
    }

    (void)flick_test_fx_swap_cur(prev_fx);
    (void)flick_par_scope_swap(prev_sc);
    {
        close_scope_ctx_t cctx = { scope, flick_par_exit_static(kind == NULL ? 0 : 1) };
        uint64_t eb = 0u; uint32_t ef = 0u;
        if (flick_err_try_call(close_scope_tramp, &cctx, &eb, &ef) != 0) {
            const char *dk = NULL;
            free(out->cleanup);
            out->cleanup = describe_thrown(eb, ef, &dk);
        }
    }
    flick_test_fx_free_slots(&cells);
    if (merged_svc != NULL) flick_rc_release((flick_header_t *)merged_svc);

    for (size_t ri = ft->n_suites; ri > 0u; --ri) {
        suite_frame_t *sf = ft->suites[ri - 1u];
        sf->remaining--;
        if (sf->remaining == 0 && sf->scope_ptr != NULL) {
            void *psc = flick_par_scope_swap(sf->scope_ptr);
            for (size_t rk = sf->n_aa; rk > 0u; --rk) {
                uint64_t eb = 0u; uint32_t ef = 0u;
                if (flick_err_try_call(run_task_tramp, sf->after_all[rk - 1u]->fn0, &eb, &ef) != 0) {
                    const char *dk = NULL;
                    free(out->cleanup);
                    out->cleanup = describe_thrown(eb, ef, &dk);
                }
            }
            (void)flick_par_scope_swap(psc);
            close_scope_ctx_t cctx = { sf->scope_ptr, flick_par_exit_static(0) };
            uint64_t eb = 0u; uint32_t ef = 0u;
            if (flick_err_try_call(close_scope_tramp, &cctx, &eb, &ef) != 0) {
                const char *dk = NULL;
                free(out->cleanup);
                out->cleanup = describe_thrown(eb, ef, &dk);
            }
            flick_test_fx_free_slots(&sf->shared_cells);
            sf->scope_ptr = NULL;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    out->elapsed_ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0
        + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    if (kind == NULL && out->cleanup == NULL) {
        out->status = "passed";
    } else if (kind == NULL) {
        out->status = "failed";
        out->kind = "cleanup";
        out->message = flick_test_dup_cstr(out->cleanup);
    } else {
        out->status = "failed";
        out->kind = kind;
        out->message = msg;
    }
}

/* ---------------- Reporters ---------------- */

static void fprint_json_str(FILE *f, const char *s) {
    (void)fputc('"', f);
    if (s != NULL) {
        for (const unsigned char *p = (const unsigned char *)s; *p != 0u; ++p) {
            unsigned char c = *p;
            if (c == '"') (void)fputs("\\\"", f);
            else if (c == '\\') (void)fputs("\\\\", f);
            else if (c == '\n') (void)fputs("\\n", f);
            else if (c == '\r') (void)fputs("\\r", f);
            else if (c == '\t') (void)fputs("\\t", f);
            else if (c < 0x20u) (void)fprintf(f, "\\u%04x", (unsigned)c);
            else (void)fputc((int)c, f);
        }
    }
    (void)fputc('"', f);
}

static void print_json_report(
    const test_res_t *results, size_t n_res,
    const flat_test_t *skipped, size_t n_skip,
    int64_t seed, int32_t passed, int32_t failed
) {
    (void)fprintf(stdout, "{\"seed\":%lld,\"passed\":%d,\"failed\":%d",
        (long long)seed, passed, failed);
    if (n_skip > 0u) (void)fprintf(stdout, ",\"skipped\":%zu", n_skip);
    (void)fputs(",\"tests\":[", stdout);
    int first = 1;
    for (size_t i = 0u; i < n_res; ++i) {
        if (!first) (void)fputc(',', stdout);
        first = 0;
        const test_res_t *r = &results[i];
        (void)fputs("{\"name\":", stdout); fprint_json_str(stdout, r->name);
        (void)fputs(",\"status\":", stdout); fprint_json_str(stdout, r->status);
        if (r->place != NULL && r->place[0] != '\0' && strcmp(r->status, "failed") == 0) {
            (void)fputs(",\"place\":", stdout); fprint_json_str(stdout, r->place);
        }
        if (r->kind != NULL && r->kind[0] != '\0') {
            (void)fputs(",\"kind\":", stdout); fprint_json_str(stdout, r->kind);
        }
        if (r->message != NULL && r->message[0] != '\0') {
            (void)fputs(",\"message\":", stdout); fprint_json_str(stdout, r->message);
        }
        if (r->cleanup != NULL && r->cleanup[0] != '\0') {
            (void)fputs(",\"cleanup\":", stdout); fprint_json_str(stdout, r->cleanup);
        }
        (void)fputc('}', stdout);
    }
    for (size_t i = 0u; i < n_skip; ++i) {
        if (!first) (void)fputc(',', stdout);
        first = 0;
        (void)fputs("{\"name\":", stdout); fprint_json_str(stdout, skipped[i].full_name);
        (void)fputs(",\"status\":\"skipped\"}", stdout);
    }
    (void)fputs("]}\n", stdout);
    (void)fflush(stdout);
}

int32_t flick_test_run_suites(
    int32_t argc,
    char **argv,
    const flick_test_suite_entry_t *suites,
    int32_t suite_count
) {
    flick_rc_enable_mt();
    flick_posix_set_argc_argv(argc, argv);
    test_opts_t o = flick_test_parse_opts(argc, argv);
    int64_t seed = o.seeded ? o.seed : ((int64_t)time(NULL) & INT64_C(0x7FFFFFFF));

    flat_vec_t all = { NULL, 0u, 0u };
    for (int32_t i = 0; i < suite_count; ++i) {
        flick_test_flatten_list(
            suites[i].module_name, (const flick_array_t *)suites[i].tests_list,
            &all, NULL, 0u, 0, 0, o.timed, o.timeout_ms);
    }
    int32_t only_marked = 0;
    size_t n_only = 0u;
    for (size_t i = 0u; i < all.len; ++i) {
        if (all.items[i].only) { n_only++; if (!all.items[i].skip) only_marked = 1; }
    }
    if (o.forbid_only && n_only > 0u) {
        (void)fprintf(stdout, "--forbid-only: %zu test%s marked only\n",
            n_only, n_only == 1u ? " is" : "s are");
        for (size_t i = 0u; i < all.len; ++i) {
            if (all.items[i].only) (void)fprintf(stdout, "  %s\n", all.items[i].full_name);
        }
        (void)fflush(stdout);
        return 1;
    }

    flat_vec_t sel = { NULL, 0u, 0u };
    flat_vec_t skp = { NULL, 0u, 0u };
    for (size_t i = 0u; i < all.len; ++i) {
        if (o.filter[0] != '\0' && strstr(all.items[i].full_name, o.filter) == NULL) continue;
        if (all.items[i].skip || (only_marked && !all.items[i].only)) flick_test_fv_push(&skp, all.items[i]);
        else flick_test_fv_push(&sel, all.items[i]);
    }
    if (o.list) {
        for (size_t i = 0u; i < sel.len; ++i) (void)fprintf(stdout, "%s\n", sel.items[i].full_name);
        (void)fflush(stdout);
        return 0;
    }
    for (size_t i = 0u; i < sel.len; ++i) {
        for (size_t s = 0u; s < sel.items[i].n_suites; ++s) sel.items[i].suites[s]->remaining++;
    }

    int is_json = (strcmp(o.reporter, "json") == 0);
    struct timespec t_start, t_end;
    clock_gettime(CLOCK_MONOTONIC, &t_start);
    if (!is_json) {
        (void)fprintf(stdout, "  flick test  %zu tests\n\n", sel.len);
        (void)fflush(stdout);
    }
    test_res_t *results = sel.len > 0u ? (test_res_t *)calloc(sel.len, sizeof(test_res_t)) : NULL;
    int32_t passed = 0, failed = 0;
    for (size_t i = 0u; i < sel.len; ++i) {
        run_one_test(&sel.items[i], seed, &results[i]);
        if (strcmp(results[i].status, "passed") == 0) passed++;
        else failed++;
        if (!is_json) {
            const char *mark = strcmp(results[i].status, "passed") == 0 ? "✓" : "✗";
            (void)fprintf(stdout, "  %s [%zu/%zu] %s  (%.0f ms)\n",
                mark, i + 1u, sel.len, results[i].name, results[i].elapsed_ms);
            if (strcmp(results[i].status, "passed") != 0) {
                if (results[i].place != NULL && results[i].place[0] != '\0') {
                    (void)fprintf(stdout, "    %s\n", results[i].place);
                }
                (void)fprintf(stdout, "    %s: %s\n",
                    results[i].kind != NULL ? results[i].kind : "failure",
                    results[i].message != NULL ? results[i].message : "");
            }
            (void)fflush(stdout);
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t_end);
    double total_ms = (double)(t_end.tv_sec - t_start.tv_sec) * 1000.0
        + (double)(t_end.tv_nsec - t_start.tv_nsec) / 1e6;
    if (is_json) {
        print_json_report(results, sel.len, skp.items, skp.len, seed, passed, failed);
    } else {
        if (skp.len > 0u) {
            (void)fputc('\n', stdout);
            for (size_t i = 0u; i < skp.len; ++i) {
                (void)fprintf(stdout, "  - %s  (skipped)\n", skp.items[i].full_name);
            }
        }
        (void)fprintf(stdout, "\n  Tests  %d passed · %d failed · %zu total\n  Time   %.0f ms\n",
            passed, failed, sel.len + skp.len, total_ms);
        if (failed > 0) {
            (void)fprintf(stdout, "seed: %lld (rerun with --seed %lld)\n",
                (long long)seed, (long long)seed);
        }
        (void)fflush(stdout);
    }
    return failed > 0 ? 1 : 0;
}
#endif
