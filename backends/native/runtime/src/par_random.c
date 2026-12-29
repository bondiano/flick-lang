/*
 * Seeded ISAAC CSPRNG for `Random.with_seed` matching JS/Go bit-for-bit.
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_ext.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <math.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

typedef struct flick_isaac {
    uint32_t memory[256];
    uint32_t result[256];
    uint32_t accumulator;
    uint32_t last_result;
    uint32_t count;
    int32_t generation;
} flick_isaac_t;

static pthread_once_t g_isaac_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_isaac_key;

static void isaac_pnrg(flick_isaac_t *r) {
    r->count++;
    r->last_result += r->count;
    for (int i = 0; i < 256; ++i) {
        switch (i & 3) {
        case 0: r->accumulator ^= r->accumulator << 13u; break;
        case 1: r->accumulator ^= r->accumulator >> 6u; break;
        case 2: r->accumulator ^= r->accumulator << 2u; break;
        case 3: r->accumulator ^= r->accumulator >> 16u; break;
        }
        r->accumulator += r->memory[(i + 128) & 0xff];
        uint32_t x = r->memory[i];
        r->memory[i] = r->memory[(x >> 2u) & 0xffu] + r->accumulator + r->last_result;
        uint32_t y = r->memory[i];
        r->result[i] = r->memory[(y >> 10u) & 0xffu] + x;
        r->last_result = r->result[i];
    }
}

static uint32_t isaac_next_u32(flick_isaac_t *r) {
    if (r->generation == 0) {
        isaac_pnrg(r);
        r->generation = 256;
    }
    r->generation--;
    return r->result[r->generation];
}

static double isaac_next_double(flick_isaac_t *r) {
    uint32_t hi = isaac_next_u32(r) & 0x1fffffu;
    uint32_t lo = isaac_next_u32(r);
    return ((double)hi * 4294967296.0 + (double)lo) / 9007199254740992.0;
}

static int32_t tls_rng_hook(double *out_val) {
    flick_isaac_t *r = (flick_isaac_t *)pthread_getspecific(g_isaac_key);
    if (r == NULL) return 0;
    *out_val = isaac_next_double(r);
    return 1;
}

static void isaac_tls_init(void) {
    (void)pthread_key_create(&g_isaac_key, NULL);
    flick_posix_register_rng_hook(tls_rng_hook);
}

static void isaac_seed(flick_isaac_t *r, double seed_val) {
    memset(r, 0, sizeof(*r));
    r->result[0] = (uint32_t)flick_f64_to_i32_wrap(seed_val);
    uint32_t a = 0x9e3779b9u, b = a, c = a, d = a, e = a, f = a, g = a, h = a;
#define ISAAC_MIX() do { \
    a ^= b << 11u; d += a; b += c; \
    b ^= c >> 2u;  e += b; c += d; \
    c ^= d << 8u;  f += c; d += e; \
    d ^= e >> 16u; g += d; e += f; \
    e ^= f << 10u; h += e; f += g; \
    f ^= g >> 4u;  a += f; g += h; \
    g ^= h << 8u;  b += g; h += a; \
    h ^= a >> 9u;  c += h; a += b; \
} while (0)
    for (int i = 0; i < 4; ++i) ISAAC_MIX();
    const uint32_t *srcs[2] = { r->result, r->memory };
    for (int pass = 0; pass < 2; ++pass) {
        const uint32_t *from = srcs[pass];
        for (int i = 0; i < 256; i += 8) {
            a += from[i]; b += from[i + 1]; c += from[i + 2]; d += from[i + 3];
            e += from[i + 4]; f += from[i + 5]; g += from[i + 6]; h += from[i + 7];
            ISAAC_MIX();
            r->memory[i] = a; r->memory[i + 1] = b; r->memory[i + 2] = c; r->memory[i + 3] = d;
            r->memory[i + 4] = e; r->memory[i + 5] = f; r->memory[i + 6] = g; r->memory[i + 7] = h;
        }
    }
#undef ISAAC_MIX
    isaac_pnrg(r);
    r->generation = 256;
}

typedef struct seeded_ctx {
    uint64_t (*tramp)(void *);
    void *task_cl;
    uint64_t out_bits;
} seeded_ctx_t;

static void seeded_run_tramp(void *raw) {
    seeded_ctx_t *ctx = (seeded_ctx_t *)raw;
    ctx->out_bits = ctx->tramp(ctx->task_cl);
}

uint64_t flick_random_with_seed(double seed, uint64_t (*tramp)(void *), void *task_cl) {
    (void)pthread_once(&g_isaac_once, isaac_tls_init);
    flick_isaac_t *gen = (flick_isaac_t *)malloc(sizeof(flick_isaac_t));
    if (gen == NULL) abort();
    isaac_seed(gen, seed);
    void *prev = pthread_getspecific(g_isaac_key);
    (void)pthread_setspecific(g_isaac_key, gen);
    seeded_ctx_t ctx = { tramp, task_cl, 0u };
    uint64_t eb = 0u;
    uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(seeded_run_tramp, &ctx, &eb, &ef);
    (void)pthread_setspecific(g_isaac_key, prev);
    free(gen);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (failed != 0) flick_err_throw(eb, ef);
    return ctx.out_bits;
}
#endif
