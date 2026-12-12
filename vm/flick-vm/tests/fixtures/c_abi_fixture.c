#define _POSIX_C_SOURCE 200809L
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int32_t g_noop_calls = 0;

void c_noop(void) {
    g_noop_calls += 1;
}

int32_t c_noop_count(void) {
    return g_noop_calls;
}

bool c_not_bool(bool b) {
    return !b;
}

int8_t c_add_i8(int8_t a, int8_t b) {
    return (int8_t)(a + b);
}

uint8_t c_add_u8(uint8_t a, uint8_t b) {
    return (uint8_t)(a + b);
}

int16_t c_add_i16(int16_t a, int16_t b) {
    return (int16_t)(a + b);
}

uint16_t c_add_u16(uint16_t a, uint16_t b) {
    return (uint16_t)(a + b);
}

int32_t c_add_i32(int32_t a, int32_t b) {
    return a + b;
}

uint32_t c_add_u32(uint32_t a, uint32_t b) {
    return a + b;
}

int64_t c_add_i64(int64_t a, int64_t b) {
    return a + b;
}

uint64_t c_add_u64(uint64_t a, uint64_t b) {
    return a + b;
}

float c_mul_f32(float a, float b) {
    return a * b;
}

double c_fma_f64(double a, double b, double c) {
    return a * b + c;
}

int32_t c_utf8_byte_len(const char *s) {
    if (s == NULL) {
        return -1;
    }
    return (int32_t)strlen(s);
}

const char *c_greeting(bool present) {
    return present ? "hello from C" : NULL;
}

int32_t c_opt_str_len(const char *s) {
    if (s == NULL) {
        return -1;
    }
    return (int32_t)strlen(s);
}

int32_t c_sum_bytes(const uint8_t *buf, int32_t len) {
    int32_t acc = 0;
    for (int32_t i = 0; i < len; i++) {
        acc += (int32_t)buf[i];
    }
    return acc;
}

static int32_t g_ptr_slots[4] = {10, 20, 30, 40};

void *c_ptr_slot_addr(int32_t idx) {
    if (idx < 0 || idx >= 4) {
        return NULL;
    }
    return &g_ptr_slots[idx];
}

void c_ptr_write(void *p, int32_t v) {
    if (p != NULL) {
        *(int32_t *)p = v;
    }
}

int32_t c_ptr_read(const void *p) {
    if (p == NULL) {
        return -999;
    }
    return *(const int32_t *)p;
}

struct Vec2 {
    double x;
    double y;
};

struct Vec2 c_vec2_scale(struct Vec2 v, double k) {
    struct Vec2 out;
    out.x = v.x * k;
    out.y = v.y * k;
    return out;
}

double c_vec2_dot(struct Vec2 a, struct Vec2 b) {
    return a.x * b.x + a.y * b.y;
}

struct Padded {
    int8_t tag;
    int64_t big;
    float half;
    double precise;
    bool flag;
};

struct Padded c_padded_roundtrip(struct Padded p) {
    struct Padded out;
    out.tag = (int8_t)(p.tag + 1);
    out.big = p.big + 100;
    out.half = p.half * 2.0f;
    out.precise = p.precise + 0.5;
    out.flag = !p.flag;
    return out;
}

int64_t c_padded_check(struct Padded p) {
    int64_t flag_val = p.flag ? 1000 : 0;
    return (int64_t)p.tag + p.big + (int64_t)(p.half * 10.0f) + (int64_t)(p.precise * 100.0) + flag_val;
}

struct NonAlpha {
    int32_t z_first;
    double a_second;
    int8_t m_third;
};

struct NonAlpha c_non_alpha_make(int32_t z, double a, int8_t m) {
    struct NonAlpha out;
    out.z_first = z;
    out.a_second = a;
    out.m_third = m;
    return out;
}

double c_non_alpha_score(struct NonAlpha s) {
    return (double)s.z_first * 10.0 + s.a_second + (double)s.m_third;
}

typedef struct BoxedCounter {
    uint32_t magic;
    int32_t value;
} BoxedCounter;

#define COUNTER_MAGIC_LIVE 0xC0DEC0DEu
#define COUNTER_MAGIC_DEAD 0xDEADDEADu

static int32_t g_live_handles = 0;
static int32_t g_finalizer_runs = 0;
static int32_t g_owned_consumes = 0;
static int32_t g_bad_frees = 0;

void c_counter_reset_stats(void) {
    g_live_handles = 0;
    g_finalizer_runs = 0;
    g_owned_consumes = 0;
    g_bad_frees = 0;
}

int32_t c_counter_live_count(void) {
    return g_live_handles;
}

int32_t c_counter_finalizer_runs(void) {
    return g_finalizer_runs;
}

int32_t c_counter_owned_consumes(void) {
    return g_owned_consumes;
}

int32_t c_counter_bad_frees(void) {
    return g_bad_frees;
}

BoxedCounter *c_counter_new(int32_t init) {
    BoxedCounter *c = (BoxedCounter *)malloc(sizeof(BoxedCounter));
    if (c == NULL) {
        return NULL;
    }
    c->magic = COUNTER_MAGIC_LIVE;
    c->value = init;
    g_live_handles += 1;
    return c;
}

int32_t c_counter_add(BoxedCounter *c, int32_t delta) {
    if (c == NULL || c->magic != COUNTER_MAGIC_LIVE) {
        g_bad_frees += 1;
        return -1;
    }
    c->value += delta;
    return c->value;
}

int32_t c_counter_get(const BoxedCounter *c) {
    if (c == NULL || c->magic != COUNTER_MAGIC_LIVE) {
        g_bad_frees += 1;
        return -1;
    }
    return c->value;
}

void c_counter_free(void *p) {
    if (p == NULL) {
        return;
    }
    BoxedCounter *c = (BoxedCounter *)p;
    if (c->magic != COUNTER_MAGIC_LIVE) {
        g_bad_frees += 1;
        return;
    }
    c->magic = COUNTER_MAGIC_DEAD;
    g_live_handles -= 1;
    g_finalizer_runs += 1;
    free(c);
}

int32_t c_counter_consume_owned(BoxedCounter *c) {
    if (c == NULL || c->magic != COUNTER_MAGIC_LIVE) {
        g_bad_frees += 1;
        return -1;
    }
    int32_t v = c->value;
    c->magic = COUNTER_MAGIC_DEAD;
    g_live_handles -= 1;
    g_owned_consumes += 1;
    free(c);
    return v;
}

int32_t c_fold_range(
    int32_t start,
    int32_t count,
    int32_t init,
    int32_t (*step)(int32_t, int32_t)
) {
    int32_t acc = init;
    for (int32_t i = 0; i < count; i++) {
        acc = step(acc, start + i);
    }
    return acc;
}

struct Vec2 c_map_vec2_cb(struct Vec2 v, struct Vec2 (*f)(struct Vec2)) {
    return f(v);
}

int32_t c_invoke_thunk_twice(int32_t (*thunk)(void)) {
    int32_t a = thunk();
    int32_t b = thunk();
    return a + b;
}

struct PthreadCbCtx {
    int32_t (*cb)(int32_t);
    int32_t arg;
    int32_t out;
};

static void *pthread_cb_entry(void *raw) {
    struct PthreadCbCtx *ctx = (struct PthreadCbCtx *)raw;
    ctx->out = ctx->cb(ctx->arg);
    return NULL;
}

int32_t c_call_on_pthread(int32_t (*cb)(int32_t), int32_t arg) {
    struct PthreadCbCtx ctx;
    ctx.cb = cb;
    ctx.arg = arg;
    ctx.out = -777;
    pthread_t th;
    if (pthread_create(&th, NULL, pthread_cb_entry, &ctx) != 0) {
        return -888;
    }
    (void)pthread_join(th, NULL);
    return ctx.out;
}
