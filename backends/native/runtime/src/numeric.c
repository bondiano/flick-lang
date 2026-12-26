/*
 * Portable numeric primitives matching docs/backends/numeric-policy.md.
 *
 * Uses zero libc calls (no <stdlib.h>, no <math.h>) so this unit compiles
 * freestanding on both native ELF and wasm32-unknown-unknown targets.
 */
#include "flick_native.h"

static uint32_t f32_to_bits(float x) {
    union {
        float f;
        uint32_t u;
    } conv;
    conv.f = x;
    return conv.u;
}

static uint64_t f64_to_bits(double x) {
    union {
        double d;
        uint64_t u;
    } conv;
    conv.d = x;
    return conv.u;
}

static bool f32_is_nan(float x) {
    uint32_t bits = f32_to_bits(x);
    return ((bits & 0x7F800000u) == 0x7F800000u) && ((bits & 0x007FFFFFu) != 0u);
}

static bool f64_is_nan(double x) {
    uint64_t bits = f64_to_bits(x);
    return ((bits & UINT64_C(0x7FF0000000000000)) == UINT64_C(0x7FF0000000000000))
        && ((bits & UINT64_C(0x000FFFFFFFFFFFFF)) != 0u);
}

int32_t flick_i32_add(int32_t a, int32_t b) {
    uint32_t ua = (uint32_t)a;
    uint32_t ub = (uint32_t)b;
    return (int32_t)(ua + ub);
}

int32_t flick_i32_sub(int32_t a, int32_t b) {
    uint32_t ua = (uint32_t)a;
    uint32_t ub = (uint32_t)b;
    return (int32_t)(ua - ub);
}

int32_t flick_i32_mul(int32_t a, int32_t b) {
    uint32_t ua = (uint32_t)a;
    uint32_t ub = (uint32_t)b;
    return (int32_t)(ua * ub);
}

int32_t flick_i32_div(int32_t a, int32_t b) {
    if (b == 0) {
        return 0;
    }
    if (a == INT32_MIN && b == -1) {
        return INT32_MIN;
    }
    return a / b;
}

int32_t flick_i32_rem(int32_t a, int32_t b) {
    if (b == 0) {
        return 0;
    }
    if (a == INT32_MIN && b == -1) {
        return 0;
    }
    return a % b;
}

int32_t flick_i32_shl(int32_t a, int32_t shift) {
    uint32_t mask = (uint32_t)shift & 31u;
    return (int32_t)((uint32_t)a << mask);
}

int32_t flick_i32_shr(int32_t a, int32_t shift) {
    uint32_t mask = (uint32_t)shift & 31u;
    if (mask == 0u) {
        return a;
    }
    uint32_t ua = (uint32_t)a;
    if (a >= 0) {
        return (int32_t)(ua >> mask);
    }
    uint32_t fill = ~((uint32_t)0xFFFFFFFFu >> mask);
    return (int32_t)((ua >> mask) | fill);
}

int32_t flick_i32_shr_u(int32_t a, int32_t shift) {
    uint32_t mask = (uint32_t)shift & 31u;
    return (int32_t)((uint32_t)a >> mask);
}

flick_error_t flick_i32_checked_add(int32_t a, int32_t b, int32_t *out) {
    int64_t wide = (int64_t)a + (int64_t)b;
    if (wide < (int64_t)INT32_MIN || wide > (int64_t)INT32_MAX) {
        return flick_error_make(FLICK_ERR_ARITHMETIC, 1, "integer overflow");
    }
    if (out != NULL) {
        *out = (int32_t)wide;
    }
    return flick_error_ok();
}

flick_error_t flick_i32_checked_div(int32_t a, int32_t b, int32_t *out) {
    if (b == 0) {
        return flick_error_make(FLICK_ERR_ARITHMETIC, 2, "division by zero");
    }
    if (a == INT32_MIN && b == -1) {
        return flick_error_make(FLICK_ERR_ARITHMETIC, 3, "division overflow");
    }
    if (out != NULL) {
        *out = a / b;
    }
    return flick_error_ok();
}

flick_error_t flick_i32_unsafe_div(int32_t a, int32_t b, int32_t *out) {
    if (b == 0) {
        return flick_error_make(FLICK_ERR_DIE, 2, "unsafe division by zero");
    }
    if (out != NULL) {
        *out = (a == INT32_MIN && b == -1) ? INT32_MIN : (a / b);
    }
    return flick_error_ok();
}

flick_error_t flick_i32_unsafe_rem(int32_t a, int32_t b, int32_t *out) {
    if (b == 0) {
        return flick_error_make(FLICK_ERR_DIE, 2, "unsafe remainder by zero");
    }
    if (out != NULL) {
        *out = (a == INT32_MIN && b == -1) ? 0 : (a % b);
    }
    return flick_error_ok();
}

int64_t flick_i64_add(int64_t a, int64_t b) {
    return (int64_t)((uint64_t)a + (uint64_t)b);
}

int64_t flick_i64_sub(int64_t a, int64_t b) {
    return (int64_t)((uint64_t)a - (uint64_t)b);
}

int64_t flick_i64_mul(int64_t a, int64_t b) {
    return (int64_t)((uint64_t)a * (uint64_t)b);
}

int64_t flick_i64_div(int64_t a, int64_t b) {
    if (b == 0) {
        return 0;
    }
    if (a == INT64_MIN && b == -1) {
        return INT64_MIN;
    }
    return a / b;
}

int64_t flick_i64_rem(int64_t a, int64_t b) {
    if (b == 0) {
        return 0;
    }
    if (a == INT64_MIN && b == -1) {
        return 0;
    }
    return a % b;
}

uint32_t flick_u32_div(uint32_t a, uint32_t b) {
    return b == 0u ? 0u : a / b;
}

uint32_t flick_u32_rem(uint32_t a, uint32_t b) {
    return b == 0u ? 0u : a % b;
}

uint64_t flick_u64_div(uint64_t a, uint64_t b) {
    return b == 0u ? 0u : a / b;
}

uint64_t flick_u64_rem(uint64_t a, uint64_t b) {
    return b == 0u ? 0u : a % b;
}

bool flick_f32_same_value_zero(float a, float b) {
    if (f32_is_nan(a) && f32_is_nan(b)) {
        return true;
    }
    return a == b;
}

int32_t flick_f32_compare_total(float a, float b) {
    bool a_nan = f32_is_nan(a);
    bool b_nan = f32_is_nan(b);
    if (a_nan && b_nan) {
        return 0;
    }
    if (a_nan) {
        return 1;
    }
    if (b_nan) {
        return -1;
    }
    if (a < b) {
        return -1;
    }
    if (a > b) {
        return 1;
    }
    return 0;
}

bool flick_f64_same_value_zero(double a, double b) {
    if (f64_is_nan(a) && f64_is_nan(b)) {
        return true;
    }
    return a == b;
}

int32_t flick_f64_compare_total(double a, double b) {
    bool a_nan = f64_is_nan(a);
    bool b_nan = f64_is_nan(b);
    if (a_nan && b_nan) {
        return 0;
    }
    if (a_nan) {
        return 1;
    }
    if (b_nan) {
        return -1;
    }
    if (a < b) {
        return -1;
    }
    if (a > b) {
        return 1;
    }
    return 0;
}
