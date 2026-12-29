/*
 * Portable numeric primitives matching docs/backends/numeric-policy.md.
 *
 * Uses zero libc calls (no <stdlib.h>, no <math.h>) so this unit compiles
 * freestanding on both native ELF and wasm32-unknown-unknown targets.
 */
#include "flick_native_ext.h"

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

static double bits_to_f64(uint64_t u) {
    union {
        double d;
        uint64_t u;
    } conv;
    conv.u = u;
    return conv.d;
}

int32_t flick_f64_to_i32_wrap(double x) {
    uint64_t bits = f64_to_bits(x);
    int32_t exp = (int32_t)((bits >> 52u) & UINT64_C(0x7FF)) - 1023;
    if (exp < 0 || exp >= 84) {
        return 0;
    }
    uint64_t mant = (bits & UINT64_C(0x000FFFFFFFFFFFFF)) | UINT64_C(0x0010000000000000);
    uint32_t mag = (exp <= 52)
        ? (uint32_t)(mant >> (uint32_t)(52 - exp))
        : (uint32_t)(mant << (uint32_t)(exp - 52));
    return (bits >> 63u) != 0u ? (int32_t)(0u - mag) : (int32_t)mag;
}

#pragma STDC FP_CONTRACT OFF
double flick_f64_log(double x) {
    const double ln2_hi = 6.93147180369123816490e-01;
    const double ln2_lo = 1.90821492927058770002e-10;
    const double two54 = 1.80143985094819840000e+16;
    const double lg1 = 6.666666666666735130e-01;
    const double lg2 = 3.999999999940941908e-01;
    const double lg3 = 2.857142874366239149e-01;
    const double lg4 = 2.222219843214978396e-01;
    const double lg5 = 1.818357216161805012e-01;
    const double lg6 = 1.531383769920937332e-01;
    const double lg7 = 1.479819860511658591e-01;

    uint64_t bits = f64_to_bits(x);
    int32_t hx = (int32_t)(bits >> 32u);
    uint32_t lx = (uint32_t)bits;
    int32_t k = 0;
    if (hx < 0x00100000) {
        if ((((uint32_t)hx & 0x7fffffffu) | lx) == 0u) {
            return bits_to_f64(UINT64_C(0xFFF0000000000000)); /* -Inf */
        }
        if (hx < 0) {
            return bits_to_f64(UINT64_C(0x7FF8000000000000)); /* NaN */
        }
        k -= 54;
        x = x * two54;
        hx = (int32_t)(f64_to_bits(x) >> 32u);
    }
    if (hx >= 0x7ff00000) {
        return x + x;
    }
    k += (hx >> 20) - 1023;
    hx &= 0x000fffff;
    int32_t i = (hx + 0x95f64) & 0x100000;
    x = bits_to_f64(((uint64_t)(uint32_t)(hx | (i ^ 0x3ff00000)) << 32u)
        | (f64_to_bits(x) & UINT64_C(0xffffffff)));
    k += i >> 20;
    double f = x - 1.0;
    double dk = (double)k;
    if ((0x000fffff & (2 + hx)) < 3) {
        if (f == 0.0) {
            if (k == 0) return 0.0;
            return dk * ln2_hi + dk * ln2_lo;
        }
        double r = (f * f) * (0.5 - 0.33333333333333333 * f);
        if (k == 0) return f - r;
        return dk * ln2_hi - ((r - dk * ln2_lo) - f);
    }
    double s = f / (2.0 + f);
    double z = s * s;
    double w = z * z;
    double t1 = w * (lg2 + w * (lg4 + w * lg6));
    double t2 = z * (lg1 + w * (lg3 + w * (lg5 + w * lg7)));
    double r = t2 + t1;
    if (((hx - 0x6147a) | (0x6b851 - hx)) > 0) {
        double hfsq = (0.5 * f) * f;
        if (k == 0) return f - (hfsq - s * (hfsq + r));
        return dk * ln2_hi - ((hfsq - (s * (hfsq + r) + dk * ln2_lo)) - f);
    }
    if (k == 0) return f - s * (f - r);
    return dk * ln2_hi - ((s * (f - r) - dk * ln2_lo) - f);
}

double flick_f64_round(double x) {
    uint64_t bits = f64_to_bits(x);
    uint64_t abs_bits = bits & UINT64_C(0x7FFFFFFFFFFFFFFF);
    if (abs_bits >= UINT64_C(0x4330000000000000)) {
        return x; /* NaN, Inf, or already integer (|x| >= 2^52) */
    }
    if (abs_bits == 0u) {
        return x; /* preserve +0.0 / -0.0 */
    }
    /* Compute floor(x) via truncation toward zero for |x| < 2^52. */
    int64_t ti = (int64_t)x;
    double fl = (double)ti;
    if (fl > x) fl -= 1.0;
    double res = (x - fl >= 0.5) ? (fl + 1.0) : fl;
    if (res == 0.0 && (bits >> 63u) != 0u) {
        return bits_to_f64(UINT64_C(0x8000000000000000)); /* -0.0 */
    }
    return res;
}

static uint32_t hash_mix32(uint32_t h) {
    uint32_t x = h ^ (h >> 16u);
    x *= 0x85ebca6bu;
    x ^= x >> 13u;
    x *= 0xc2b2ae35u;
    return x ^ (x >> 16u);
}

int32_t flick_hash_f64(double n) {
    if (!f64_is_nan(n) && n >= -2147483648.0 && n <= 2147483647.0) {
        int32_t h = (int32_t)n;
        if ((double)h == n) {
            uint32_t u = (uint32_t)h;
            return (int32_t)((u & 0xbfffffffu) | ((u >> 1u) & 0x40000000u));
        }
    }
    uint64_t bits = f64_is_nan(n) ? UINT64_C(0x7FF8000000000000) : f64_to_bits(n);
    uint32_t hi = (uint32_t)(bits >> 32u);
    uint32_t lo = (uint32_t)bits;
    uint32_t combined = hash_mix32(hi * 0x9e3779b1u + lo * 0x85ebca6bu);
    return (int32_t)((combined & 0xbfffffffu) | ((combined >> 1u) & 0x40000000u));
}
