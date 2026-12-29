/*
 * Exact millisecond / nanosecond / infinite `Duration` runtime for `flick/native`.
 * Freestanding-safe on both native ELF and wasm32.
 */
#ifndef FLICK_NATIVE_DURATION_H
#define FLICK_NATIVE_DURATION_H

#include "flick_native.h"
#include "flick_native_bigint.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct flick_duration flick_duration_t;

flick_duration_t *flick_dur_zero(void);
flick_duration_t *flick_dur_infinity(void);
flick_duration_t *flick_dur_from_millis_unchecked(double ms);
/* Checked constructors return NULL and write UTF-16 error message to `*err_out` on failure. */
flick_duration_t *flick_dur_from_unit(double n, double millis_per, const char *unit, flick_utf16_t **err_out);
flick_duration_t *flick_dur_from_nanos(const flick_bigint_t *ns, flick_utf16_t **err_out);
flick_duration_t *flick_dur_from_micros(const flick_bigint_t *us, flick_utf16_t **err_out);
flick_duration_t *flick_dur_from_input(const flick_utf16_t *text, flick_utf16_t **err_out);

double flick_dur_to_millis_f64(const flick_duration_t *d);
int32_t flick_dur_tag(const flick_duration_t *d);
double flick_dur_raw_millis(const flick_duration_t *d);
flick_bigint_t *flick_dur_raw_nanos(const flick_duration_t *d);
int32_t flick_dur_is_finite(const flick_duration_t *d);
int32_t flick_dur_is_zero(const flick_duration_t *d);
int32_t flick_dur_is_positive(const flick_duration_t *d);
int32_t flick_dur_to_millis_opt(const flick_duration_t *d, double *out);
flick_bigint_t *flick_dur_to_nanos_opt(const flick_duration_t *d);
int32_t flick_dur_to_hr_time(const flick_duration_t *d, double *sec_out, double *ns_out);
void flick_dur_parts(const flick_duration_t *d, int32_t out6[6]);

flick_duration_t *flick_dur_add(const flick_duration_t *a, const flick_duration_t *b);
flick_duration_t *flick_dur_sub(const flick_duration_t *self, const flick_duration_t *that, flick_utf16_t **err_out);
flick_duration_t *flick_dur_times(const flick_duration_t *self, double k, flick_utf16_t **err_out);
flick_duration_t *flick_dur_divide(const flick_duration_t *self, double by, flick_utf16_t **err_out);
int32_t flick_dur_cmp(const flick_duration_t *a, const flick_duration_t *b);
flick_utf16_t *flick_dur_format(const flick_duration_t *d);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_DURATION_H */
