#ifndef FLICK_UI_H
#define FLICK_UI_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Available in libflick_vm_c built with dist-mobile. All operations on a
 * handle, including destruction, run serially on its creating thread. */
typedef struct flick_ui flick_ui_t;
#define FLICK_UI_ABI_VERSION 1u
uint32_t flick_ui_abi_version(void);

/* Borrow the library image and NUL-terminated UTF-8 module for this call.
 * The module must export pure init : Unit -> Model, dispatch : Model ->
 * String -> Model and snapshot : Model -> String (JSON). Returns NULL on
 * invalid input, ABI mismatch, load, contract or initial render failure. */
flick_ui_t *flick_ui_new(const uint8_t *image, size_t length, const char *module, uint32_t abi);

/* Borrow a nonempty UTF-8 message for this call. False on invalid input,
 * closed handle, dispatch or render failure. Only complete updates commit. */
bool flick_ui_send(flick_ui_t *ui, const uint8_t *message, size_t length);

/* Borrow read-only UTF-8 JSON until the next send, close or free. Copy
 * exactly *length bytes (no terminator). NULL on error or after close,
 * setting *length to zero when the output pointer is supplied. */
const uint8_t *flick_ui_snapshot(const flick_ui_t *ui, size_t *length);

/* Release the VM and snapshot. True only on the first successful close. */
bool flick_ui_close(flick_ui_t *ui);

/* Release the handle exactly once, closing it if needed. NULL is allowed. */
void flick_ui_free(flick_ui_t *ui);

#ifdef __cplusplus
}
#endif
#endif
