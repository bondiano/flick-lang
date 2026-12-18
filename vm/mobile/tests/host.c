// Load the selected application and a second, unrelated Flick module through
// the same ABI. Only the probe's output is known to this test.
#include "flick_vm.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static flick_mobile_t *load(const char *path) {
    FILE *file = fopen(path, "rb");
    assert(file && fseek(file, 0, SEEK_END) == 0);
    long size = ftell(file);
    assert(size > 0);
    rewind(file);
    uint8_t *bytes = malloc((size_t)size);
    assert(bytes && fread(bytes, 1, (size_t)size, file) == (size_t)size);
    fclose(file);
    flick_mobile_t *game = flick_mobile_new(bytes, (size_t)size);
    free(bytes);
    return game;
}

static uint32_t word(const uint8_t *p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void check_counter(flick_mobile_t *game, const char *score) {
    size_t length = 0;
    const uint8_t *frame = flick_mobile_frame(game, &length);
    assert(frame && length >= 8 && word(frame) == 240 && word(frame + 4) == 400);
    const uint32_t ops[] = {5, 4, 0, 1, 2, 3, 6, 4};
    size_t offset = 8;
    for (size_t i = 0; i < sizeof(ops) / sizeof(*ops); i++) {
        assert(length - offset >= 32);
        const uint8_t *command = frame + offset;
        assert(word(command) == ops[i]);
        size_t bytes = word(command + 28);
        offset += 32;
        assert(bytes <= length - offset);
        const char *expected = i == 1 ? "★" : i == 7 ? score : "";
        assert(bytes == strlen(expected) && memcmp(frame + offset, expected, bytes) == 0);
        offset += bytes;
    }
    assert(offset == length);
}

static void check_pointer(flick_mobile_t *app) {
    // Nothing crosses the threshold. Only the release becomes a tap.
    assert(flick_mobile_pointer(app, FLICK_MOBILE_DOWN, 14, 29) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_MOVE, 15, 30) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_UP, 16, 29) == FLICK_MOBILE_TAPPED);
    check_counter(app, "Tap 91");

    // DragStart uses the original press, then the current sample is delivered.
    assert(flick_mobile_pointer(app, FLICK_MOBILE_DOWN, 10, 20) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_MOVE, 31, 40) == FLICK_MOBILE_CHANGED);
    check_counter(app, "Move 101");
    assert(flick_mobile_pointer(app, FLICK_MOBILE_MOVE, 31, 40) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_MOVE, 41, 50) == FLICK_MOBILE_CHANGED);
    check_counter(app, "Move 192");
    assert(flick_mobile_pointer(app, FLICK_MOBILE_UP, 51, 60) == FLICK_MOBILE_CHANGED);
    check_counter(app, "End 303");
    assert(flick_mobile_pointer(app, FLICK_MOBILE_UP, 51, 60) == FLICK_MOBILE_IDLE);

    // A quick swipe may have no intermediate move. Its release is not a tap.
    assert(flick_mobile_pointer(app, FLICK_MOBILE_DOWN, 2, 3) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_UP, 23, 24) == FLICK_MOBILE_CHANGED);
    check_counter(app, "End 52");

    assert(flick_mobile_pointer(app, FLICK_MOBILE_DOWN, 20, 20) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_CANCEL, 0, 0) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_UP, 21, 21) == FLICK_MOBILE_IDLE);
    check_counter(app, "End 52");
    assert(flick_mobile_pointer(app, FLICK_MOBILE_DOWN, 20, 20) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_MOVE, 10, 10) == FLICK_MOBILE_CHANGED);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_MOVE, 240, 2) == FLICK_MOBILE_CHANGED);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_UP, 20, 20) == FLICK_MOBILE_IDLE);
    check_counter(app, "Cancel 60");
    assert(flick_mobile_pointer(app, FLICK_MOBILE_DOWN, 9, 8) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_MOVE, 30, 30) == FLICK_MOBILE_CHANGED);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_CANCEL, 0, 0) == FLICK_MOBILE_CHANGED);
    check_counter(app, "Cancel 77");
    assert(flick_mobile_pointer(app, FLICK_MOBILE_DOWN, -1, 0) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_UP, 1, 0) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, 99, 1, 0) == FLICK_MOBILE_ERROR);
    // Crossing the threshold consumes the tap, even if the finger comes back.
    assert(flick_mobile_pointer(app, FLICK_MOBILE_DOWN, 3, 5) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_MOVE, 10, 5) == FLICK_MOBILE_IDLE);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_MOVE, 11, 5) == FLICK_MOBILE_CHANGED);
    assert(flick_mobile_pointer(app, FLICK_MOBILE_UP, 3, 5) == FLICK_MOBILE_CHANGED);
    check_counter(app, "End 32");
}

int main(int argc, char **argv) {
    assert(argc == 4);
    size_t length = 123;
    assert(!flick_mobile_new(NULL, 0));
    assert(!flick_mobile_frame(NULL, &length) && length == 0);
    assert(!flick_mobile_tap(NULL, 10, 10));
    assert(flick_mobile_pointer(NULL, FLICK_MOBILE_DOWN, 10, 10) == FLICK_MOBILE_ERROR);
    flick_mobile_free(NULL);

    // Reject the effectful update during load, before creating any live handle.
    assert(!load(argv[3]));
    assert(flick_vm_global_live_handles() == 0);
    flick_mobile_t *game = load(argv[1]);
    assert(game);
    const uint8_t *frame = flick_mobile_frame(game, &length);
    assert(frame && length >= 8 && word(frame) && word(frame + 4));
    assert(!flick_mobile_frame(game, NULL));
    assert(flick_mobile_tap(game, 0, 0));
    frame = flick_mobile_frame(game, &length);
    assert(frame && length >= 8);

    flick_mobile_t *probe = load(argv[2]);
    assert(probe);
    assert(flick_vm_global_live_handles() == 2);
    assert(flick_mobile_tap(probe, 240, 1) && flick_mobile_tap(probe, -1, 0));
    check_counter(probe, "Tap 0");
    // The rejected drawing command must roll back both the frame and model.
    assert(!flick_mobile_tap(probe, 1, 0));
    check_counter(probe, "Tap 0");
    assert(flick_mobile_tap(probe, 14, 29));
    check_counter(probe, "Tap 43");
    assert(flick_mobile_tap(probe, 1, 2));
    check_counter(probe, "Tap 46");
    check_pointer(probe);
    assert(frame == flick_mobile_frame(game, &length));
    flick_mobile_free(probe);
    flick_mobile_free(game);
    assert(flick_vm_global_live_handles() == 0);
    puts("dist-mobile: independent images, cached frames, taps, drags, cancellation, UTF-8, zero live handles");
}
