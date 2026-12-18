#include <jni.h>
#include "flick_vm.h"

JNIEXPORT jlong JNICALL Java_dev_flick_mobile_MainActivity_create(
    JNIEnv *env, jclass type, jbyteArray image
) {
    (void)type;
    jsize length = (*env)->GetArrayLength(env, image);
    jbyte *data = (*env)->GetByteArrayElements(env, image, NULL);
    if (!data) return 0;
    flick_mobile_t *game = flick_mobile_new((const uint8_t *)data, (size_t)length);
    (*env)->ReleaseByteArrayElements(env, image, data, JNI_ABORT);
    return (jlong)(intptr_t)game;
}

JNIEXPORT void JNICALL Java_dev_flick_mobile_MainActivity_destroy(
    JNIEnv *env, jclass type, jlong handle
) {
    (void)env;
    (void)type;
    flick_mobile_free((flick_mobile_t *)(intptr_t)handle);
}

JNIEXPORT jint JNICALL Java_dev_flick_mobile_MainActivity_pointer(
    JNIEnv *env, jclass type, jlong handle, jint phase, jint x, jint y
) {
    (void)env;
    (void)type;
    return flick_mobile_pointer((flick_mobile_t *)(intptr_t)handle, phase, x, y);
}

JNIEXPORT jbyteArray JNICALL Java_dev_flick_mobile_MainActivity_frame(
    JNIEnv *env, jclass type, jlong handle
) {
    (void)type;
    size_t length = 0;
    const uint8_t *bytes = flick_mobile_frame((const flick_mobile_t *)(intptr_t)handle, &length);
    if (!bytes || length > INT32_MAX) return NULL;
    jbyteArray result = (*env)->NewByteArray(env, (jsize)length);
    if (result) (*env)->SetByteArrayRegion(env, result, 0, (jsize)length, (const jbyte *)bytes);
    return result;
}
