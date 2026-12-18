#!/usr/bin/env bash
# Package the same library image for either platform, or exercise the ABI locally.
set -euo pipefail

if [[ $# -lt 2 || $# -gt 3 || ! $1 =~ ^(ios|android|both|test)$ ]]; then
  echo "Usage: $0 {ios|android|both|test} PROJECT [AppName]" >&2
  exit 2
fi
project=$(cd "$2" && pwd -P)
name=${3:-FlickMobile}
if [[ ! $name =~ ^[A-Za-z][A-Za-z0-9]*$ ]]; then
  echo "AppName must be an alphanumeric identifier starting with a letter" >&2
  exit 2
fi
slug=$(printf '%s' "$name" | tr '[:upper:]' '[:lower:]')
cd "$(dirname "$0")/../.."
sdk_root="$PWD/vm/mobile"
export FLICK_STD_PATH="$PWD/packages/std"
target=${CARGO_TARGET_DIR:-"$PWD/target"}
out=${MOBILE_OUT:-"$target/mobile/$slug"}
flick=${FLICK_BIN:-"$target/debug/flick"}
mkdir -p "$out"
out=$(cd "$out" && pwd -P)
work=$(mktemp -d "$out/.build.XXXXXXXX")
trap 'rm -r "$work"' EXIT
common=(-std=c99 -Wall -Wextra -Werror -DFLICK_VM_MOBILE -I vm/c/include)
vm=(cargo rustc --locked -p flick-vm-c --lib --features dist-mobile --crate-type staticlib)

manifest() {
  sed -e "s/FLICK_APP_NAME/$name/g" -e "s/FLICK_APP_ID/dev.flick.$slug/g" "$1"
}

compile_image() {
  local dir=$1 dest=$2
  "$flick" build --project "$dir" --target vm --runtime mobile --out-dir "$work/image"
  local files=("$work"/image/*.fvm)
  if [[ ${#files[@]} != 1 || ! -f ${files[0]} ]]; then
    echo "Expected a single Flick library image in $dir" >&2
    exit 1
  fi
  cp "${files[0]}" "$dest"
}

build_ios() {
  local arch=aarch64-apple-ios-sim
  local app="$out/$name.app"
  IPHONEOS_DEPLOYMENT_TARGET=16.0 "${vm[@]}" --target "$arch"
  mkdir -p "$app"
  xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator \
    "${common[@]}" -fobjc-arc "$sdk_root/ios/main.m" "$target/$arch/debug/libflick_vm_c.a" \
    -framework UIKit -framework CoreGraphics -framework Foundation -Wl,-dead_strip -o "$app/FlickMobile"
  manifest "$sdk_root/ios/Info.plist" > "$app/Info.plist"
  cp "$image" "$app/main.fvm"
  cmp "$image" "$app/main.fvm"
  echo "$app"
}

build_android() {
  local arch=aarch64-linux-android
  local sdk=${ANDROID_HOME:?Set ANDROID_HOME to the Android SDK}
  local tools=${ANDROID_BUILD_TOOLS:-"$sdk/build-tools/35.0.0"}
  local jar="$sdk/platforms/android-34/android.jar"
  local cc=${ANDROID_CC:-}
  if [[ -z "$cc" ]]; then
    local host
    case "$(uname -s)" in
      Darwin) host=darwin-x86_64 ;;
      Linux) host=linux-x86_64 ;;
      *) echo "Use a macOS or Linux Android NDK toolchain" >&2; exit 1 ;;
    esac
    local bin="${ANDROID_NDK_HOME:?Set ANDROID_NDK_HOME to the NDK}/toolchains/llvm/prebuilt/$host/bin"
    cc="$bin/aarch64-linux-android24-clang"
    export CC_aarch64_linux_android="$cc" AR_aarch64_linux_android="$bin/llvm-ar"
  fi
  "${vm[@]}" --target "$arch"
  local stage="$work/android"
  local abi=lib/arm64-v8a
  mkdir -p "$stage"/{assets,classes} "$stage/$abi"
  cp "$image" "$stage/assets/main.fvm"
  "$cc" "${common[@]}" -fPIC -shared "$sdk_root/android/jni.c" \
    "$target/$arch/debug/libflick_vm_c.a" -Wl,--exclude-libs,ALL -Wl,--gc-sections \
    -Wl,-z,max-page-size=16384 -Wl,-z,defs -Wl,-soname,libflick_mobile.so \
    -llog -ldl -lm -o "$stage/$abi/libflick_mobile.so"
  javac --release 11 -classpath "$jar" -d "$stage/classes" "$sdk_root/android/MainActivity.java"
  "$tools/d8" --min-api 24 --lib "$jar" --output "$stage" "$stage"/classes/dev/flick/mobile/*.class
  manifest "$sdk_root/android/AndroidManifest.xml" > "$stage/AndroidManifest.xml"
  "$tools/aapt2" link -I "$jar" --manifest "$stage/AndroidManifest.xml" \
    -A "$stage/assets" -o "$stage/base.apk"
  (cd "$stage" && zip -q base.apk classes.dex "$abi/libflick_mobile.so")
  "$tools/zipalign" -f -P 16 4 "$stage/base.apk" "$stage/aligned.apk"
  # This is a local debug identity. Never read or overwrite a developer's signing key.
  local key="$out/$slug-debug.p12"
  if [[ ! -f "$key" ]]; then
    keytool -genkeypair -keystore "$key" -storetype PKCS12 -storepass android \
      -alias flickmobile -keyalg RSA -keysize 2048 -validity 3650 -dname "CN=Flick Mobile Debug"
  fi
  "$tools/apksigner" sign --ks "$key" --ks-pass pass:android --out "$out/$name.apk" "$stage/aligned.apk"
  "$tools/apksigner" verify "$out/$name.apk"
  unzip -p "$out/$name.apk" assets/main.fvm | cmp "$image" -
  echo "$out/$name.apk"
}

image="$out/main.fvm"
compile_image "$project" "$image"
case "$1" in
  ios) build_ios ;;
  android) build_android ;;
  both) build_ios; build_android ;;
  test)
    if [[ -d "$project/test" ]]; then
      "$flick" test --project "$project" --target vm --runtime mobile --forbid-only
    fi
    compile_image "$sdk_root/tests/probe" "$work/probe.fvm"
    compile_image "$sdk_root/tests/impure" "$work/impure.fvm"
    "${vm[@]}"
    cc "${common[@]}" "$sdk_root/tests/host.c" "$target/debug/libflick_vm_c.a" \
      -lpthread -ldl -lm -o "$work/host"
    "$work/host" "$image" "$work/probe.fvm" "$work/impure.fvm"
    ;;
esac
