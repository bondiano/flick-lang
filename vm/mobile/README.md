# Flick mobile host

The iOS and Android hosts load the same `main.fvm` library. To write a game,
add a path dependency on this directory in a Flick library project and export
four pure functions from one module. See the [small counter](tests/probe/src/Counter.fl)
and [Starloom](../../examples/vm-mobile/src/Game/Starloom.fl) for complete examples.

## Flick API

Start with the [example manifest](../../examples/vm-mobile/flick.toml). Adjust
the path to `vm/mobile` relative to the project's `flick.toml`. Import
[`Vm.Touch`](src/Vm/Touch.fl) and [`Vm.Canvas`](src/Vm/Canvas.fl).
Exactly one module in the library should expose all four functions.

```flick
viewport : Unit -> (Int, Int)
init : Unit -> Model
update : Touch -> Model -> Model
view : Model -> List Command
```

Use plain data for the model, such as a record of integers and lists.
For custom variants, expose the constructors so the VM can pass them back
to Flick. Functions cannot be stored in this model.

The host calls `viewport ()` once for a positive logical width and height,
then renders `view (init ())`. Both platforms scale the viewport uniformly
to fit and center it. Coordinates are measured from the top left.
Commands are painted in list order. Use `ink alpha rgb` for ARGB colors.

### Single-finger input

The host passes events from `Vm.Touch` to `update` in logical viewport units.

- A press that stays within eight units of its origin produces `Tap x y`
  on release. No event is sent on the initial press.
- At eight units of movement the host sends `DragStart x y` at the original
  press, then `DragMove x y` at the current position. It skips duplicate
  moves. Release sends `DragEnd x y` at the final position, even when the
  first movement was detected on release and there were no moves.
- Leaving the viewport, a second finger, a resize or an interruption
  cancels an active drag with `DragCancel`. It discards a pending tap.
  A drag never also produces a tap.

Process the segment from the previous point to each move or release when
targets can fall between samples. Starloom checks each crossed star in
travel order and keeps confirmed visits after a cancellation.

Old tap-only images ignore drags. When recompiling a tap-only game, match
`Tap x y` in `update` and use `| _ -> model` for the other events.

The VM renders once per input sample that produces events, including the
first pair of drag events. It caches the frame between updates. If an update or render
fails, the previous model and frame stay together. The model lives for the
lifetime of the view. There is no timer, multitouch or automatic persistence.

## Build and test

From the repository root, use `just vm-mobile PLATFORM PROJECT NAME`.
The defaults are `both`, `examples/vm-mobile` and `Starloom`. The name starts
with an ASCII letter and contains only letters and digits.

```sh
just vm-mobile test vm/mobile/tests/probe Counter
just vm-mobile both vm/mobile/tests/probe Counter
```

The first command runs project tests when present, then checks the C API
with the selected project and a separate counter session. It needs Rust
and a C99 compiler. The second builds `target/mobile/counter/Counter.app`
and `Counter.apk`, and compares both embedded images with `main.fvm`.
Use `ios` or `android` for just one platform. The package ID is
`dev.flick.<lowercase name>`. See [Starloom](../../examples/vm-mobile/README.md)
for install and launch commands.

With the CLI already built, run `vm/mobile/build.sh PLATFORM PROJECT NAME`
directly. It uses `target/debug/flick` and writes to `target/mobile/<lowercase name>`.
Both paths honor `CARGO_TARGET_DIR`. Override them with `FLICK_BIN` or
`MOBILE_OUT` respectively.

## Toolchains

- **iOS Simulator** requires an Apple Silicon Mac, Xcode, the Rust target
  `aarch64-apple-ios-sim` and an iOS 16 or newer simulator. The script
  builds an ARM64 simulator app without device signing.
- **Android** requires macOS or Linux, the Rust target `aarch64-linux-android`,
  JDK 17+, `zip`, `unzip`, Android SDK Platform 34, Build Tools 35.0.0,
  Platform Tools and the Android NDK. Set `ANDROID_HOME` and `ANDROID_NDK_HOME`.
  To select another compatible Build Tools directory set `ANDROID_BUILD_TOOLS`.
  The debug APK targets ARM64 devices and emulators running Android 7.0 or
  newer. Keep the local debug key in the output directory for later installs.

## Native integration

[The Rust host](../flick-vm/src/embed/mobile.rs) runs the library on the
embedded VM with the mobile service set. Build `flick-vm-c` with the
`dist-mobile` feature and define `FLICK_VM_MOBILE` before including
[`flick_vm.h`](../c/include/flick_vm.h). On the UI thread, create one
`flick_mobile_new` handle from the bundled bytes. Send down, move, up and
cancel samples with `flick_mobile_pointer`. The `FLICK_MOBILE_IDLE` result
keeps the existing frame valid. Otherwise borrow it again with
`flick_mobile_frame`. Only `FLICK_MOBILE_TAPPED` requests tap feedback.
The direct `flick_mobile_tap` API remains available for discrete input.
Destroy the handle with `flick_mobile_free`. The header documents the frame format.

[iOS](ios/main.m) draws the borrowed frame with Core Graphics.
[Android](android/MainActivity.java) reads one byte array per frame through
[JNI](android/jni.c) and draws it with Canvas. Neither shell needs to know
the module name, the model type or the game rules.

## Declarative UI hosts

Native controls can use the same mobile runtime through
[`flick_ui.h`](../c/include/flick_ui.h). Build the archive with
`cargo rustc --locked -p flick-vm-c --lib --features dist-mobile --crate-type staticlib`.
Add `--target <Rust target>` for a device or simulator. The default debug
archive is `target/debug/libflick_vm_c.a`, or
`target/<Rust target>/debug/libflick_vm_c.a` when cross-compiling.

Compile a Flick library with `flick build --target vm --runtime mobile`.
The named module must expose three pure functions with one shared,
data-only model type.

```flick
init : Unit -> Model
dispatch : Model -> String -> Model
snapshot : Model -> String
```

On the creating UI thread, call `flick_ui_new` with the image, module name
and `FLICK_UI_ABI_VERSION` (1). A null result means the ABI, image, module
contract or initial render was invalid. The host can release the image
immediately. Send nonempty UTF-8 events with `flick_ui_send`. A failed
dispatch or invalid JSON snapshot leaves the previous model and snapshot
intact. The application defines the event vocabulary and JSON schema.

Copy the exact byte count returned by `flick_ui_snapshot` before the next
send, close or free. Repeated reads reuse the committed UTF-8 JSON.
`flick_ui_close` releases the VM, returns true only once and rejects late
events. Once callbacks have stopped, call `flick_ui_free` exactly once
even for a closed handle. Free also closes an open session.
