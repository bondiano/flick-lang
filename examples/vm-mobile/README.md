# Starloom

Start on a star and drag along the lines to visit every star exactly once.
The bright line follows your finger. Lift to pause, then drag from the last
lit star to continue. You can also tap the stars one by one.

Undo backs up one star, including during a path drawn in a single stroke.
Restart clears the current constellation. Finish all four constellations
to unlock Play again. Activate the buttons with a tap.

[Game.Starloom](src/Game/Starloom.fl) defines the levels, hit testing, rules,
undo history and drawing commands. The [game tests](test/Game/StarloomTest.fl)
play all four levels with taps and drags. Both use only Flick.
The [mobile host](../../vm/mobile/README.md)
provides the VM, touch input, rendering and packaging for both platforms.

## Run from the repository root

With Rust, a C99 compiler and `just`, run `just vm-mobile test` to check the
game and the mobile host without either mobile SDK. To build both apps with
one bytecode image, install the [platform toolchains](../../vm/mobile/README.md#toolchains)
and run `just vm-mobile`. The output is in `target/mobile/starloom/`.

For a booted iPhone simulator on Apple Silicon, build and launch with

```sh
just vm-mobile ios
xcrun simctl install booted target/mobile/starloom/Starloom.app
xcrun simctl launch booted dev.flick.starloom
```

For an ARM64 Android emulator or device, use

```sh
just vm-mobile android
"$ANDROID_HOME/platform-tools/adb" install -r target/mobile/starloom/Starloom.apk
"$ANDROID_HOME/platform-tools/adb" shell am start -n dev.flick.starloom/dev.flick.mobile.MainActivity
```

The game uses a 360 × 720 portrait board. Progress lasts
until the host recreates the game.
