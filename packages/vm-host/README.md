# Native VM host

The `vm-host` package provides `Vm.Host` layers, `Vm.Sqlite`, and the native
graphics, window and input modules. Select `target = "vm"` and
`environment = "vm/native"` in the project's `[build]` section. See the
[window example](../../examples/vm-window/flick.toml) for the dependencies.

## Run the window example

From a checkout with the native window feature and a graphical session, run

```sh
cargo run -p flick -- run --project examples/vm-window --runtime client
```

Space switches between blue and orange once per press. Escape or the window's
close button exits. The [Flick source](../../examples/vm-window/src/App/Main.fl)
also handles resize, redraw and input queue overflow.

## Device and frame lifetimes

Open a device with `Graphics.open_device Graphics.defaults` inside a `scope`.
This requires the `graphics` capability. The adapter opens asynchronously.
`Graphics.info` returns the adapter, backend, enabled features and device
limits. `Graphics.queue` borrows the device's queue. These operations work
without a window. The buffer, texture, pipeline and command types describe
future operations. Only frame clears are currently available for drawing.

Open the window in the same scope using
`Window.open_window device Window.defaults`. This also requires `window`.
The scope closes the window before releasing the device. Draw a frame with

```flick
Window.with_frame window (fun frame ->
  Graphics.clear frame { r = 0.02; g = 0.14; b = 0.84; a = 1.0 }
  Window.Present
)
```

Return `Window.Discard` to skip presentation. Presenting an empty frame raises
`Invalid`. If you clear a frame more than once, the last color wins. A failure
or cancellation releases the frame automatically. The callback cannot save
the frame for later. A `GraphicsError` carries a typed reason and a message.
The example skips a timed-out or outdated frame and waits for the next redraw.

## Input

The `input` capability allows `Input.poll` and `Input.next` on an open
window. The former returns `None` if no event is ready. The latter waits
cooperatively. `Input.KeyDown` includes the physical key name and a repeat
flag. Window configuration sets `queue_capacity` from 1 to 4096 (default 256).
During a debugger pause the queue keeps the earliest events. After a gap,
`Input.Overflow` supplies the keys and buttons still held before newer events
are delivered. Closing the window takes priority even when the queue is full.

## Native host and checks

The `client` and `dev` distributions use wgpu 27.0.1 and winit 0.30.12.
The CLI starts the OS event loop lazily on the main thread. A Rust embedder
can call `flick_vm::run_with_windows` once from that thread and run the VM
inside its closure. Only one window can be open at a time. Server and
browser builds exclude both native dependencies.

From the repository root, set `FLICK_STD_PATH="$PWD/packages/std"` and export
it before running the checks.

- `cargo test -p flick-vm --test graphics` runs the example on Reference and
  Engine with a recording host. It checks key repeat, frame decisions,
  debugger stops, cancellation and scope cleanup without a display.
- `FLICK_TEST_GPU=1 cargo test -p flick-vm-host --features window --lib`
  also submits work to an adapter and reads back the result. Linux CI uses
  Mesa Vulkan. Windows CI builds the client and runs the scripted tests.
- `just vm-runtime-matrix` checks isolated distributions, image requirements
  and executable permissions. For a visible presentation check on macOS,
  run the example with both `--runtime client` and `--runtime dev`. Resize the
  window during a debugger stop, press Space once, then resume. The new
  color should appear only after the VM resumes.
