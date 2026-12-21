---
title: "VM graphics and windows"
---

The native Flick VM exposes GPU resources, WGSL shaders, render pipelines, pure Flick render-pass command recording, native windows, and input through [`Vm.Graphics`](../../api/vm.graphics/), [`Vm.Window`](../../api/vm.window/), and [`Vm.Input`](../../api/vm.input/) from `packages/vm-host`. The native backend uses `wgpu` 27 and `winit` 0.30.

## Running graphics programs

Declare `vm-host` alongside `std` in `[dependencies]` and select `target = "vm"` with `environment = "vm/native"` in `flick.toml`. The [triangle example](https://github.com/bondiano/flick-lang/tree/main/examples/vm-triangle) runs from source, as a standalone `.fvm` image, or as a relocated `--exe` Quickbin executable.

```sh
# Interactive desktop window (Space toggles background, Escape or close button exits)
flick run --project examples/vm-triangle --runtime client

# Headless offscreen 64x64 render and pixel readback check (needs a GPU or software Vulkan adapter)
flick run --project examples/vm-triangle --runtime client -- --offscreen

# Standalone .fvm image
flick build --project examples/vm-triangle --target vm --runtime client --out-dir out
flick-vm run out/main.fvm -- --offscreen

# Standalone relocated Quickbin executable (client distribution)
cargo build -p flick-vm --bin flick-vm --no-default-features --features dist-client
FLICK_VM_BIN="$PWD/target/debug/flick-vm" \
  flick build --project examples/vm-triangle --target vm --runtime client --exe --out-dir dist
./dist/flick-main --offscreen
```

For development builds you can omit `FLICK_VM_BIN` and use `--runtime dev` when the sibling `flick-vm` binary is built with default (`dist-dev`) features.

## Runtime service matrix

Select a VM distribution with `--runtime` or `[target.vm] runtime` in `flick.toml`. The VM validates required services before entering `main` and rejects incompatible programs or `.fvm` images with `FLICK-P012`.

| Runtime | Cargo feature | `graphics` | `window` | `input` | `http-listener` | `native-host` / `native-ffi` |
| - | - | - | - | - | - | - |
| `server` | `dist-server` | no | no | no | yes | yes |
| `client` | `dist-client` | yes | yes | yes | no | yes |
| `mobile` | `dist-mobile` | no | no | no | no | no |
| `dev` | `dist-dev` | yes | yes | yes | yes | yes |

- Graphics modules are gated by `@when "vm"`. Importing them on the JS or Go targets fails with `FLICK-P064`.
- Running a graphics `.fvm` on `server`, `mobile`, or `dev` constrained with `--runtime server` fails before `main` executes.
- `flick-vm-wasm` (browser/Node `wasm32`) provides no native graphics, window, or input services.

## Capability grants

Sandbox capabilities are enforced separately from the runtime service set:

| Capability | Covers |
| - | - |
| `graphics` | `Vm.Graphics` device, buffers, textures, views, samplers, shaders, bind groups, pipelines, command submission, readbacks |
| `window` | `Vm.Window` window open/close, surface format, frame acquire/finish/abandon |
| `input` | `Vm.Input` event polling and `next` |

Granting `--allow-capability graphics` cannot add a service missing from `server` or `mobile`. Denying a capability on `client` or `dev` blocks execution before `main` runs:

```sh
flick run --project examples/vm-triangle --runtime client --deny-capability graphics
flick-vm run --deny window out/main.fvm
flick build --project examples/vm-triangle --target vm --runtime client --exe \
  --capabilities pure --allow-capability graphics --allow-capability window \
  --allow-capability input --allow-capability env --out-dir dist
```

(`env` is included above because `examples/vm-triangle` inspects `Platform.args ()` for `--offscreen`.)

## Resource lifetime rules

All graphics lifetimes are checked statically by Flick's `Scope` and capture-row rules and verified dynamically by the host:

- **Device and GPU objects (`Scope`)**: `open_device`, `open_window`, `create_buffer`, `create_texture`, `create_texture_view`, `create_sampler`, `create_shader_module`, `create_bind_group_layout`, `create_pipeline_layout`, `create_bind_group`, and `create_render_pipeline` register cleanup in the enclosing `Scope` and release in LIFO order. Returning or storing a resource past its scope fails compilation with `FLICK-G002`. Open the window after the device in the same scope so the window closes before the device releases.
- **Borrowed frames (`Frame`)**: `Window.with_frame` passes a universally quantified `Frame^{t}` to its callback so the frame cannot escape (`FLICK-T003` or `FLICK-T007`). Return `Window.Present` to display or `Window.Discard` to drop it. Any error or fiber cancellation abandons the frame without altering what is on screen. Only one frame can be open at a time, with at most one pending presentation.
- **Command recording (`CommandEncoder`, `CommandBuffer`)**: `create_command_encoder`, `with_render_pass`, state setters, `draw`, `draw_indexed`, and `finish` allocate only pure Flick heap values with zero native host transitions. A `CommandBuffer` carries the capture row of every resource and `Frame` it references, cannot escape their scopes, and can be submitted at most once.
- **Atomic submission and retention**: `Graphics.submit` validates the entire batch (device ownership, liveness, usage flags, alignment, formats, dimensions, viewport/scissor bounds, pipeline/vertex/index state, duplicate targets, and window epoch) before mutating any state or calling `wgpu`. On rejection, zero partial GPU work is submitted and the `CommandBuffer` values remain unconsumed. Accepted submissions retain cloned native `wgpu` handles until `on_submitted_work_done`, so inner-scope scratch buffers can be dropped immediately after `submit` without per-frame waits.

## `TextureViewTarget` vs `FrameTarget`

A render pass color attachment accepts a `RenderTarget c`:

- `TextureViewTarget view` (or `Graphics.color_attachment`) renders directly into an offscreen `TextureView` on the submission call.
- `FrameTarget frame` (or `Graphics.frame_attachment`) targets a window `Frame` borrowed from `Window.with_frame`. Validated passes are queued onto the window state and encoded against the swapchain surface view strictly on the OS event-loop thread during redraw, so a debugger pause or fiber suspension never pins a swapchain texture.
- `Graphics.target_attachment` accepts either `RenderTarget t` and widens its capture row to `c + t`, allowing one draw function to render identically to an offscreen texture and a live window:

```flick
@when "vm"
module App.TriangleDoc exposing (Scene, draw_triangle, paint_window)

import Vm.Graphics as Graphics exposing (GraphicsError)
import Vm.Window as Window

type alias Scene (c : CaptureRow) = {
  device : Graphics.Device^c
  queue : Graphics.Queue^c
  pipeline : Graphics.RenderPipeline^c
  vertex_buffer : Graphics.Buffer^c
}

draw_triangle : Scene c -> Graphics.RenderTarget t -> Graphics.Color ->{IO; GraphicsError} Unit
let draw_triangle scene target clear_color =
  let encoder = Graphics.create_command_encoder scene.device
  Graphics.with_render_pass encoder {
    color_attachments = [
      Graphics.target_attachment target (Graphics.Clear clear_color) Graphics.Store,
    ]
    depth_stencil = None
  } (fun pass ->
    Graphics.set_pipeline pass scene.pipeline
    Graphics.set_vertex_buffer pass 0 scene.vertex_buffer Graphics.entire_buffer
    Graphics.draw pass (Graphics.draw_vertices 3)
  )
  let _ = Graphics.submit scene.queue [Graphics.finish encoder]
  ()

paint_window : Window.Window^{s} -> Scene c -> Graphics.Color ->{IO, Async; GraphicsError} Unit
let paint_window window scene color =
  Window.with_frame window (fun frame ->
    draw_triangle scene (Graphics.FrameTarget frame) color
    Window.Present
  )
```

### Walkthrough of `examples/vm-triangle`

- `examples/vm-triangle/flick.toml` selects `target = "vm"`, `environment = "vm/native"`, and depends on `std` and `vm-host`.
- `examples/vm-triangle/src/App/Scene.fl` defines the WGSL vertex/fragment shader (`triangle_wgsl`), packed vertex buffer (`triangle_vertices`), `create_scene` parameterized by `TextureFormat`, the shared `draw_triangle` taking `RenderTarget t`, and `render_offscreen` (renders to a 64x64 `Rgba8Unorm` texture via `TextureViewTarget`, reads back pixels, and checks interior and background colors).
- `examples/vm-triangle/src/App/Main.fl` runs `Scene.render_offscreen` when `--offscreen` is passed; otherwise it opens a device and window, queries `Window.surface_format`, builds the pipeline once for the swapchain format, draws via `Window.with_frame` + `FrameTarget` on startup, `Resized` (non-zero size), `Redraw`, and `Space` toggle (ignoring key repeats), and exits on `Escape` or `CloseRequested`.

## Troubleshooting

- **`FLICK-P012` (`does not provide service` or incompatible runtime)**: Select `--runtime client` or `--runtime dev`. For `--exe`, point `FLICK_VM_BIN` at a `flick-vm` binary built with the matching `dist-*` feature (inspect with `flick-vm --runtime-info`).
- **`FLICK-P013` (missing `flick-vm` runtime)**: Build `flick-vm` beside `flick` (or under `runtimes/<dist>/flick-vm`) or set `FLICK_VM_BIN`.
- **`Graphics.Unavailable`**: No compatible GPU adapter or window system was found, or the host ran in deterministic mode. On headless Linux, install `libvulkan1` and `mesa-vulkan-drivers` (Lavapipe) for offscreen rendering, or point `VK_DRIVER_FILES` at `lvp_icd.x86_64.json`.
- **`Graphics.Invalid` on WGSL shaders or passes**: Shader diagnostics preserve the `label` and WGSL line/column without poisoning the device session. Pass validation errors check pipeline color format against `Window.surface_format`, depth attachment dimensions against the target size, and viewport/scissor bounds.
- **`Graphics.Timeout` or `Graphics.Outdated` during rendering**: Normal when the window is minimized, a previous frame is still pending presentation, or the window resized mid-frame. Skip the frame and repaint on the next `Resized` or `Redraw` event.
- **Input queue overflow**: `Window.Config.queue_capacity` defaults to 256 (1–4096). During a debugger pause, earliest events are kept, `CloseRequested` takes priority, and `Input.Overflow snapshot` restores held keys and buttons after a gap.

## Migrating from a single `flick-vm` binary

Older setups used one default `flick-vm` executable for both headless servers and desktop clients. Distributions now separate services at compile time:

1. Build each distribution in a separate Cargo invocation and stage it under `runtimes/<dist>/flick-vm` next to `flick` (or point `FLICK_VM_BIN` to the chosen binary):
   - Headless HTTP servers: `cargo build -p flick-vm --bin flick-vm --no-default-features --features dist-server`
   - Desktop graphics apps: `cargo build -p flick-vm --bin flick-vm --no-default-features --features dist-client`
   - Local development: `cargo build -p flick-vm --bin flick-vm` (`dist-dev`)
2. Set `runtime = "client"` (or `"server"`) under `[target.vm]` in `flick.toml`, or pass `--runtime` to `flick check`, `flick build`, and `flick run`.
3. Verify any binary's compiled distribution, services, and compatibility hashes with `flick-vm --runtime-info`. See [Choosing a runtime](../vm/#choosing-a-runtime) for full details.

## Testing requirements

| Suite | Requires display? | Requires GPU / software Vulkan? | Command |
| - | - | - | - |
| Compiler lowering & scope/escape checks | No | No | `cargo test -p flick-core --test compiler vm_graphics` |
| Recording-host frame & command tests | No | No | `cargo test -p flick-vm --test graphics frame_target` |
| Host unit & live offscreen GPU tests | No | Lavapipe (`FLICK_TEST_GPU=1`) | `FLICK_TEST_GPU=1 cargo test -p flick-vm-host --features window --lib` |
| Live offscreen render & triangle tests (all tiers) | No | Lavapipe (`FLICK_TEST_GPU=1`) | `FLICK_TEST_GPU=1 cargo test -p flick-vm --all-features --test graphics` |
| 10,000-sprite simulated batch regression | No | No | `cargo test -p flick-vm --features "native-host,graphics,window" --test graphics sprites_bench` |
| 10,000-sprite offscreen benchmark | No | Lavapipe or hardware GPU | `just bench-sprites` |
| CLI check/fmt/`.fvm`/Quickbin/`server` refusal | No | Optional (`FLICK_TEST_GPU=1` requires pass) | `FLICK_TEST_GPU=1 cargo test -p flick --test cli vm_triangle` |
| Interactive desktop window examples | Yes (X11/Wayland/macOS/Windows) | Yes (or Lavapipe) | `flick run --project examples/vm-triangle --runtime client` |
