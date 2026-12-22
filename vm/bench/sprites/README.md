# VM 10,000-Sprite Offscreen Batch Benchmark

An application-level Flick benchmark measuring the VM and host cost of drawing
10,000 dynamic textured sprites in a single `wgpu` instanced batch using only
the public `Vm.Graphics` API (zero VM sprite primitives).

## Workload design

- **Geometry & instancing**: one shared 4-vertex unit quad (`Float32x2` corner +
  `Float32x2` UV, 64 bytes) and 6-index `IndexUint16` buffer (12 bytes), drawn
  with a single `Graphics.draw_indexed` call (`index_count = 6`,
  `instance_count = sprite_count`).
- **Procedural texture & bind group**: a deterministic 64x64 2x2-tile `Rgba8Unorm`
  atlas texture (16,384 bytes) bound with a nearest-neighbor `Sampler` in bind
  group 0.
- **Per-instance buffer (16 bytes/sprite)**:
  - `packed_pos: u32` (offset 0, 16-bit normalized X and Y)
  - `packed_size: u32` (offset 4, 16-bit normalized width and height)
  - `uv_rect: Unorm8x4` (offset 8, atlas tile UV origin and span)
  - `tint: Unorm8x4` (offset 12, per-sprite RGBA8 tint)
  For 10,000 sprites, each steady-state frame dynamically computes and packs
  160,000 bytes (`List.initialize` + `List.concat` + `Bytes.from_list`) and
  uploads them in one `Graphics.write_buffer` call.
- **Phase separation**:
  1. **One-time init**: device open, atlas texture creation/upload, sampler,
     bind group layout/pipeline layout/bind group, WGSL shader module, render
     pipeline, quad VB/IB, persistent instance buffer, and offscreen `Rgba8Unorm`
     render target + view.
  2. **Warm-up frames**: runs the full steady-state pack + upload + encode +
     submit + sync loop without recording frame timings.
  3. **Measured steady-state frames**: times `CPU pack (Flick)`,
     `CPU upload+encode+submit`, and `GPU sync / await` separately per frame.
     Offscreen mode performs no swapchain present (`presentationWaitMs = null`).
  4. **Post-loop readback & verification**: runs once after all measured frames,
     verifying both background corners, all four textured atlas quadrants against
     their analytical colors, >= 700/1024 non-background coverage samples, and a
     deterministic pixel checksum.

## Reproducing

```sh
# Release offscreen benchmark (64 vs 10,000 sprites, 5 warm-up, 30 measured frames, 512x512)
just bench-sprites

# Custom parameters (forwarded to vm/bench/sprites.mjs)
just bench-sprites --sprites 64,10000 --warmup 5 --frames 30 --sync per-frame
just bench-sprites --tier engine --native off

# Hardware-independent simulated regression test (SimGpu, zero GPU driver needed)
cargo test -p flick-vm --features "native-host,graphics,window" --test graphics sprites_bench

# Live offscreen Vulkan/Lavapipe verification test
FLICK_TEST_GPU=1 cargo test -p flick-vm --features "native-host,graphics,window" --test graphics live_sprites

# Runner statistics & invariant unit tests
node --test vm/bench/sprites.test.mjs
```

On headless Linux without a hardware GPU, point `VK_DRIVER_FILES` at Mesa
Lavapipe's `lvp_icd.x86_64.json` (and `LD_LIBRARY_PATH` at `libvulkan.so.1` if
installed outside standard system paths).

## Initial measurements (Lavapipe software Vulkan)

### Environment & configuration

| Field | Value |
| - | - |
| OS / Arch | `Linux 6.6.87.2-microsoft-standard-WSL2 (linux)` (`x64`, AMD Ryzen 9 9950X3D 16-Core Processor) |
| Runtime build profile | `release` |
| Execution tier | `engine` (native: `true`) |
| Adapter | `llvmpipe (LLVM 21.1.8, 256 bits)` (software, `Cpu`) |
| Backend / Driver | `Vulkan` / `llvmpipe` (`Mesa 26.1.8 (LLVM 21.1.8)`) |
| Resolution | `512x512` (`Rgba8Unorm`) |
| Warm-up / Measured frames | `5` / `30` |
| Synchronization policy | `per-frame-await-submission` |
| Presentation wait | `offscreen` (no swapchain present; `presentationWaitMs = null`) |
| GPU timestamp queries | `supported` (`wgpu::Features::TIMESTAMP_QUERY`) |

### Steady-state frame timings (ms, `engine` native `on`)

| Sprites | Phase | min | p50 | p95 | p99 | max | mean | stddev |
| ---: | - | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | CPU pack (Flick) | 0.110 | 0.114 | 0.120 | 0.128 | 0.131 | 0.115 | 0.004 |
| 64 | CPU upload+encode+submit | 0.110 | 0.125 | 0.150 | 0.160 | 0.164 | 0.128 | 0.011 |
| 64 | CPU total (pack+submit) | 0.219 | 0.238 | 0.264 | 0.275 | 0.278 | 0.242 | 0.013 |
| 64 | GPU sync / await | 2.189 | 2.227 | 2.245 | 2.293 | 2.311 | 2.228 | 0.020 |
| 10000 | CPU pack (Flick) | 16.304 | 16.822 | 17.351 | 17.738 | 17.881 | 16.890 | 0.328 |
| 10000 | CPU upload+encode+submit | 0.353 | 0.376 | 0.409 | 0.452 | 0.469 | 0.382 | 0.023 |
| 10000 | CPU total (pack+submit) | 16.690 | 17.224 | 17.739 | 18.112 | 18.255 | 17.272 | 0.333 |
| 10000 | GPU sync / await | 3.407 | 4.547 | 4.584 | 4.607 | 4.616 | 4.475 | 0.282 |

For comparison with `--tier engine --native off` (interpreted Engine, 10,000 sprites):
CPU pack p50 is `22.438 ms` (mean `23.173 ms`, stddev `3.516 ms`),
CPU upload+encode+submit p50 is `0.600 ms`, CPU total p50 is `23.087 ms`,
and GPU sync/await p50 is `4.906 ms`.

### One-time init, readback, GPU timings & memory high-water marks

| Sprites | Device open (ms) | Scene init (ms) | Readback+verify (ms) | Presentation wait | GPU pass mean (ms) | Peak VM heap (objs / KiB) | Peak GPU res / KiB | Peak RSS (MiB) |
| ---: | ---: | ---: | ---: | - | ---: | ---: | ---: | ---: |
| 64 | 45.434 | 4.772 | 75.280 | offscreen (none) | 3.359 (min 3.142, max 7.755) | 4148 / 386.0 | 14 / 1041.1 | 120.96 |
| 10000 | 37.377 | 5.270 | 67.180 | offscreen (none) | 4.153 (min 3.724, max 11.219) | 11107 / 3246.2 | 14 / 1196.3 | 141.88 |

`GPU pass max` includes the first warm-up pass where Lavapipe compiles shader
JIT code; steady-state passes cluster near `min`/`mean` (`3.7–4.2 ms`).

### Steady-state per-frame counters (init subtracted)

| Sprites | Non-poll GPU calls/f | Poll calls/f | Uploads/f | Upload bytes/f | Draws (`draw_indexed`)/f | Submits/f | Peak outstanding | VM allocs/f | VM dispatches/f | Pixel verify |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | - |
| 64 | 2 | 5.114 | 1 | 1024 | 1 | 1 | 1 | 204.000 | 1643.771 | ok (784/1024, csum=15814310) |
| 10000 | 2 | 5.486 | 1 | 160000 | 1 | 1 | 1 | 10141.486 | 1003957.229 | ok (784/1024, csum=13660773) |

## Key takeaways

1. **O(1) host boundary**: Increasing sprite count 156x (64 -> 10,000) adds
   **zero** non-poll GPU host crossings per frame (`2/frame`: 1 `write_buffer` +
   1 `submit`), **1** `draw_indexed`, **14** constant live GPU resources, and
   **0** leaked VM heap objects or GPU handles on exit.
2. **Submission cost is sub-millisecond**: Uploading 160,000 instance bytes,
   recording the render pass in pure Flick, and submitting the `wgpu` batch
   takes **0.376 ms p50** (2.2% of total CPU frame time).
3. **Packing dominates VM CPU cost**: Packing 10,000 sprites into `Bytes` takes
   **16.822 ms p50** (~100 bytecode dispatches and ~1 allocation per sprite,
   3.17 MiB constant peak VM heap). Avoiding execution-rooted `Local.Array`
   scratch buffers in favor of `List.initialize` + `List.concat` + `Bytes.from_list`
   keeps peak VM heap flat across arbitrarily long runs. Further speedups
   (well under a 16.6 ms 60 FPS budget with headroom for app logic) will come
   from direct byte-buffer packing or typed binary builder primitives rather
   than GPU host-call overhead.
