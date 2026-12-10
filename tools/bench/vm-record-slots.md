# Closed-record reads on the Engine

With 32-field records, slot reads at the middle and last positions took 15.6% and 26.6% less time in the median matched run. All seven runs favored the slot at both positions. First-field reads on both widths and the four-field middle and last reads had smaller changes with mixed signs. The two-round projection workload favored slots in four of seven matched runs.

The follow-up measures open-field reads, record construction and structural edits on shared layouts. [Shared record shapes and the Engine field caches](vm-record-shapes.md)

The baseline for #1338 is `3e66eaad8d81d55b5ab4718f45c912f29d620385`. The candidate was built from that revision with the closed-record slot changes in this patch. Both CLI executables used Rust 1.100.1 and the optimized Cargo `e2e` profile on an Apple M4 Max with 64 GiB, macOS 26.6.2 arm64. Each compiler built its own release-mode VM images. Node 26.13.1 ran the harness. Timed executions used the Engine with counters off.

| Measured executable | SHA-256 |
| --- | --- |
| Baseline | `39132c6413c6fec1572fd303224173e32b2b542a7bc14956da1ea73dd3b15e1b` |
| Candidate | `7a111a274b996a08a18622a15374d3472822d1e3cc2e25c632dce58cbfff3292` |

After the frontend fix for constrained projections, CLI `3023770efd5a5c60e682398a2a6b6c28fea5538d8318e6e631aa58afa6f7bff1` rebuilt both measured candidate images byte-for-byte identically and reproduced their checksums and VM counters.

## Warm reads

Seven measured fresh processes per variant after one excluded warm-up run per variant. Each trial runs the baseline, candidate and same-binary name control. Each fixture starts a separate process. Variant order rotates across all six permutations. The control derives from the candidate image by replacing each static field-slot operation with its original label lookup, and runs on the same candidate executable. Each row measures 100,000 field reads after 1,024 warm-up reads. The loop alternates two records and sums 16 projections per iteration. The VM monotonic clock surrounds the loop, so the time per read includes bytecode dispatch, integer additions and loop control. Checksums are computed independently for each field.

| Fields | Slot (zero-based) | Baseline, ns/read | Same-binary name, ns/read | Indexed, ns/read | Indexed vs name, % | Indexed vs baseline, % |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 0 | 192.8 (18.7) | 188.0 (5.2) | 186.0 (14.5) | -1.1 (7.6) | -3.5 (7.9) |
| 4 | 2 | 196.0 (26.7) | 188.6 (5.4) | 180.8 (14.8) | -3.4 (5.1) | -7.7 (6.7) |
| 4 | 3 | 197.9 (29.0) | 190.0 (7.0) | 179.6 (16.5) | -5.5 (5.9) | -9.0 (7.8) |
| 32 | 0 | 192.1 (24.7) | 183.6 (4.2) | 186.7 (17.3) | -2.0 (5.0) | -5.9 (7.8) |
| 32 | 16 | 224.1 (31.9) | 212.2 (6.0) | 186.6 (16.7) | -15.6 (4.4) | -17.7 (6.3) |
| 32 | 31 | 259.9 (36.3) | 247.3 (7.6) | 184.0 (14.3) | -26.6 (4.1) | -29.2 (6.9) |

Cells show median (IQR). IQR is the 75th minus the 25th percentile using linear interpolation. Paired change is the median of `100 × (slot time / name time − 1)` across matched runs. Negative values indicate lower elapsed time.

## Cold bytecode preparation

For each decoded image the control example times seven pairs of the Engine preparations in one process. Each call validates the memory IR and builds fresh bytecode for the same entry (`App.Main.main`) and service root (`Host.live`). The order alternates between slot first and name first. Timing excludes file access, image decoding, control creation, destruction of the prepared bytecode and VM execution. The OS and allocator caches may be warm.

| Fixture | Named, ms (IQR) | Indexed, ms (IQR) | Indexed vs name, % (IQR) |
| --- | ---: | ---: | ---: |
| Six read loops | 0.740 (0.161) | 0.708 (0.195) | 2.2 (3.8) |
| 64 projection sites | 1.366 (0.207) | 1.333 (0.198) | -0.1 (3.9) |

These paired changes are smaller than the IQR on the shared host.

<details>
<summary>Raw preparation times in ns, in paired order</summary>

```text
fields named 970458 868083 797459 740333 667334 675709 660292
fields indexed 954625 891000 876500 700709 676375 707834 675125
sites named 1365584 1292042 1243208 1245583 1572791 1503334 1448000
sites indexed 1452666 1295209 1252958 1225750 1490667 1501833 1333125
```

</details>

To repeat preparation alone on an already-built candidate image, run `target/e2e/examples/record_slot_control --prepare-only path/to/main.fvm`. The full harness also returns these samples for each fixture in `counters.{fields,sites}.preparationNs`.

## Startup and application workload

| Measurement | Baseline | Same-binary name | Indexed | Indexed vs name, % | Indexed vs baseline, % |
| --- | ---: | ---: | ---: | ---: | ---: |
| Image launch to first output, ms | 2293.5 (319.2) | 21.4 (2384.4) | 2028.7 (2336.5) | -5.9 (5433.9) | -28.4 (94.4) |
| Construct four input records, ns | 27083 (2583) | 26375 (1480) | 25167 (2626) | -4.4 (5.3) | -6.1 (18.3) |
| Whole field workload, ms | 2422.5 (339.0) | 145.4 (2387.5) | 2134.3 (2322.4) | -7.9 (805.3) | -28.9 (88.5) |
| 64 projection sites × 1,000 rows × 2 rounds, ms | 792.5 (148.9) | 769.1 (111.9) | 762.7 (42.0) | -3.7 (8.7) | -4.6 (5.2) |

Launch to first output includes process startup, image decoding, verification, bytecode preparation, argument lookup and the first console write. The program separately times construction of its two 4-field and two 32-field records. The projection workload uses the checked-in `projection_sites.fl` with its round count reduced from 200 to 2 for the paired samples. Every run produced the independently computed checksum `749306`.

The shared host’s one-minute load average fell from 76 to 47 during the series. Individual launch times ranged from 18 ms to 3.32 s, so the startup and whole-field times are inconclusive. Source compilation took 12.0 s and 9.3 s for the two baseline images in one build each, and 7.6 s and 6.9 s for the candidate images. Timing of the prebuilt images excludes source compilation.

One full source-to-exit run of the unchanged 200-round `projection_sites.fl` on each revision returned the expected checksum `205993`. Baseline wall time was 289.97 s (154.22 s user CPU) and candidate wall time was 79.84 s (79.41 s user CPU). Host load differed between those two runs. The paired two-round measurements above provide the application timing comparison.

## Field-read counts

The Engine disassembly showed 96 `field` instructions in the baseline field fixture and 304 in the baseline projection fixture. The candidate emitted `field_slot` at all 400 sites.

The fields fixture contained 96 static slot operations. Outside the timing window, the instrumented candidate executed 606,144 indexed reads, 0 slot fallbacks and 0 named reads. The same-binary control executed 606,144 named reads. Both dispatched 1,668,210 instructions and entered 38,074 frames.

The sites fixture contained 304 static slot operations. Outside the timing window, the instrumented candidate executed 304,304 indexed reads, 0 slot fallbacks and 0 named reads. The same-binary control executed 304,304 named reads. Both dispatched 9,654,430 instructions and entered 1,419,744 frames.

The two input records of each width use canonical storage order. From the positions, linear search compares 1, 3, 4, 1, 17 and 32 stored labels per read across the six cases. Including warm-up, that gives 5,859,392 stored-label comparisons. Indexed reads make one slot-label guard check each, or 606,144 guard checks. These comparison totals are calculated from the inputs. The read and fallback counts above come from VM instrumentation.

## Reproduction

Build the baseline and candidate from their respective worktrees with `cargo build --locked --profile e2e -p flick --bin flick`. Build the control example in the candidate worktree with `cargo build --locked --profile e2e -p flick -p flick-vm --bin flick --example record_slot_control`. Then run

```sh
FLICK_STD_PATH="$PWD/packages/std" node tools/bench/vm-record-slots.mjs \
  /path/to/baseline/flick /path/to/candidate/flick \
  --control target/e2e/examples/record_slot_control \
  --samples 7 --reads 100000 --sites-rounds 2 > samples.json
```

The harness emits every sample and computes the summaries above. The loop checksums for an even read count `n` and slot `k` are `n × (k + 1.5)`. The full source workload runs with `flick run --target vm --vm-the Engine --profile release tools/bench/projection_sites.fl`.

<details>
<summary>Raw paired timings</summary>

Each line lists a field process and a projection process for one variant in a trial. Read columns are in ns/read. Times are rounded here, and summaries use the unrounded samples.

```text
pair mode launch_ms construct_ns 4/0 4/2 4/3 32/0 32/16 32/31 field_workload_ms projection_ms
1 baseline 2229.56 25125 182.51 187.04 188.05 184.08 214.60 251.80 2353.29 752.68
1 indexed 19.33 26333 172.15 168.42 168.54 167.94 169.38 168.81 123.02 719.76
1 name-control 20.54 26417 185.95 186.49 187.54 182.67 211.01 244.69 142.82 769.10
2 baseline 2086.93 27083 192.83 196.01 197.94 191.37 223.84 257.38 2215.75 768.01
2 indexed 2028.71 22500 171.99 177.52 172.80 168.24 167.85 170.83 2134.30 732.78
2 name-control 2178.25 26375 183.42 185.28 188.57 182.77 212.20 247.29 2300.95 725.09
3 baseline 2293.47 24500 192.56 195.41 197.25 192.13 224.13 259.95 2422.50 792.52
3 indexed 2497.75 23000 185.88 180.32 179.44 186.70 187.15 183.98 2611.02 754.71
3 name-control 18.06 24916 184.31 186.58 188.31 183.17 211.74 246.57 140.84 875.16
4 baseline 3322.16 31833 257.36 260.60 263.10 258.07 355.19 390.73 3504.88 1217.18
4 indexed 2378.50 24166 188.04 188.40 187.72 187.14 186.62 186.75 2493.70 788.66
4 name-control 2631.43 25291 192.59 193.38 198.82 190.67 222.27 258.91 2760.36 819.25
5 baseline 2463.92 27333 214.15 230.26 239.09 231.50 270.40 312.45 2617.32 953.29
5 indexed 27.17 36583 253.08 250.42 250.23 248.82 248.30 251.07 180.42 986.77
5 name-control 2735.16 29917 237.48 234.84 243.84 253.90 293.46 341.95 2899.36 1037.49
6 baseline 2500.98 27458 200.98 205.53 204.14 200.70 234.48 269.37 2635.76 896.40
6 indexed 2342.55 25167 198.97 199.03 197.48 195.76 194.55 196.25 2463.71 782.85
6 name-control 21.40 25708 188.00 190.40 192.11 183.63 213.57 248.12 145.41 745.43
7 baseline 2097.02 24500 185.20 185.93 187.51 191.34 217.32 246.95 2221.73 783.98
7 indexed 20.97 26084 185.95 180.83 179.59 180.03 178.92 183.59 132.12 762.67
7 name-control 20.34 27541 188.02 188.55 190.01 183.69 212.01 245.35 143.43 722.75
```

</details>
