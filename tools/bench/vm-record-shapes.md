# Shared record shapes and Tier 1 field caches

Flick's release VM uses guarded static slots for known closed records. This experiment evaluates sharing the names of structural record fields and caching reads whose slot the compiler cannot determine. The ordinary heap keeps per-instance named fields. Embedders can try the shared representation with `Heap::with_record_shapes(RecordShapeConfig::Shared { read_cache, cache_transitions })`. The two caches can be selected independently. [Closed-slot baseline](vm-record-slots.md)

## Decision

Keep the per-instance named representation as the default heap and keep guarded static slots enabled for closed layouts. Shared descriptors reduced retained storage and increased record construction time. Switching storage produced no consistent speedup on the original 200-round program. The one-entry and four-entry read caches remain opt-in for open sites. The separate transition cache is worth enabling for workloads that repeatedly add or remove the same fields on a small set of shapes.

The heap interns each canonical set of labels into an immutable descriptor. Instance values follow its slot order. A record supplied in a different order keeps a permutation for iteration and snapshots. A `with` update reuses the descriptor. `Record.extend` and `Record.remove` look up the result shape and can remember the transition.

The standard `flick-vm` crate includes the `record-shapes` Cargo feature. Embedders using `default-features = false` can enable it explicitly. The browser VM omits it. With the web REPL inspector from `main` at `911d5bfdb`, the browser runtime built with Binaryen 133 and gzip -6 measured 2,026,051 bytes with the experiment omitted, down from 2,031,987 bytes with it compiled in. Its existing budget is 2,030,000 bytes.

## Single-site reads

One Tier 1 function reads `r.x` from sixteen live records in rotation. Each call reaches the same bytecode instruction. The enclosing loop includes tuple access, a function call, addition and ownership operations. Moving `x` among different slot positions distinguishes shape hits from accidental reuse of a slot. The static control uses a guarded `field_slot` on a single known layout. In the release CLI fixture a recursive, row-polymorphic accessor stays open through optimization and runs alongside closed projections.

The table gives median nanoseconds per read with the interquartile range in parentheses. Each cell has seven matched fresh-process trials after one excluded process. The VM clock surrounds 65,536 reads after 1,024 warm-up reads. Times use ordinary execution. A separate instrumented process counts all 66,560 reads including warm-up. Every timed run returned the independent checksum 2,424,832. [Timing samples](record-shapes/reads.csv) · [Counters](record-shapes/reads-counts.csv)

| Fields | Shapes | Named | Static | Shared, off | Shared, mono | Shared, four |
| --- | --- | --- | --- | --- | --- | --- |
| 4 | 1 | 356.9 (7.6) | 359.6 (10.5) | 352.1 (17.3) | 357.4 (18.7) | 358.8 (21.3) |
| 4 | 2 | 363.4 (4.6) | — | 360.9 (5.6) | 359.2 (7.2) | 352.9 (8.9) |
| 4 | 4 | 358.6 (3.3) | — | 355.0 (5.1) | 359.7 (5.5) | 350.3 (4.1) |
| 4 | 16 | 354.9 (2.7) | — | 354.9 (3.6) | 356.6 (2.5) | 356.3 (2.7) |
| 32 | 1 | 385.2 (19.7) | 376.9 (15.5) | 378.5 (12.7) | 371.4 (20.0) | 370.5 (24.4) |
| 32 | 2 | 356.0 (4.4) | — | 354.9 (3.1) | 357.0 (2.5) | 349.7 (6.0) |
| 32 | 4 | 423.8 (29.5) | — | 425.2 (20.0) | 430.6 (48.2) | 417.7 (28.5) |
| 32 | 16 | 374.6 (23.7) | — | 371.1 (21.1) | 368.6 (18.1) | 375.1 (27.1) |

For 32 fields and four layouts, cold bytecode preparation took 63.8 µs (IQR 3.5) on named records, 65.8 µs (5.4) on shared records with the cache off, 68.2 µs (4.7) with one entry and 64.8 µs (5.2) with four. Cache entries are allocated on the first successful lookup.

At width 32 with two alternating layouts, four cache entries reduced warm time by 1.47% in the median paired comparison against shared records with caching off (IQR 0.60 percentage points, 7/7 faster). Name comparisons fell from 632,320 to 19. At four layouts the reduction was 2.63% (IQR 3.90 points, 6/7 faster). At sixteen cyclic layouts every lookup missed each bounded cache. The four-entry implementation then took 3.47% longer (IQR 3.13 points). Single-site backing storage was 48 bytes for one entry and 96 for four, including the site index. The off mode allocated zero cache bytes.

The named control runs the ordinary VM projection path. All shared variants use the same record miss path and field ownership checks. Comparing shared off against shared mono/four isolates the read cache. Comparing ordinary named records with shared records also includes differences in storage and receiver validation.

## Construction and transitions

Each process builds 512 records, extends every record by `new_field` and removes that field from each result. The input, extended and restored generations stay live until their contents have been checked. Each constructor call clones the same input labels into owned label/value pairs. The clock separately covers each phase. All edit runs returned 18,944. Times are median nanoseconds per record (IQR) across seven matched trials. The transition implementation increments its inexpensive hit, miss and table-growth counters during timed runs. [Timing samples](record-shapes/edits.csv)

| Fields | Shapes | Create named | Create shared | Add named | Add shared | Add cached | Remove named | Remove shared | Remove cached |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | 1 | 260 (13) | 407 (26) | 459 (12) | 431 (10) | 198 (3) | 366 (8) | 396 (17) | 143 (11) |
| 4 | 2 | 247 (14) | 407 (22) | 459 (15) | 435 (14) | 189 (15) | 367 (35) | 396 (9) | 143 (7) |
| 4 | 4 | 254 (18) | 406 (27) | 475 (16) | 447 (36) | 200 (8) | 381 (8) | 399 (14) | 146 (12) |
| 4 | 16 | 256 (7) | 422 (6) | 465 (14) | 439 (7) | 211 (8) | 378 (9) | 398 (21) | 165 (8) |
| 4 | 64 | 259 (8) | 422 (17) | 484 (10) | 463 (22) | 479 (20) | 381 (16) | 409 (12) | 417 (18) |
| 32 | 1 | 1889 (64) | 3086 (88) | 3198 (93) | 1442 (49) | 500 (33) | 3023 (41) | 1334 (23) | 428 (20) |
| 32 | 2 | 2071 (47) | 3390 (96) | 3456 (32) | 1505 (37) | 533 (29) | 3306 (45) | 1430 (26) | 459 (6) |
| 32 | 4 | 2175 (92) | 3570 (241) | 3632 (131) | 1571 (36) | 583 (22) | 3539 (133) | 1516 (88) | 509 (23) |
| 32 | 16 | 1971 (56) | 3156 (128) | 3218 (62) | 1430 (43) | 544 (43) | 3006 (72) | 1398 (62) | 481 (24) |
| 32 | 64 | 2096 (82) | 3380 (230) | 3341 (211) | 1498 (112) | 1526 (102) | 3283 (108) | 1422 (63) | 1481 (78) |

On four 32-field shapes, creating shared instances took 64.1% longer than named instances in the median pair. Uncached shared `extend` and `remove` already benefited from copying canonical values without sorting a new list of named entries. Caching transitions reduced their times a further 62.8% and 66.8% (7/7 pairs for each). Each phase hit 508 times and missed four. At 64 alternating shapes, each phase missed all 512 times. The 32-entry table cannot cover this cycle.

## Allocations and retained bytes

With 512 live 32-field records on four shapes, the named instances retained 1,406,464 bytes across 16,896 buffers. The shared instances retained 1,287,328 bytes across 512 buffers, plus 4,012 bytes for four descriptors and 120 bytes for their interning index. The combined requested size was 1,291,460 bytes, 8.2% below the named representation. Both heaps charged 390,656 logical bytes to the sandbox.

All three storage/transition variants allocated 1,537 VM objects for the full create/add/remove workload and returned to zero live VM objects. With transitions enabled, the four-shape case created four base descriptors and four extended descriptors. Removing the added field reused the base descriptors. After releasing all records, the table retained 8,156 bytes of target descriptors, 184 bytes of interner storage and 312 bytes of table storage. Without the transition cache, no descriptor labels remained live. The weak interning index can retain expired allocation shells until its next sweep. [All allocation and memory snapshots](record-shapes/heap.csv)

Per-instance bytes count the requested capacities of field/value buffers, owned label strings and any presentation-order map. The totals include spare vector capacity, including any input-buffer capacity reused when collecting values. Descriptor bytes include the descriptor, its shared reference header and label buffers. The interner and cache backing allocations are accounted for separately. These measurements exclude common VM object headers, allocator rounding and process RSS. VM allocation counts refer to language heap objects. Buffer counts refer to currently retained backing allocations. The transition table holds at most 32 entries and skips targets larger than 8 KiB. Read caches hold numeric shape identities and slots and release their storage at machine teardown. A new descriptor gets a fresh identity even when an earlier descriptor for the same labels has died.

## Whole-program projection

The unchanged `projection_sites.fl` builds 1,000 nested rows and executes 64 projection sites for 200 rounds. Release compilation emits 304 guarded static field instructions across the workload. **Static and shared-static** execute that original bytecode with the two storage modes. Four counterfactual variants replace only those hints with named field reads in the same memory IR. They measure what would happen if the sites were open. The short two-round version checks startup and reproduces the earlier experiment.

Cold preparation covers validation and building fresh bytecode from decoded IR. Program time starts at the prepared VM entry point and includes verification and execution. Process time also includes executable launch, image loading, constructing the control, preparation and exit. Each sample checks the expected output. The two-round checksum is 749,306 and the 200-round checksum is 205,993. [Timing samples](record-shapes/projection.csv) · [Read counters](record-shapes/reads-counts.csv)

| Rounds | Mode | Cold prepare, ms | Program, s | Process, s |
| --- | --- | --- | --- | --- |
| 2 | name | 0.754 (0.064) | 0.782 (0.100) | 0.790 (0.102) |
| 2 | static | 0.766 (0.135) | 0.753 (0.080) | 0.760 (0.082) |
| 2 | shape | 0.723 (0.112) | 0.743 (0.071) | 0.750 (0.070) |
| 2 | mono | 0.746 (0.070) | 0.744 (0.098) | 0.750 (0.098) |
| 2 | poly | 0.721 (0.065) | 0.742 (0.164) | 0.749 (0.165) |
| 2 | shared-static | 0.737 (0.151) | 0.779 (0.091) | 0.786 (0.092) |
| 200 | name | 0.689 (0.043) | 67.645 (3.406) | 67.652 (3.408) |
| 200 | static | 0.663 (0.019) | 67.637 (2.074) | 67.645 (2.074) |
| 200 | shape | 0.680 (0.036) | 66.488 (2.541) | 66.496 (2.542) |
| 200 | mono | 0.690 (0.043) | 67.954 (3.357) | 67.962 (3.359) |
| 200 | poly | 0.678 (0.023) | 67.719 (2.743) | 67.727 (2.745) |
| 200 | shared-static | 0.679 (0.070) | 68.452 (1.907) | 68.461 (1.908) |

On the original 200-round bytecode, switching to shared storage took 0.76% more program time in the median paired trial (IQR 1.69 percentage points, 2/5 faster). Both storage modes executed 30,430,400 guarded reads with zero named lookups or fallbacks. The two-round version put shared storage 0.55% behind (3/7 faster). On ordinary storage, guarded static slots compared with forced name lookup were 0.45% slower on the full run (1/5 faster) and 1.26% faster on the short run (4/7 faster).

In the forced-open full run, both read caches had 304 misses and 30,430,096 hits. Label comparisons fell from 60,860,800 to 608. The one-entry cache took 0.51% more program time than shared storage with caching off (IQR 0.33 points), and four entries took 2.63% more (IQR 2.85 points). Each was faster in one of five pairs. Their 304 sites used 7,312 and 21,904 bytes respectively. Paired percentages compare each sample with its corresponding control before taking the median.

## Reproduce

Measured VM and harness revision `53d640e780b6e0b6f4117334e943bfe229c8f995`, parent `930574dedce33e83f3aae9d9d2ea290da0c9f062`. Native Apple M4 Max, 64 GiB, macOS 26.6.2 arm64, Rust 1.100.1, Cargo `e2e` profile, Node 24.18.0. The release Flick compiler from the parent built both input images. The compiler pipeline and image format have the same contract in this experiment.

From a checkout of the measured VM revision, build the benchmark and a compiler from its parent as shown below. The harness rotates the variant order between trials and reverses the order after each full rotation. It reports every sample and the median/IQR of paired percentage changes. The IQR uses linear interpolation at the 25th and 75th percentiles. Positive changes indicate more elapsed time. The machine was shared. The one-minute load averages at the start and end were 59.5 and 36.7 for the short matrix, and 34.8 and 7.8 for the full program.

```sh
cargo build --locked --profile e2e -p flick-vm --example record_shapes_bench
git worktree add --detach ../flick-shapes-compiler 930574dedce33e83f3aae9d9d2ea290da0c9f062
(cd ../flick-shapes-compiler && cargo build --locked --profile e2e -p flick --bin flick)
export FLICK_STD_PATH="$PWD/packages/std"
driver=target/e2e/examples/record_shapes_bench
compiler=../flick-shapes-compiler/target/e2e/flick
node tools/bench/vm-record-shapes.mjs "$driver" --compiler "$compiler" \
  --projection-rounds 2 --samples 7 --reads 65536 --records 512 > shapes-short.json
node tools/bench/vm-record-shapes.mjs "$driver" --compiler "$compiler" \
  --only projection --projection-rounds 200 --samples 5 > shapes-full.json
```

The harness also accepts a prebuilt image as its second positional argument. The measured example SHA-256 was `fbd58f2e7936b4097a9227e2b0421e4693577eed84dc3144c77bd8fe59693e90`. The full release image was `953850add37edcb172057df104acd4a1a3cd1af3879a29e47f44add4e6bdcfe2` and the two-round image was `cb78741c5cbd99ff8aa5ffcf81c2a6308ab65917db7361c0b4f21fd71578c520`.
