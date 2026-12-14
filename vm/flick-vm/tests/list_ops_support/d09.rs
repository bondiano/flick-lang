use std::time::{Duration, Instant};

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::{self, EngineMetrics};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome};

type LowerFn = fn(&str, &str, &str, bool) -> (Program, Name, Name);

fn make_src(use_list: bool, n_files: usize) -> String {
    let impl_block = if use_list {
        r"
compact_list : List Seg -> List Seg -> Int
let compact_list files_rev gaps =
  step : List Seg -> List Seg -> Int -> Int
  let rec step fs gs acc =
    match fs with
    | [] -> acc
    | [f, ...rest] ->
      match List.find_index (_1.pos < f.pos && _1.len >= f.len) gs with
      | None -> step rest gs (acc + checksum_seg f)
      | Some idx ->
        match List.get idx gs with
        | None -> step rest gs (acc + checksum_seg f)
        | Some g ->
          let moved = { pos = g.pos; len = f.len; id = f.id }
          let rem = g.len - f.len
          let gs2 = List.set idx { pos = g.pos + f.len; len = rem; id = -1 } gs
          step rest gs2 (acc + checksum_seg moved)
  step files_rev gaps 0
"
    } else {
        r"
find_gap_map : Int -> Int -> Int -> Int -> OrderedMap.OrderedMap Int Seg -> Option (Int, Seg)
let rec find_gap_map idx m fpos flen gm =
  if idx >= m then None
  else
    match OrderedMap.get idx gm with
    | None -> find_gap_map (idx + 1) m fpos flen gm
    | Some g ->
      if g.pos >= fpos then None
      else if g.len >= flen then Some (idx, g)
      else find_gap_map (idx + 1) m fpos flen gm

compact_map : List Seg -> List Seg -> Int
let compact_map files_rev gaps =
  let m = List.length gaps
  init_map : Int -> List Seg -> OrderedMap.OrderedMap Int Seg -> OrderedMap.OrderedMap Int Seg
  let rec init_map i gs gm =
    match gs with
    | [] -> gm
    | [g, ...rest] -> init_map (i + 1) rest (OrderedMap.insert i g gm)
  let gm0 = init_map 0 gaps OrderedMap.empty
  step : List Seg -> OrderedMap.OrderedMap Int Seg -> Int -> Int
  let rec step fs gm acc =
    match fs with
    | [] -> acc
    | [f, ...rest] ->
      match find_gap_map 0 m f.pos f.len gm with
      | None -> step rest gm (acc + checksum_seg f)
      | Some (idx, g) ->
        let moved = { pos = g.pos; len = f.len; id = f.id }
        let rem = g.len - f.len
        let gm2 = OrderedMap.insert idx { pos = g.pos + f.len; len = rem; id = -1 } gm
        step rest gm2 (acc + checksum_seg moved)
  step files_rev gm0 0
"
    };
    let body = if use_list {
        "compact_list (List.reverse files) gaps"
    } else {
        "compact_map (List.reverse files) gaps"
    };
    format!(
        r"
module App.Main exposing (main)
import Host
import List
import OrderedMap
import Platform

type alias Seg = {{ pos : Int; len : Int; id : Int }}

build_disk : Int -> (List Seg, List Seg)
let build_disk n_files =
  step : Int -> Int -> List Seg -> List Seg -> (List Seg, List Seg)
  let rec step i pos files gaps =
    if i >= n_files then (files, gaps)
    else
      let flen = ((i * 7 + 3) % 9) + 1
      let glen = (i * 5 + 1) % 6
      let f = {{ pos = pos; len = flen; id = i }}
      let p2 = pos + flen
      if glen > 0 then
        step (i + 1) (p2 + glen) (files ++ [f]) (gaps ++ [{{ pos = p2; len = glen; id = -1 }}])
      else
        step (i + 1) p2 (files ++ [f]) gaps
  step 0 0 [] []

checksum_seg : Seg -> Int
let checksum_seg s =
  let n = s.len
  s.id * (n * s.pos + (n * (n - 1)) / 2)

{impl_block}

main : Unit ->{{Host.Console}} Unit
let main () =
  let (files, gaps) = build_disk {n_files}
  Platform.stdout_line (show ({body}))
"
    )
}

fn run_d09(prog: &Program, entry: &Name, root: &Name) -> (String, EngineMetrics, usize, Duration) {
    let prep = engine::prepare_with_opts(prog, entry, Some(root), engine::PrepareOpts::default())
        .expect("prepare d09");
    let mut heap = Heap::new();
    let t0 = Instant::now();
    let (rep, stats) = engine::execute_prepared_main_outcome_measured(
        &mut heap,
        &prep,
        200_000_000,
        HostMode::Deterministic,
    );
    let dt = t0.elapsed();
    assert!(
        matches!(rep.outcome, ProgramOutcome::Returned(_)),
        "d09 failed: {:?}, stdout={:?}",
        rep.outcome,
        rep.stdout
    );
    let out = rep.stdout.clone();
    rep.outcome.release(&mut heap).expect("release");
    let hs = heap.finish().expect("zero leaks");
    assert_eq!(hs.live_objects, 0);
    (out, stats, hs.allocations, dt)
}

pub fn run(lower_program: LowerFn) {
    let n_files = if cfg!(debug_assertions) { 250 } else { 600 };
    let (p_list, e_l, r_l) = lower_program(&make_src(true, n_files), "App.Main", "main", false);
    let (p_map, e_m, r_m) = lower_program(&make_src(false, n_files), "App.Main", "main", false);

    let (out_list, stats_list, alloc_list, dt_list) = run_d09(&p_list, &e_l, &r_l);
    let (out_map, stats_map, alloc_map, dt_map) = run_d09(&p_map, &e_m, &r_m);
    assert_eq!(
        out_list, out_map,
        "List and OrderedMap d09 results must match"
    );
    let time_ratio = dt_list.as_secs_f64() / dt_map.as_secs_f64().max(1e-6);
    let disp_ratio = f64::from(u32::try_from(stats_list.dispatches).expect("u32 disp"))
        / f64::from(u32::try_from(stats_map.dispatches).expect("u32 disp"));
    eprintln!(
        "aoc2024-d09 (n={n_files}): list={dt_list:?} ({} disp, {alloc_list} allocs), map={dt_map:?} ({} disp, {alloc_map} allocs), ratio={time_ratio:.2}x, disp_ratio={disp_ratio:.2}x",
        stats_list.dispatches, stats_map.dispatches
    );
    assert!(
        disp_ratio <= 2.0,
        "aoc2024-d09 List dispatches ({}) exceeded 2x OrderedMap ({}): {disp_ratio:.2}x",
        stats_list.dispatches,
        stats_map.dispatches
    );
    assert!(
        time_ratio <= 2.0,
        "aoc2024-d09 List wall time ({dt_list:?}) exceeded 2x OrderedMap ({dt_map:?}): {time_ratio:.2}x"
    );
}
