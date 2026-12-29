//! Shared Flick test workloads for `vm/flick-vm/tests/transients.rs`.

pub const CORE_WORKLOADS: &str = r#"
module App.Transients exposing (
  map_fold_build,
  map_loop_overwrite_remove,
  map_custom_collisions,
  set_fold_build,
  trie_fold_ops,
  ring_fold_ops,
  midpoint_snapshot_all,
  alias_and_closure_safety,
  failing_update_mid_session
)

import EqHash
import Fail
import HashMap
import HashSet
import HashRing
import List
import Std.Base exposing (identity)
import Trie

type error AbortBoom = AbortBoom String

map_fold_build : Int -> (Int, Option Int, Option Int, Option Int)
let map_fold_build n =
  let m = List.fold_left (fun acc i -> HashMap.insert i (i * 3 + 1) acc) HashMap.empty (List.range 0 n)
  (HashMap.size m, HashMap.lookup 0 m, HashMap.lookup (n / 2) m, HashMap.lookup (n - 1) m)

map_loop_overwrite_remove : Int -> (Int, Option Int, Option Int, Option Int)
let map_loop_overwrite_remove n =
  let mut m = HashMap.empty
  let mut i = 0
  while i < n do
    m = HashMap.insert i (i * 2) m
    i = i + 1
  let mut j = 0
  while j < n do
    if j % 2 == 0 then
      m = HashMap.modify j (+ 10) m
    else
      m = HashMap.remove j m
    j = j + 1
  (HashMap.size m, HashMap.lookup 0 m, HashMap.lookup 1 m, HashMap.lookup 4 m)

map_custom_collisions : Int -> (Int, Int, Option Int)
let map_custom_collisions n =
  EqHash.with (==) (% 7) (fun w ->
    let m =
      List.fold_left
        (fun acc i ->
          let acc1 = HashMap.insert i (i * 5) acc
          if i >= 10 && i % 3 == 0 then HashMap.remove (i - 10) acc1 else acc1
        )
        (HashMap.with w)
        (List.range 0 n)
    let m2 = List.fold_left (fun acc i -> HashMap.insert i (i + 100) acc) m (List.range 0 20)
    (HashMap.size m2, List.length (HashMap.to_list m2), HashMap.lookup 14 m2)
  )

set_fold_build : Int -> (Int, Bool, Bool)
let set_fold_build n =
  let s = List.fold_left (fun acc i -> HashSet.insert (i % (n / 2)) acc) HashSet.empty (List.range 0 n)
  let s2 = List.fold_left (fun acc i -> HashSet.remove i acc) s (List.range 0 10)
  (HashSet.size s2, HashSet.member 5 s2, HashSet.member 15 s2)

trie_fold_ops : Int -> (Int, Option Int, Option Int, Option Int, Int)
let trie_fold_ops n =
  let t0 =
    List.fold_left
      (fun acc i -> Trie.insert ("key_" ++ show (i % 40) ++ "_" ++ show i) i acc)
      (Trie.insert "" 999 Trie.empty)
      (List.range 0 n)
  let t1 =
    List.fold_left
      (fun acc i ->
        let k = "key_" ++ show (i % 40) ++ "_" ++ show i
        if i % 3 == 0 then Trie.remove k acc else Trie.modify k (+ 1000) acc
      )
      t0
      (List.range 0 (n / 2))
  (
    Trie.size t1,
    Trie.get "" t1,
    Trie.get "key_0_0" t1,
    Trie.get "key_1_1" t1,
    List.length (Trie.keys_with_prefix "key_1_" t1),
  )

ring_fold_ops : Int -> (Bool, Bool, Option String, Int)
let ring_fold_ops n =
  let base = HashRing.make { baseWeight = Some 16 } identity
  let r0 =
    List.fold_left
      (fun acc i -> HashRing.add { weight = Some 1.0 } ("node-" ++ show i) acc)
      base
      (List.range 0 n)
  let r1 =
    List.fold_left
      (fun acc i ->
        if i % 4 == 0 then
          HashRing.remove ("node-" ++ show i) acc
        else
          HashRing.add { weight = Some 2.0 } ("node-" ++ show i) acc
      )
      r0
      (List.range 0 (n / 2))
  let shard_count =
    match HashRing.get_shards 16 r1 with
    | Some xs -> List.length xs
    | None -> 0
  (HashRing.has "node-0" r1, HashRing.has "node-1" r1, HashRing.get "alpha" r1, shard_count)

midpoint_snapshot_all : Int -> (Int, Option Int, Int, Option Int, Int, Option Int, Option Int, Bool, Bool)
let midpoint_snapshot_all n =
  let mid_map = List.fold_left (fun acc i -> HashMap.insert i i acc) HashMap.empty (List.range 0 n)
  let next_map =
    List.fold_left
      (fun acc i ->
        if i % 2 == 0 then HashMap.insert i (i + 5000) acc else HashMap.remove i acc
      )
      mid_map
      (List.range 0 n)
  let mid_trie =
    List.fold_left (fun acc i -> Trie.insert ("p/" ++ show i) i acc) Trie.empty (List.range 0 80)
  let next_trie =
    List.fold_left
      (fun acc i ->
        if i % 2 == 0 then Trie.insert ("p/" ++ show i) (i + 900) acc else Trie.remove ("p/" ++ show i) acc
      )
      mid_trie
      (List.range 0 80)
  let base_ring = HashRing.make { baseWeight = Some 8 } identity
  let mid_ring =
    List.fold_left
      (fun acc i -> HashRing.add { weight = None } ("r-" ++ show i) acc)
      base_ring
      (List.range 0 12)
  let next_ring =
    List.fold_left
      (fun acc i -> HashRing.remove ("r-" ++ show i) acc)
      mid_ring
      (List.range 0 6)
  (
    HashMap.size mid_map,
    HashMap.lookup 10 mid_map,
    HashMap.size next_map,
    HashMap.lookup 10 next_map,
    Trie.size mid_trie,
    Trie.get "p/10" mid_trie,
    Trie.get "p/10" next_trie,
    HashRing.has "r-0" mid_ring,
    HashRing.has "r-0" next_ring,
  )

alias_and_closure_safety : Unit -> (Option Int, Option Int, Option Int, Option Int)
let alias_and_closure_safety () =
  let m0 = HashMap.insert 1 10 (HashMap.insert 2 20 HashMap.empty)
  let holder = { snap = m0 }
  let getter = HashMap.lookup _ m0
  let m1 = HashMap.insert 1 99 (HashMap.insert 3 30 (HashMap.remove 2 m0))
  (HashMap.lookup 1 holder.snap, getter 2, HashMap.lookup 1 m1, HashMap.lookup 2 m1)

failing_update_mid_session : Int -> (Option Int, Int)
let failing_update_mid_session n =
  let base = List.fold_left (fun acc i -> HashMap.insert i i acc) HashMap.empty (List.range 0 32)
  let res =
    try
      let built =
        List.fold_left
          (fun acc i ->
            if i == n / 2 then
              let _ = Fail.fail (AbortBoom "boom")
              acc
            else
              HashMap.insert i (i + 1000) acc
          )
          base
          (List.range 0 n)
      HashMap.size built
    with
    | AbortBoom _ -> -1
  (HashMap.lookup 5 base, res)
"#;
