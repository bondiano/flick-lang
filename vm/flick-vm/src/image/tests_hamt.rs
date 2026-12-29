use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::Lit;
use flick_core::ir::memory::{HamtIntrinsic, Intrinsic, Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};

use super::heap_snap::HeapSnapper;
use super::heap_types::{HeapSnapshot, SnapNode, SnapObject, SnapValue};
use super::{
    VmImage, execute_image_main_engine_with_sink, execute_image_main_native_with_sink,
    execute_image_main_with_sink,
};
use crate::reference::{Data, Heap, HostMode, ProgramOutcome, Value};
use crate::sandbox::verify_image;
use crate::session::{EvalOutcome, VmSession, render_value};
use crate::stdlib::{ConsoleSink, FuelCounter, eval_primitive};

#[derive(Debug, Default)]
struct CaptureSink {
    stdout: String,
    stderr: String,
}

impl ConsoleSink for CaptureSink {
    fn write_stdout(&mut self, text: &str) {
        self.stdout.push_str(text);
    }

    fn write_stderr(&mut self, text: &str) {
        self.stderr.push_str(text);
    }
}

struct VirtualHost {
    path: PathBuf,
    source: Vec<u8>,
}

impl project::Host for VirtualHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == self.path {
            return Ok(self.source.clone());
        }
        Err(io::Error::new(io::ErrorKind::NotFound, "missing"))
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std"])
    }
}

fn compile_and_lower(src: &str, roots: &[&Name]) -> Program {
    let path = PathBuf::from("/virtual/HamtImage.fl");
    let host = VirtualHost {
        path: path.clone(),
        source: src.as_bytes().to_vec(),
    };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &[path]);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    perceus::lower_roots_with_declarations(modules.iter(), decls, roots).expect("perceus lower")
}

#[test]
fn hamt_nodes_snapshot_round_trip_preserves_structure_and_dag_sharing() {
    let mut src = Heap::new();
    let k1 = src.literal(&Lit::String("alpha".into())).expect("k1");
    let k2 = src.literal(&Lit::String("beta".into())).expect("k2");
    let shared_leaf = src.allocate(Data::HamtLeaf {
        hash: 0x0000_0042,
        edit_token: 0,
        entries: vec![(k1, Value::Int(10)), (k2, Value::Int(20))],
    });
    let solo_leaf = src.allocate(Data::HamtLeaf {
        hash: 0x0000_0022,
        edit_token: 0,
        entries: vec![(Value::Int(7), Value::Bool(true))],
    });
    let shared_dup = src.dup(&shared_leaf).expect("dup shared leaf");
    let sub_branch = src.allocate(Data::HamtBranch {
        bitmap: (1_u32 << 1) | (1_u32 << 2),
        edit_token: 0,
        children: vec![solo_leaf, shared_leaf],
    });
    let root_branch = src.allocate(Data::HamtBranch {
        bitmap: (1_u32 << 2) | (1_u32 << 5),
        edit_token: 0,
        children: vec![sub_branch, shared_dup],
    });

    let mut snapper = HeapSnapper::new(&src);
    let snap_root = snapper
        .snapshot_root(&Name::new("App", "tree"), &root_branch)
        .expect("snapshot HAMT root");
    let snapshot = snapper.finish();

    src.drop_value(root_branch).expect("drop source tree");
    src.finish().expect("source heap clean");

    let mut cbor = Vec::new();
    ciborium::into_writer(&snapshot, &mut cbor).expect("cbor encode");
    let decoded: HeapSnapshot = ciborium::from_reader(cbor.as_slice()).expect("cbor decode");
    decoded
        .validate_structure(&BTreeMap::new())
        .expect("validate decoded HAMT snapshot");

    let mut dst = Heap::new();
    let restored = decoded
        .restore(&mut dst, 0, &BTreeMap::new(), &[Some(&snap_root)], None)
        .expect("restore HAMT snapshot");
    let root = restored.values[0].as_ref().expect("restored root");
    let Data::HamtBranch {
        bitmap, children, ..
    } = &dst
        .object(root.object_id().expect("root object"))
        .expect("root live")
        .data
    else {
        panic!("expected root HamtBranch");
    };
    assert_eq!(*bitmap, (1_u32 << 2) | (1_u32 << 5));
    assert_eq!(children.len(), 2);
    let sub_id = children[0].object_id().expect("sub branch id");
    let direct_leaf_id = children[1].object_id().expect("direct shared leaf id");

    let Data::HamtBranch {
        bitmap: sub_bm,
        children: sub_children,
        ..
    } = &dst.object(sub_id).expect("sub live").data
    else {
        panic!("expected sub HamtBranch");
    };
    assert_eq!(*sub_bm, (1_u32 << 1) | (1_u32 << 2));
    assert_eq!(sub_children.len(), 2);
    assert_eq!(
        sub_children[1].object_id(),
        Some(direct_leaf_id),
        "shared HAMT leaf must preserve exact DAG identity across snapshot round-trip"
    );
    assert_eq!(dst.reference_count(&children[1]).expect("rc"), 2);

    let Data::HamtLeaf { hash, entries, .. } = &dst.object(direct_leaf_id).expect("leaf live").data
    else {
        panic!("expected HamtLeaf");
    };
    assert_eq!(*hash, 0x0000_0042);
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[0].1, Value::Int(10));
    assert_eq!(entries[1].1, Value::Int(20));

    let roots: Vec<Value> = restored.values.into_iter().flatten().collect();
    dst.drop_values(roots).expect("drop restored roots");
    dst.finish().expect("destination heap clean");
}

#[test]
fn hamt_snapshot_validation_rejects_corrupt_nodes() {
    let empty_leaf = HeapSnapshot {
        objects: vec![SnapNode {
            owner_module: None,
            data: SnapObject::HamtLeaf {
                hash: 1,
                entries: Vec::new(),
            },
        }],
    };
    assert!(
        empty_leaf.validate_structure(&BTreeMap::new()).is_err(),
        "empty HamtLeaf must fail"
    );

    let bad_bitmap = HeapSnapshot {
        objects: vec![
            SnapNode {
                owner_module: None,
                data: SnapObject::HamtLeaf {
                    hash: 1,
                    entries: vec![(SnapValue::Int(1), SnapValue::Unit)],
                },
            },
            SnapNode {
                owner_module: None,
                data: SnapObject::HamtBranch {
                    bitmap: 0b11,
                    children: vec![SnapValue::Object(0)],
                },
            },
        ],
    };
    assert!(
        bad_bitmap.validate_structure(&BTreeMap::new()).is_err(),
        "bitmap popcount mismatch must fail"
    );

    let non_hamt_child = HeapSnapshot {
        objects: vec![
            SnapNode {
                owner_module: None,
                data: SnapObject::String("not a hamt node".into()),
            },
            SnapNode {
                owner_module: None,
                data: SnapObject::HamtBranch {
                    bitmap: 1,
                    children: vec![SnapValue::Object(0)],
                },
            },
        ],
    };
    assert!(
        non_hamt_child.validate_structure(&BTreeMap::new()).is_err(),
        "non-HAMT branch child must fail"
    );

    let cyclic_branch = HeapSnapshot {
        objects: vec![SnapNode {
            owner_module: None,
            data: SnapObject::HamtBranch {
                bitmap: 1,
                children: vec![SnapValue::Object(0)],
            },
        }],
    };
    assert!(
        cyclic_branch.validate_structure(&BTreeMap::new()).is_err(),
        "cyclic HamtBranch must fail"
    );
}

const WARM_HAMT_SRC: &str = r#"
module App.WarmHamt exposing (global_map, global_set, custom_map, main)

import EqHash
import Hash
import HashMap
import HashSet
import List

type Mod2 = Mod2 Int

instance Eq Mod2 =
  let eq (Mod2 a) (Mod2 b) = a == b

instance Hash Mod2 =
  let hash (Mod2 x) = Hash.optimize (x / 2)

instance Show Mod2 =
  let show (Mod2 x) = "Mod2(" ++ show x ++ ")"

global_map : HashMap.HashMap EqHash.Canonical Int String
let global_map =
  List.fold_left
    (fun m i -> HashMap.insert i ("v" ++ show i) m)
    HashMap.empty
    (List.range 0 64)

global_set : HashSet.HashSet EqHash.Canonical Int
let global_set =
  HashSet.from_list EqHash.canonical (List.range 0 64)

custom_map : HashMap.HashMap EqHash.Canonical Mod2 String
let custom_map =
  let m0 = HashMap.insert (Mod2 0) "zero" HashMap.empty
  let m1 = HashMap.insert (Mod2 1) "one" m0
  let m2 = HashMap.insert (Mod2 2) "two" m1
  HashMap.insert (Mod2 3) "three" m2

main : Unit -> String
let main () =
  let m1 = HashMap.insert 64 "v64" (HashMap.remove 10 global_map)
  let s1 = HashSet.insert 99 (HashSet.remove 5 global_set)
  let c1 = HashMap.insert (Mod2 4) "four" (HashMap.remove (Mod2 1) custom_map)
  show (
    HashMap.size global_map,
    HashMap.size m1,
    HashMap.lookup 10 global_map,
    HashMap.lookup 10 m1,
    HashMap.lookup 64 m1,
    HashSet.size global_set,
    HashSet.size s1,
    HashSet.member 5 global_set,
    HashSet.member 5 s1,
    HashSet.member 99 s1,
    HashMap.to_list custom_map,
    HashMap.to_list c1
  )
"#;

fn run_warm_tier(decoded: &VmImage, main_entry: &Name, tier: &str) -> String {
    let mut heap = Heap::new();
    let mut sink = CaptureSink::default();
    let report = match tier {
        "reference" => execute_image_main_with_sink(
            &mut heap,
            decoded,
            main_entry,
            50_000_000,
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
        ),
        "engine" => execute_image_main_engine_with_sink(
            &mut heap,
            decoded,
            main_entry,
            50_000_000,
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
        ),
        "native" => execute_image_main_native_with_sink(
            &mut heap,
            decoded,
            main_entry,
            50_000_000,
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
        ),
        _ => unreachable!(),
    }
    .unwrap_or_else(|err| panic!("{tier} warm HAMT execution failed: {err}"));

    let rendered = match report.outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(&heap, &val).expect("render warm return");
            heap.drop_value(val).expect("drop main return");
            s
        }
        ProgramOutcome::Failed(cause) => {
            let err = heap.cause_error(&cause);
            let _ = heap.drop_cause(cause);
            panic!("{tier} expected Returned, got Failed({err:?})");
        }
        other => panic!("{tier} expected Returned, got {other:?}"),
    };
    heap.finish()
        .unwrap_or_else(|leak| panic!("{tier} leaked heap objects: {leak}"));
    assert!(sink.stderr.is_empty(), "{tier} unexpected stderr");
    rendered
}

#[test]
fn warm_image_round_trip_preserves_global_hash_map_and_hash_set() {
    let g_map = Name::new("App.WarmHamt", "global_map");
    let g_set = Name::new("App.WarmHamt", "global_set");
    let g_custom = Name::new("App.WarmHamt", "custom_map");
    let main_entry = Name::new("App.WarmHamt", "main");
    let program = compile_and_lower(WARM_HAMT_SRC, &[&g_map, &g_set, &g_custom, &main_entry]);

    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let init = session.eval_declarations(
        &program,
        "App.WarmHamt",
        &[g_map.clone(), g_set.clone(), g_custom.clone()],
        None,
        None,
    );
    assert!(
        matches!(init, EvalOutcome::Declaration { .. }),
        "initializing global HAMT collections failed: {init:?}"
    );

    let image = session
        .save_image(Some(main_entry.clone()))
        .expect("save warm image with HAMT globals");
    assert!(image.has_initialized_globals());
    assert!(
        image
            .heap
            .objects
            .iter()
            .any(|node| matches!(node.data, SnapObject::HamtBranch { .. })),
        "warm image snapshot must contain HamtBranch objects"
    );
    assert!(
        image
            .heap
            .objects
            .iter()
            .any(|node| matches!(node.data, SnapObject::HamtLeaf { .. })),
        "warm image snapshot must contain HamtLeaf objects"
    );
    let bytes = image.encode().expect("encode warm .fvm image");
    assert_eq!(session.shutdown(), Ok(()));

    let decoded = VmImage::decode(&bytes).expect("decode warm .fvm image");
    verify_image(&decoded).expect("verify warm HAMT image");

    let outputs: Vec<String> = ["reference", "engine", "native"]
        .into_iter()
        .map(|tier| run_warm_tier(&decoded, &main_entry, tier))
        .collect();

    assert_eq!(outputs[0], outputs[1], "reference vs engine mismatch");
    assert_eq!(outputs[0], outputs[2], "reference vs native mismatch");
    assert!(
        outputs[0].contains(
            "(64, 64, Some \\\"v10\\\", None, Some \\\"v64\\\", 64, 64, true, false, true,"
        ),
        "unexpected warm HAMT output: {}",
        outputs[0]
    );
    assert!(
        outputs[0].contains("(Mod2(0), \\\"zero\\\")")
            && outputs[0].contains("(Mod2(1), \\\"one\\\")")
            && outputs[0].contains("(Mod2(4), \\\"four\\\")"),
        "custom colliding HAMT map entries missing: {}",
        outputs[0]
    );
}

#[test]
fn hamt_multi_level_deletions_collapse_to_leaf_and_empty() {
    // Hashes `h_a` and `h_b` share bits 0..29 (identical across shifts 0..25)
    // and diverge only at shift 30. `h_c` diverges at shift 0 (fragment 2 vs 1).
    let h_a = 0x0000_0001_i32;
    let h_b = 0x4000_0001_i32;
    let h_c = 0x0000_0002_i32;

    for reuse in [true, false] {
        let mut heap = if reuse {
            Heap::new()
        } else {
            Heap::without_reuse()
        };
        let mut fuel = 100_000_u64;
        let empty_list = heap.construct("$list", Vec::new()).expect("empty list");

        let r1 = eval_primitive(
            &mut heap,
            Intrinsic::Hamt(HamtIntrinsic::InsertFresh),
            &[Value::Unit, Value::Int(h_a), Value::Int(1), Value::Int(10)],
            &mut FuelCounter(&mut fuel),
        )
        .expect("insert h_a");

        let args2 = [r1, Value::Int(h_b), Value::Int(2), Value::Int(20)];
        let r2 = eval_primitive(
            &mut heap,
            Intrinsic::Hamt(HamtIntrinsic::InsertFresh),
            &args2,
            &mut FuelCounter(&mut fuel),
        )
        .expect("insert h_b");
        heap.drop_values(args2.into_iter().collect())
            .expect("drop2");

        let args3 = [r2, Value::Int(h_c), Value::Int(3), Value::Int(30)];
        let r3 = eval_primitive(
            &mut heap,
            Intrinsic::Hamt(HamtIntrinsic::InsertFresh),
            &args3,
            &mut FuelCounter(&mut fuel),
        )
        .expect("insert h_c");
        heap.drop_values(args3.into_iter().collect())
            .expect("drop3");

        // Deleting `h_c` leaves a single child at shift 0 which is itself a HamtBranch
        // (holding h_a and h_b at shift 30) — MUST remain a 1-child HamtBranch.
        let el1 = heap.dup(&empty_list).expect("dup empty");
        let args4 = [r3, Value::Int(h_c), el1];
        let r4 = eval_primitive(
            &mut heap,
            Intrinsic::Hamt(HamtIntrinsic::SetBucket),
            &args4,
            &mut FuelCounter(&mut fuel),
        )
        .expect("remove h_c");
        heap.drop_values(args4.into_iter().collect())
            .expect("drop4");
        let r4_id = r4.object_id().expect("r4 object");
        assert!(
            matches!(
                &heap.object(r4_id).expect("r4 live").data,
                Data::HamtBranch {
                    bitmap: 2,
                    children,
                    ..
                } if children.len() == 1
            ),
            "deleting sibling of a branch must keep the 1-child branch intact"
        );

        // Deleting `h_b` must collapse the entire 7-level chain directly down to a lone HamtLeaf.
        let el2 = heap.dup(&empty_list).expect("dup empty");
        let args5 = [r4, Value::Int(h_b), el2];
        let r5 = eval_primitive(
            &mut heap,
            Intrinsic::Hamt(HamtIntrinsic::SetBucket),
            &args5,
            &mut FuelCounter(&mut fuel),
        )
        .expect("remove h_b");
        heap.drop_values(args5.into_iter().collect())
            .expect("drop5");
        let r5_id = r5.object_id().expect("r5 object");
        assert!(
            matches!(
                &heap.object(r5_id).expect("r5 live").data,
                Data::HamtLeaf {
                    hash: 1,
                    entries,
                    ..
                } if entries.len() == 1
            ),
            "7-level chain with 1 surviving leaf must collapse to bare HamtLeaf"
        );

        // Deleting the final key collapses all the way to empty `Value::Unit`.
        let el3 = heap.dup(&empty_list).expect("dup empty");
        let args6 = [r5, Value::Int(h_a), el3];
        let r6 = eval_primitive(
            &mut heap,
            Intrinsic::Hamt(HamtIntrinsic::SetBucket),
            &args6,
            &mut FuelCounter(&mut fuel),
        )
        .expect("remove h_a");
        heap.drop_values(args6.into_iter().collect())
            .expect("drop6");
        assert_eq!(r6, Value::Unit, "deleting final leaf must collapse to Unit");

        heap.drop_values(vec![r6, empty_list]).expect("cleanup");
        heap.finish().expect("zero leaks after collapse");
    }
}
