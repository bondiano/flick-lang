//! Every Engine instruction in [`ALL_KINDS`] maps via the opcode metadata table
//! to a constructor of the Lean `BInstr` (or is explicitly excluded as host-only),
//! and every `BInstr` constructor stands for some Engine instruction.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use flick_core::ir::memory::Name;

use flick_vm_core::DictLabelId;

use super::functions::Functions;
use super::lean_cert_instr::instr;
use super::lean_cert_ir::LeanIds;
use super::lean_cert_samples::samples;
use super::opcode::{Prepared, PreparedOp};
use super::opcode_meta::ALL_KINDS;

fn lean_constructors(source: &str, type_name: &str) -> BTreeSet<String> {
    let header = format!("inductive {type_name} where");
    source
        .lines()
        .skip_while(|line| line.trim() != header)
        .skip(1)
        .take_while(|line| !line.trim().starts_with("deriving "))
        .filter_map(|line| line.trim().strip_prefix("| "))
        .filter_map(|rest| rest.split_whitespace().next().map(str::to_owned))
        .collect()
}

/// A program without functions.
pub(super) fn image() -> Prepared {
    Prepared {
        functions: Functions::default(),
        record_read_sites: 0,
        ir_codes: vec![7],
        code_indices: BTreeMap::new(),
        globals: vec![0],
        held: BTreeSet::new(),
        global_names: vec![Name::new("M", "g")],
        entry: 0,
        root: None,
        tags: vec!["T".into()],
        dictionary_fields: vec!["d".into()],
        dictionary_label_ids: vec![DictLabelId::intern("d")],
        loops: vec!["l".into()],
        operations: vec![PreparedOp {
            effect: "E".into(),
            op: "o".into(),
            console_fallback: None,
        }],
        #[cfg(not(target_arch = "wasm32"))]
        native_calls: Vec::new(),
        dict_pool: Vec::new(),
        spec_origins: BTreeMap::new(),
        spec_recipes: BTreeMap::new(),
        scalar_arms: BTreeMap::new(),
        scalar_try_callees: BTreeMap::new(),
        pure_unit_arms: BTreeMap::new(),
        binary_closures: BTreeMap::new(),
        c_structs: Vec::new(),
        sole_tags: Vec::new(),
        arena_plans: BTreeMap::new(),
        arena_report: super::opt_auto_arena::VmArenaReport::default(),
        flat_tables: super::flat_tables::FlatPreparedTables::default(),
    }
}

#[test]
fn every_instruction_has_a_lean_bytecode_constructor() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/Formal/Bytecode/Syntax.lean");
    let source = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    let lean = lean_constructors(&source, "BInstr");

    let from_table: BTreeSet<String> = ALL_KINDS
        .iter()
        .filter_map(|kind| kind.meta().lean_ctor)
        .map(str::to_owned)
        .collect();
    assert_eq!(
        from_table, lean,
        "opcode table lean_ctor set must match Lean BInstr constructors 1-to-1"
    );

    let image = image();
    let mut ids = LeanIds::default();
    let used: BTreeSet<String> = samples()
        .iter()
        .map(|sample| {
            let expected = sample
                .meta()
                .lean_ctor
                .expect("sample has Lean constructor");
            let rendered = instr(&mut ids, &image, sample);
            let ctor = rendered
                .strip_prefix('.')
                .and_then(|r| r.split_whitespace().next())
                .unwrap_or_else(|| panic!("unexpected rendering {rendered}"))
                .to_owned();
            assert_eq!(
                ctor, expected,
                "{sample:?} rendered as .{ctor}, expected .{expected} from opcode table"
            );
            assert!(
                lean.contains(&ctor),
                "{sample:?} renders as missing BInstr.{ctor}"
            );
            ctor
        })
        .collect();
    assert_eq!(
        used, lean,
        "every BInstr constructor stands for an Engine instruction"
    );
}
