//! Integration tests for `flick_vm::tier1::Prepared::inspect` (`DisasmView`).

use std::slice;

use flick_core::ir::memory::Name;
use flick_core::repl::{Session, lower_compilation};
use flick_vm::tier1::{DisasmScope, DisasmView, prepare, prepare_rooted};

#[test]
fn inspect_preserves_record_overlay_and_specialized_field_metadata() {
    let mut session = Session::with_target("vm");
    let checked = session
        .check_view(
            "spread_probe : { x : Int } -> { y : Int } -> ({ x : Int; y : Int }, Int)\n\
             let spread_probe left right = ({ ...left; ...right }, left.x)",
            None,
        )
        .expect("check record spread declaration");
    let entry = Name::new(&checked.module, "spread_probe");
    for release in [false, true] {
        let lowered = lower_compilation(&checked.compilation, slice::from_ref(&entry), release)
            .expect("lower record spread declaration");
        let prepared = prepare(&lowered.program, &entry).expect("prepare record spread");
        let view = prepared.inspect(&checked.module);
        assert_eq!(
            view.text_all,
            prepared.disassemble(&checked.module, DisasmScope::All)
        );
        let instructions: Vec<_> = view
            .functions
            .iter()
            .flat_map(|function| &function.instructions)
            .collect();
        assert!(
            instructions
                .iter()
                .any(|instruction| { instruction.operands.contains("RecordOverlay") }),
            "{view:?}"
        );
        let opcode = if release { "field_slot" } else { "field" };
        assert!(
            instructions.iter().any(|instruction| {
                instruction.opcode == opcode && instruction.family == "data"
            }),
            "{view:?}"
        );
    }
    assert!(
        session.type_of_expr("spread_probe").is_err(),
        "view must not commit"
    );
}

#[test]
fn inspect_matches_cli_disassembly_and_extracts_fusions_perceus_and_pools() {
    let mut session = Session::with_target("vm");
    session
        .enter("type Shape = Circle Int | Pair Int Int")
        .expect("declare Shape");
    session
        .enter(concat!(
            "area : Shape -> Int\n",
            "let area s =\n",
            "  match s with\n",
            "    | Circle r -> r * r\n",
            "    | Pair w h -> if w > h then w + h else h - w",
        ))
        .expect("declare area");

    let debug_checked = session
        .check_view("area (Pair 7 3)", None)
        .expect("check_view debug");
    assert_eq!(debug_checked.signature.as_deref(), Some("Int"));
    let entry = Name::new(&debug_checked.module, "it");
    let lowered_dbg = lower_compilation(&debug_checked.compilation, slice::from_ref(&entry), false)
        .expect("lower debug");
    let img_dbg = match &lowered_dbg.root {
        Some(root) => prepare_rooted(&lowered_dbg.program, &entry, root),
        None => prepare(&lowered_dbg.program, &entry),
    }
    .expect("prepare debug");

    let view_dbg = img_dbg.inspect(&debug_checked.module);
    assert_eq!(
        view_dbg.text_phrase,
        img_dbg.disassemble(&debug_checked.module, DisasmScope::PhraseOnly),
        "text_phrase must match CLI :bc output byte-for-byte"
    );
    assert_eq!(
        view_dbg.text_all,
        img_dbg.disassemble(&debug_checked.module, DisasmScope::All),
        "text_all must match CLI :bc --all output byte-for-byte"
    );
    assert!(view_dbg.stats.phrase_functions >= 1);
    assert!(view_dbg.stats.session_functions >= 1);
    assert!(view_dbg.stats.folded_session_lines > 0);
    assert!(view_dbg.stats.total_instructions > view_dbg.stats.phrase_instructions);
    assert!(!view_dbg.pools.globals.is_empty());
    assert_session_global_link(&view_dbg);
    assert!(
        view_dbg.pools.tags.iter().any(|t| t.contains("Pair")),
        "expected Pair constructor tag in pool: {:?}",
        view_dbg.pools.tags
    );
    assert!(
        view_dbg
            .functions
            .iter()
            .any(|f| !f.jump_targets.is_empty()),
        "expected jump targets on branching function"
    );
    assert!(
        view_dbg.stats.total_fused > 0,
        "expected intra-block peephole fusions: {:?}",
        view_dbg.stats
    );

    // Release profile inlines/simplifies pure expressions and keeps valid view metadata.
    let rel_checked = session
        .check_view("area (Pair 7 3)", None)
        .expect("check_view release");
    let rel_entry = Name::new(&rel_checked.module, "it");
    let lowered_rel =
        lower_compilation(&rel_checked.compilation, slice::from_ref(&rel_entry), true)
            .expect("lower release");
    let img_rel = prepare(&lowered_rel.program, &rel_entry).expect("prepare release");
    let view_rel = img_rel.inspect(&rel_checked.module);
    assert!(
        view_rel.stats.total_instructions <= view_dbg.stats.total_instructions,
        "release should not emit more total instructions than debug ({} vs {})",
        view_rel.stats.total_instructions,
        view_dbg.stats.total_instructions
    );
}

fn assert_session_global_link(view: &DisasmView) {
    let area_init = view
        .pools
        .globals
        .iter()
        .find(|global| global.name == "area")
        .expect("area is in the image");
    let area_symbol = format!("{}.{}", area_init.module, area_init.name);
    let global_instruction = view
        .functions
        .iter()
        .filter(|function| function.in_phrase)
        .flat_map(|function| &function.instructions)
        .find(|instruction| {
            instruction.opcode == "global"
                && instruction
                    .operands
                    .split_once(", ")
                    .is_some_and(|(_, symbol)| symbol == area_symbol)
        })
        .expect("the phrase reads the session's area binding");
    assert!(!view.functions[area_init.code].in_phrase);
    assert_eq!(
        global_instruction.target_fn,
        Some(area_init.code),
        "the global instruction links to the exact folded initializer"
    );
    assert_eq!(
        view.functions[view.entry].symbol.as_deref(),
        Some("Repl.View.it")
    );
}
