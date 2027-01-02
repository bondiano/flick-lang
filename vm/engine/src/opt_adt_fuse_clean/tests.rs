use flick_core::types::Constructor;

use super::super::opt_pc::collect_target_counts;
use super::{Instr, Pat, Rep, collect_jump_targets, forwarded_unpack};

fn err(object: usize, then_pc: usize) -> Instr {
    let con = Constructor {
        module: "Prelude".into(),
        ty: "Result".into(),
        name: "Err".into(),
        arity: 1,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![],
        type_args: vec![],
    };
    Instr::MatchBranch {
        object,
        pattern: Box::new(Pat::Con(con, vec![Pat::Wild])),
        then_pc,
        else_pc: 6,
    }
}

fn forwarded() -> Vec<Instr> {
    vec![
        err(0, 1),
        Instr::Move { dst: 1, src: 0 },
        Instr::Jump { target: 3 },
        err(1, 4),
        Instr::ProjectOwned {
            dst: 2,
            object: 1,
            field: 0,
        },
        Instr::Return { value: 2 },
        Instr::MatchFail,
    ]
}

fn unpack(code: &[Instr], fallback: Option<usize>) -> Option<(Instr, usize)> {
    let mut slow = vec![false; code.len()];
    if let Some(pc) = fallback {
        slow[pc] = true;
    }
    forwarded_unpack(
        code,
        0,
        &collect_jump_targets(code),
        &collect_target_counts(code),
        &slow,
    )
}

#[test]
fn the_forwarded_cell_is_unpacked_at_the_original_tag_test() {
    assert!(matches!(
        unpack(&forwarded(), None),
        Some((
            Instr::ProjectOwned {
                dst: 2,
                object: 0,
                field: 0
            },
            5
        ))
    ));
}

#[test]
fn shared_entries_slow_paths_and_live_slots_prevent_forwarding() {
    for pc in 0..=5 {
        assert!(unpack(&forwarded(), Some(pc)).is_none());
    }
    for target in [1, 2] {
        let mut code = forwarded();
        code[6] = Instr::Jump { target };
        assert!(unpack(&code, None).is_none());
    }
    for value in [0, 1] {
        let mut code = forwarded();
        code[5] = Instr::Return { value };
        assert!(unpack(&code, None).is_none());
    }
}
