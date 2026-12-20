use std::collections::BTreeMap;
use std::iter;

use super::{AggregatePolicy, lower_roots_for_vm};
use crate::iface::Interface;
use crate::ir::{ForeignMode, memory, tests::lower_text};

#[test]
fn host_foreign_bindings_lower_to_non_c_foreign_calls_on_vm() {
    let text = r#"module Game.Score exposing (apply_turn, pure_sum, async_bonus)

turn_bonus : { score : Int; points : Int } ->{IO} Int
foreign turn_bonus from "host" "bonus"

pure_bonus : Int -> Int
foreign pure pure_bonus from "host" "pure_bonus"

wait_bonus : Int ->{Async} Int
foreign wait_bonus from "host:game" "wait_bonus"

apply_turn : { score : Int; points : Int } ->{IO} Int
let apply_turn turn = turn.score + turn.points + turn_bonus turn

pure_sum : Int -> Int
let pure_sum x = x + pure_bonus x

async_bonus : Int ->{Async} Int
let async_bonus x = wait_bonus x
"#;
    let module = lower_text("Game.Score", text).expect("checked host foreign module");
    let roots = [
        memory::Name::new("Game.Score", "apply_turn"),
        memory::Name::new("Game.Score", "pure_sum"),
        memory::Name::new("Game.Score", "async_bonus"),
    ];
    let root_refs: Vec<&memory::Name> = roots.iter().collect();
    let program = lower_roots_for_vm(
        [&module],
        iter::empty::<&Interface>(),
        &root_refs,
        BTreeMap::new(),
        AggregatePolicy::default(),
        true,
    )
    .expect("host foreign bindings lower cleanly for VM");
    assert_eq!(memory::validate_program(&program), Ok(()));

    let mut host_calls = Vec::new();
    for func in program.functions.values() {
        for inst in &func.body.instructions {
            if let memory::Instruction::Let {
                value: memory::Operation::ForeignCall { spec, .. },
                ..
            } = inst
            {
                assert!(
                    !spec.has_native_abi(),
                    "embed host binding must not lower as native C FFI: {spec:?}"
                );
                host_calls.push((spec.from.clone(), spec.name.clone(), spec.mode));
            }
        }
    }
    host_calls.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    assert_eq!(
        host_calls,
        vec![
            (
                Some("host".to_owned()),
                "bonus".to_owned(),
                ForeignMode::Sync,
            ),
            (
                Some("host".to_owned()),
                "pure_bonus".to_owned(),
                ForeignMode::Pure,
            ),
            (
                Some("host:game".to_owned()),
                "wait_bonus".to_owned(),
                ForeignMode::Async,
            ),
        ]
    );
}
