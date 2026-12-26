use super::*;
use crate::repl::Session;

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn vm_release_respects_optimize_none_beside_optimized_functions() {
    assert_vm_optimize_modes(
        memory::DebugFunctionKind::Entry,
        r"@optimize(none)
inspect : { a : Int; score : Int } -> Int
let inspect row = row.score + (1 + 2)

@optimize(speed)
fast : { a : Int; score : Int } -> Int
let fast row = row.score + (1 + 2)

@optimize(size)
compact : { a : Int; score : Int } -> Int
let compact row = row.score + (1 + 2)

ordinary : { a : Int; score : Int } -> Int
let ordinary row = row.score + (1 + 2)
",
    );
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn vm_escaping_lambdas_inherit_their_owners_optimize_mode() {
    // Returning the closure in a record keeps it separate from its owner.
    // Only the captured row's reader contains the field access and addition.
    assert_vm_optimize_modes(
        memory::DebugFunctionKind::Lambda,
        r"@optimize(none)
inspect : { a : Int; score : Int } -> { run : Int -> Int }
let inspect row = { run = fun x -> row.score + x + (1 + 2) }

@optimize(speed)
fast : { a : Int; score : Int } -> { run : Int -> Int }
let fast row = { run = fun x -> row.score + x + (1 + 2) }

@optimize(size)
compact : { a : Int; score : Int } -> { run : Int -> Int }
let compact row = { run = fun x -> row.score + x + (1 + 2) }

ordinary : { a : Int; score : Int } -> { run : Int -> Int }
let ordinary row = { run = fun x -> row.score + x + (1 + 2) }
",
    );
}

#[cfg(not(target_arch = "wasm32"))]
fn assert_vm_optimize_modes(kind: memory::DebugFunctionKind, source: &str) {
    use crate::ir::Lit;
    use memory::{Instruction, Operation};

    let mut session = Session::new();
    let accepted = session
        .enter(source)
        .expect("checked function declarations");
    let entries = accepted.phrase.value_globals();
    assert_eq!(entries.len(), 4);
    for release in [false, true] {
        for lowered in [
            lower_compilation(&accepted.compilation, &entries, release),
            lower_compilation_for_vm_run(&accepted.compilation, &entries, release, false),
        ] {
            let program = lowered.expect("VM lowering").program;
            assert_eq!(memory::validate_program(&program), Ok(()));
            for entry in &entries {
                let mut matching = program
                    .debug
                    .functions
                    .iter()
                    .filter(|(_, f)| f.name == *entry && f.kind == kind);
                let (&code, _) = matching.next().expect("named VM function");
                assert!(matching.next().is_none(), "multiple {kind:?} for {entry:?}");
                let mut reads = Vec::new();
                let mut literals = Vec::new();
                for instruction in &program.functions[&code].body.instructions {
                    if let Instruction::Let { value, .. } = instruction {
                        match value {
                            Operation::Field { field, .. } if field == "score" => reads.push(None),
                            Operation::FieldSlot { field, slot, .. } if field == "score" => {
                                reads.push(Some(*slot));
                            }
                            Operation::Literal(Lit::Int(n)) => literals.push(*n),
                            _ => {}
                        }
                    }
                }
                // Constant folding happens in portable IR. Slot selection is
                // a separate decision made by the VM's own memory lowering.
                if release && entry.name != "inspect" {
                    assert_eq!(reads, [Some(1)], "{entry:?}");
                    assert_eq!(literals, [3], "{entry:?}");
                } else {
                    assert_eq!(reads, [None], "{entry:?}");
                    assert_eq!(literals, [1, 2], "{entry:?}");
                }
            }
        }
    }
}

#[test]
fn repl_simple_expr_loads_only_minimal_builtin_subset() {
    let mut session = Session::new();
    let accepted = session.enter("1 + 1").expect("1 + 1 checks");
    let names = reachable_builtin_names_for_compilation(&accepted.compilation);
    assert!(
        names.len() < 40,
        "expected minimal builtin closure for `1 + 1`, got {} modules: {names:?}",
        names.len()
    );
    for core_mod in ["Prelude", "Instances", "Int", "Option", "Result", "String"] {
        assert!(
            names.iter().any(|n| n == core_mod),
            "expected core module `{core_mod}` in {names:?}"
        );
    }
    for heavy_mod in [
        "Sql",
        "Json",
        "Ui",
        "Arbitrary",
        "Schema",
        "Http.Server",
        "Cron",
        "Crypto",
        "Channel",
        "Stream",
        "Schedule",
    ] {
        assert!(
            !names.iter().any(|n| n == heavy_mod),
            "unrelated module `{heavy_mod}` should not be loaded for `1 + 1`: {names:?}"
        );
    }
    let entries = accepted.phrase.value_globals();
    let lowered = lower_compilation(&accepted.compilation, &entries, false)
        .expect("minimal builtin closure lowers `1 + 1`");
    assert!(!lowered.program.functions.is_empty());
}

#[test]
fn repl_demand_driven_lowering_handles_stdlib_modules() {
    let mut session = Session::new();
    session.enter("import List").expect("List imports");
    let accepted = session
        .enter("List.map (+ 1) [1, 2, 3]")
        .expect("List.map checks");
    let entries = accepted.phrase.value_globals();
    let lowered = lower_compilation(&accepted.compilation, &entries, false)
        .expect("List.map lowers with demand-driven builtins");
    assert!(!lowered.program.functions.is_empty());
}

#[test]
fn repl_string_to_lower_lowers_with_demand_driven_builtins() {
    let mut session = Session::new();
    session.enter("import String").expect("String imports");
    let accepted = session
        .enter("String.to_lower \"ABC\"")
        .expect("String.to_lower checks");
    let entries = accepted.phrase.value_globals();
    let lowered = lower_compilation(&accepted.compilation, &entries, false)
        .expect("String.to_lower lowers with demand-driven builtins");
    assert!(!lowered.program.functions.is_empty());
}

#[test]
fn repl_combiner_bigint_max_lowers_with_demand_driven_builtins() {
    let mut session = Session::new();
    session.enter("import Combiner").expect("Combiner imports");
    let accepted = session
        .enter("Combiner.combine Combiner.bigint_max 1n 2n")
        .expect("Combiner.combine Combiner.bigint_max checks");
    let entries = accepted.phrase.value_globals();
    let lowered = lower_compilation(&accepted.compilation, &entries, false)
        .expect("Combiner.combine Combiner.bigint_max lowers with demand-driven builtins");
    assert!(!lowered.program.functions.is_empty());
}

#[test]
fn repl_schema_redacted_and_datetime_lower_with_demand_driven_builtins() {
    for (module, expr) in [
        ("Schema", "Schema.redacted Schema.string"),
        ("DateTime", "DateTime.from_epoch_seconds 0.0"),
        ("BigDecimal", "BigDecimal.from_integer 42n"),
    ] {
        let mut session = Session::new();
        (session.enter(&format!("import {module}")))
            .unwrap_or_else(|e| panic!("{module} failed to import: {e:?}"));
        let accepted = session
            .enter(expr)
            .unwrap_or_else(|e| panic!("{expr} failed to check: {e:?}"));
        let entries = accepted.phrase.value_globals();
        let lowered = lower_compilation(&accepted.compilation, &entries, false)
            .unwrap_or_else(|e| panic!("{expr} failed to lower: {e}"));
        assert!(!lowered.program.functions.is_empty(), "{expr}");
    }
}

/// A host prepares the built-ins before its first phrase; a plain phrase
/// must find every module it reaches among them.
#[test]
fn a_plain_phrase_reaches_only_prepared_builtins() {
    let steps = CORE_SEED_BUILTINS.len();
    assert!((0..steps).all(prepare_builtin), "each is a built-in module");
    assert!(!prepare_builtin(steps));
    let mut session = Session::new();
    let accepted = session.enter("1 + 2").expect("1 + 2 checks");
    let reached = reachable_builtin_names_for_compilation(&accepted.compilation);
    let missing: Vec<&String> = (reached.iter())
        .filter(|name| !CORE_SEED_BUILTINS.contains(&name.as_str()))
        .collect();
    assert!(missing.is_empty(), "not prepared: {missing:?}");
}

#[test]
fn typed_memory_lowering_matches_vm_program_and_preserves_signatures() {
    let mut session = Session::new();
    let accepted = session
        .enter(
            r"add : Int -> Int -> Int
let add x y = x + y

choose : Bool -> Int -> Option Int
let choose flag v = if flag then Some v else None

make_adder : Int -> (Int -> Int)
let make_adder k = fun x -> x * x + k
",
        )
        .expect("typed functions check");
    let entries = accepted.phrase.value_globals();
    assert_eq!(entries.len(), 3);

    let vm_lowered =
        lower_compilation(&accepted.compilation, &entries, false).expect("VM lowering");
    let typed_64 = lower_compilation_typed(
        &accepted.compilation,
        &entries,
        false,
        memory::TargetMemoryProfile::target_64(),
    )
    .expect("typed 64-bit lowering");
    let typed_32 = lower_compilation_typed(
        &accepted.compilation,
        &entries,
        false,
        memory::TargetMemoryProfile::target_32(),
    )
    .expect("typed 32-bit lowering");

    // Pre-target Memory IR is identical across VM and component views.
    assert_eq!(typed_64.typed.program, vm_lowered.program);
    assert_eq!(typed_32.typed.program, vm_lowered.program);
    assert_eq!(
        memory::validate_typed_memory_program(&typed_64.typed),
        Ok(())
    );
    assert_eq!(
        memory::validate_typed_memory_program(&typed_32.typed),
        Ok(())
    );

    let add_name = entries
        .iter()
        .find(|n| n.name == "add")
        .expect("add global");
    let add_ty = typed_64
        .typed
        .global_type(add_name)
        .expect("checked signature for add");
    assert_eq!(
        add_ty.to_string(),
        "Prelude.Int -> Prelude.Int -> Prelude.Int"
    );

    let add_entry_code = typed_64
        .typed
        .code_identities
        .iter()
        .find(|(_, id)| id.owner == *add_name && id.kind == memory::DebugFunctionKind::Entry)
        .map(|(&code, _)| code)
        .expect("entry CodeId for add");
    let entry_sig = typed_64
        .typed
        .signatures
        .get(&add_entry_code)
        .expect("signature for add entry code");
    assert_eq!(entry_sig.params.len(), 2);
    assert_eq!(
        entry_sig.params[1]
            .ty
            .as_ref()
            .map(ToString::to_string)
            .as_deref(),
        Some("Prelude.Int")
    );
    assert_eq!(
        entry_sig
            .result
            .as_ref()
            .map(ToString::to_string)
            .as_deref(),
        Some("Prelude.Int -> Prelude.Int")
    );
}
