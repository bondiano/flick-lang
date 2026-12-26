use flick_backend::Profile;
use flick_ir::OptimizeMode;

use super::*;
use crate::component::apply_profile;

fn unary(body: Expr) -> Expr {
    lambda(vec![parameter("x", int())], body)
}

fn set_modes(ir: &mut Program, modes: &[OptimizeMode]) {
    for (item, &mode) in ir.modules[0].items.iter_mut().zip(modes) {
        let ItemKind::Value { optimize, .. } = &mut item.kind else {
            unreachable!();
        };
        *optimize = Some(mode);
    }
}

fn call_with_x(name: &str, function: &Expr) -> Expr {
    let target = expr(
        ExprKind::Global {
            module: "Example".into(),
            name: name.into(),
            type_args: vec![],
        },
        function.ty.clone().expect("helper type"),
    );
    call(target, local("x"), int())
}

#[test]
fn release_optimizes_only_the_requested_wasm_bodies() {
    // The helper is too big for cheap inlining. Its six uses of x cost
    // more code than a call, even after the adjacent constant is folded.
    let six = unary((1..6).fold(local("x"), |sum, _| add(sum, local("x"))));
    let literal = |n| expr(ExprKind::Lit(Lit::Int(n)), int());
    let caller = unary(add(call_with_x("six", &six), add(literal(1), literal(2))));
    let mut ir = program(vec![
        ("speed", caller.clone()),
        ("size", caller.clone()),
        ("none", caller.clone()),
        ("ordinary", caller),
        ("six", six),
    ]);
    set_modes(
        &mut ir,
        &[OptimizeMode::Speed, OptimizeMode::Size, OptimizeMode::None],
    );
    let original = ir.clone();
    apply_profile(&mut ir, Profile::Debug).expect("debug");
    assert_eq!(ir, original);
    apply_profile(&mut ir, Profile::Release).expect("release");
    let items = &ir.modules[0].items;
    assert_eq!(items[2..], original.modules[0].items[2..]);
    for (item, keep_call) in items.iter().zip([false, true]) {
        let ItemKind::Value { body, .. } = &item.kind else {
            unreachable!();
        };
        assert_eq!(
            body.any_node(
                &mut |n| matches!(&n.kind, ExprKind::Global { name, .. } if name == "six")
            ),
            keep_call
        );
        assert!(body.any_node(&mut |n| matches!(n.kind, ExprKind::Lit(Lit::Int(3)))));
    }

    let names = ["speed", "size", "none", "ordinary"];
    let roots = names.map(|name| ("Example".into(), name.into()));
    super::super::check(&ir, &roots).expect("check every requested root");
    let (mut store, module) = instance_of(&ir, &roots);
    for name in names {
        let run = module
            .get_typed_func::<i32, i32>(&mut store, &format!("Example.{name}"))
            .expect("preserve the export");
        assert_eq!(run.call(&mut store, 7).expect("runtime input"), 45);
    }
}

#[test]
fn speed_keeps_a_direct_call_to_an_optimize_none_function_in_emitted_wasm() {
    let offset = |n| unary(add(local("x"), expr(ExprKind::Lit(Lit::Int(n)), int())));
    let trace = offset(1);
    let plain = offset(2);
    let run = unary(add(
        call_with_x("trace", &trace),
        call_with_x("plain", &plain),
    ));
    let mut ir = program(vec![("run", run), ("trace", trace), ("plain", plain)]);
    set_modes(&mut ir, &[OptimizeMode::Speed, OptimizeMode::None]);

    let roots = ["run", "trace", "plain"].map(|name| ("Example".into(), name.into()));
    for profile in [Profile::Debug, Profile::Release] {
        let mut program = ir.clone();
        apply_profile(&mut program, profile).expect("apply profile");
        let bytes = emit(&program, &roots).expect("emit Wasm");
        check_direct_calls(&bytes, profile);
        let mut store = Store::new(&Engine::default(), ());
        let module = wasmtime::Module::new(store.engine(), bytes).expect("valid Wasm");
        let instance = Instance::new(&mut store, &module, &[]).expect("no imports");
        let run = instance
            .get_typed_func::<i32, i32>(&mut store, "Example.run")
            .expect("run export");
        assert_eq!(run.call(&mut store, 7).expect("run"), 17);
    }
}

fn check_direct_calls(bytes: &[u8], profile: Profile) {
    use wasmparser::{Operator, Parser, Payload};

    let mut exports = BTreeMap::new();
    let mut calls = Vec::new();
    for part in Parser::new(0).parse_all(bytes) {
        match part.expect("valid section") {
            Payload::ImportSection(_) => panic!("fixture has no imports"),
            Payload::ExportSection(section) => {
                for export in section {
                    let export = export.expect("valid export");
                    exports.insert(export.name, export.index as usize);
                }
            }
            Payload::CodeSectionEntry(body) => {
                let mut targets = Vec::new();
                for op in body.get_operators_reader().expect("instructions") {
                    if let Operator::Call { function_index } = op.expect("valid instruction") {
                        targets.push(function_index as usize);
                    }
                }
                calls.push(targets);
            }
            _ => {}
        }
    }
    // Each exported scalar ABI wrapper calls its implementation. Resolve
    // those indices by name so function ordering cannot affect the test.
    let implementation = |name: &str| {
        let [target] = calls[exports[name]].as_slice() else {
            panic!("expected a direct wrapper for {name}");
        };
        *target
    };
    let run = &calls[implementation("Example.run")];
    assert!(
        run.contains(&implementation("Example.trace")),
        "{profile:?}"
    );
    assert_eq!(
        run.contains(&implementation("Example.plain")),
        profile == Profile::Debug,
        "{profile:?}"
    );
}
