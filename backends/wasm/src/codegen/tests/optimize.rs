use flick_backend::Profile;
use flick_ir::OptimizeMode;

use super::*;
use crate::component::apply_profile;

#[test]
fn release_optimizes_only_the_requested_wasm_bodies() {
    let unary = |body| lambda(vec![parameter("x", int())], body);
    // The helper is too big for cheap inlining. Its six uses of x cost
    // more code than a call, even after the adjacent constant is folded.
    let six = unary((1..6).fold(local("x"), |sum, _| add(sum, local("x"))));
    let helper = expr(
        ExprKind::Global {
            module: "Example".into(),
            name: "six".into(),
            type_args: vec![],
        },
        six.ty.clone().expect("helper type"),
    );
    let literal = |n| expr(ExprKind::Lit(Lit::Int(n)), int());
    let caller = unary(add(
        call(helper, local("x"), int()),
        add(literal(1), literal(2)),
    ));
    let mut ir = program(vec![
        ("speed", caller.clone()),
        ("size", caller.clone()),
        ("none", caller.clone()),
        ("ordinary", caller),
        ("six", six),
    ]);
    let modes = [OptimizeMode::Speed, OptimizeMode::Size, OptimizeMode::None];
    for (item, mode) in ir.modules[0].items.iter_mut().zip(modes) {
        let ItemKind::Value { optimize, .. } = &mut item.kind else {
            unreachable!();
        };
        *optimize = Some(mode);
    }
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
