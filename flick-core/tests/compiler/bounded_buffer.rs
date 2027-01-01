//! An imported Fin guarantees the lower bound. Neither it nor a static
//! capacity entitles a reader to skip the current view's upper bound.

use flick_core::ir::{BinOp, ExprKind, ItemKind, Lit, Module};
use flick_core::{build, opt};

/// Count the lower-bound and view-length comparisons, including in
/// same-module helpers. The backing list has its own access contract.
fn checks(module: &Module, entry: &str) -> (usize, usize) {
    let mut pending = vec![entry];
    let mut seen = Vec::new();
    let mut counts = (0, 0);
    while let Some(function) = pending.pop() {
        if seen.contains(&function) {
            continue;
        }
        seen.push(function);
        let body = module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Value { name, body, .. } if name == function => Some(body),
                _ => None,
            })
            .expect("buffer reader or helper");
        let mut stack = vec![body];
        while let Some(expr) = stack.pop() {
            match &expr.kind {
                ExprKind::Binary(BinOp::Lt, _, rhs) => match &rhs.kind {
                    ExprKind::Lit(Lit::Int(0)) => counts.0 += 1,
                    ExprKind::Field(_, name) if name.label == "length" => counts.1 += 1,
                    _ => {}
                },
                ExprKind::Global {
                    module: owner,
                    name,
                    ..
                } if owner == &module.name => {
                    pending.push(name);
                }
                _ => {}
            }
            expr.each_child(&mut |child| stack.push(child));
        }
    }
    counts
}

#[test]
fn bounded_reads_skip_only_the_redundant_index_check() {
    let mut buffer = build::builtin_modules()
        .iter()
        .find(|m| m.name == "Buffer")
        .expect("Buffer in std")
        .clone();
    for release in [false, true] {
        if release {
            opt::optimize(&mut buffer, &|_| true, &|_: &str, _: &str| None, &|_, _| {
                None
            });
        }
        assert_eq!(checks(&buffer, "get"), (1, 1));
        assert_eq!(checks(&buffer, "read"), (0, 1));
    }
}
