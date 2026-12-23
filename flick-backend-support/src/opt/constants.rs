//! The uses of top-level literals, replaced with the literals.

use super::{atom, bodies, fold};
use crate::ir::{Expr, ExprKind, ItemKind, Module};

/// Replaces the uses of a top-level value of the module bound to a literal
/// with the literal, as `ReScript` does; `unused_items` drops it if private.
pub(super) fn constants(module: &mut Module, lang: &crate::Known<'_>, preserve_types: bool) {
    let literals: Vec<(String, Expr)> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Value {
                name, dicts, body, ..
            } if dicts.is_empty() && atom(body) && fold::constant(body, lang).is_some() => {
                Some((name.clone(), body.clone()))
            }
            _ => None,
        })
        .collect();
    if literals.is_empty() {
        return;
    }
    for item in &mut module.items {
        for body in bodies(item) {
            replace_globals(body, &module.name, &literals, preserve_types);
        }
    }
}

fn replace_globals(e: &mut Expr, module: &str, literals: &[(String, Expr)], preserve_types: bool) {
    let mut stack = vec![e];
    let mut children = Vec::new();
    while let Some(cur) = stack.pop() {
        if let ExprKind::Global {
            module: m, name, ..
        } = &cur.kind
            && m == module
            && let Some((_, value)) = literals.iter().find(|(n, _)| n == name)
        {
            let ty = preserve_types
                .then(|| cur.ty.clone().or_else(|| value.ty.clone()))
                .flatten();
            *cur = Expr::with_ty(value.kind.clone(), cur.span, ty);
            continue;
        }
        cur.each_child_mut(&mut |c| children.push(c));
        stack.extend(children.drain(..).rev());
    }
}
