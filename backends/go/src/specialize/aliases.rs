//! Instances that only name another function: the code of a module names that
//! one itself. What compiles a library function in a way of its own knows it
//! by its name, and an instance belongs to whatever module uses it.

use std::collections::HashMap;

use flick_ir::{ExprKind, InlineHint, Item, ItemKind};

use super::one_module::is_instance;

/// Makes the code of `staged`, the items of `module` with their names, name
/// what its aliases among the instances stand for.
pub(super) fn follow(staged: &mut [(String, Item)], module: &str) {
    let aliases: HashMap<String, ExprKind> = (staged.iter())
        .filter(|(name, _)| is_instance(name))
        .filter_map(|(name, item)| Some((name.clone(), stands_for(item)?.clone())))
        .collect();
    if aliases.is_empty() {
        return;
    }
    let target = |kind: &ExprKind| match kind {
        ExprKind::Global {
            module: m, name, ..
        } if m == module => aliases.get(name),
        _ => None,
    };
    for (_, item) in staged {
        item.each_body_mut(&mut |body| {
            body.walk_preorder_mut(&mut |e| {
                // an alias of itself, which the checker refuses, would not end
                for _ in 0..aliases.len() {
                    let Some(named) = target(&e.kind) else {
                        break;
                    };
                    e.kind = named.clone();
                }
            });
        });
    }
}

fn stands_for(item: &Item) -> Option<&ExprKind> {
    match &item.kind {
        ItemKind::Value {
            dicts,
            inline,
            body,
            ..
        } if dicts.is_empty() && *inline != Some(InlineHint::Never) => {
            matches!(body.kind, ExprKind::Global { .. }).then_some(&body.kind)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use flick_ir::{Expr, FileId, Span};

    use super::*;

    fn named(name: &str, module: &str, other: &str) -> (String, Item) {
        let span = Span::new(FileId::new(0), 0, 0);
        let global = ExprKind::Global {
            module: module.into(),
            name: other.into(),
            type_args: vec![],
        };
        let kind = ItemKind::Value {
            name: name.into(),
            type_params: vec![],
            dicts: vec![],
            dict_constraints: vec![],
            ty: None,
            inline: None,
            optimize: None,
            body: Expr::new(global, span),
        };
        (name.into(), Item { kind, span })
    }

    #[test]
    fn code_names_what_an_alias_among_the_instances_stands_for() {
        let mut staged = [
            named("main", "App", "each$s_1@Stream"),
            named("each$s_1@Stream", "App", "map$s_2@Stream"),
            named("map$s_2@Stream", "Stream.Core", "map"),
            named("kept", "App", "main"),
        ];
        follow(&mut staged, "App");
        let of = |at: usize| match stands_for(&staged[at].1) {
            Some(ExprKind::Global { module, name, .. }) => format!("{module}.{name}"),
            _ => String::new(),
        };
        assert_eq!(of(0), "Stream.Core.map");
        // not an instance: others may know it by its name
        assert_eq!(of(3), "App.main");
    }
}
