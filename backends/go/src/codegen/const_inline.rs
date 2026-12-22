//! Inlines optimizer-hoisted `$c_*` constants whose Go representation is
//! already an allocation-free stack value (`Opt` or closed value `Adt`).

use std::borrow::Cow;
use std::collections::HashMap;

use flick_ir::{Expr, ExprKind, ItemKind, Module};

use super::go_type;

/// Inlines optimizer-hoisted `$c_*` constants whose Go representation is already
/// an allocation-free stack value (`Opt` or closed value `Adt`), keeping
/// heap-allocated `*flickrt.Data` constants hoisted as package variables.
pub(super) fn inline_value_hoisted_constants<'a>(
    module: &'a Module,
    lang: &flick_backend_support::Known<'_>,
    decls: &go_type::TypeDecls<'_>,
) -> Cow<'a, Module> {
    let mut inlinable: HashMap<&str, &Expr> = HashMap::new();
    for item in &module.items {
        if let ItemKind::Value {
            name,
            dicts,
            ty,
            body,
            ..
        } = &item.kind
            && name.starts_with("$c_")
            && dicts.is_empty()
            && match go_type::GoType::of(lang, decls, ty.as_deref().or(body.ty.as_deref())) {
                Some(go_type::GoType::Opt(_)) => true,
                Some(go_type::GoType::Adt(s)) => {
                    !s.is_pointer() || matches!(body.kind, ExprKind::Con(_))
                }
                _ => false,
            }
        {
            inlinable.insert(name.as_str(), body);
        }
    }
    if inlinable.is_empty() {
        return Cow::Borrowed(module);
    }
    let replacements: HashMap<String, Expr> = inlinable
        .into_iter()
        .map(|(k, v)| (k.to_owned(), v.clone()))
        .collect();
    let mod_name = module.name.clone();
    let mut cloned = module.clone();
    for item in &mut cloned.items {
        match &mut item.kind {
            ItemKind::Value { name, body, .. } => {
                if !replacements.contains_key(name) {
                    replace_local_globals(body, &mod_name, &replacements);
                }
            }
            ItemKind::Destructure { body, .. } => {
                replace_local_globals(body, &mod_name, &replacements);
            }
            ItemKind::Instance { methods, .. } => {
                for (_, m) in methods {
                    replace_local_globals(m, &mod_name, &replacements);
                }
            }
            ItemKind::Foreign(f) => {
                if let Some(catch) = &mut f.catch {
                    replace_local_globals(catch, &mod_name, &replacements);
                }
            }
            ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }
    Cow::Owned(cloned)
}

fn replace_local_globals(e: &mut Expr, module: &str, replacements: &HashMap<String, Expr>) {
    let mut stack = vec![e];
    let mut children = Vec::new();
    while let Some(cur) = stack.pop() {
        if let ExprKind::Global {
            module: m, name, ..
        } = &cur.kind
            && m == module
            && let Some(val) = replacements.get(name)
        {
            let mut copy = val.clone();
            copy.span = cur.span;
            if copy.ty.is_none() {
                copy.ty.clone_from(&cur.ty);
            }
            *cur = copy;
            continue;
        }
        cur.each_child_mut(&mut |c| children.push(c));
        stack.extend(children.drain(..).rev());
    }
}
