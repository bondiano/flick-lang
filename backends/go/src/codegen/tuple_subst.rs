//! Substitution-invariance and recursive-alias checks for concrete Go tuples
//! and composite Go types.

use std::collections::HashSet;

use flick_backend_support::Known;
use flick_ir::{IrType, Lang};

use super::adt::AdtShape;
use super::go_type::{GoType, MAX_LAYOUT_DEPTH, TypeDecls, unfold_head};
use super::tuple::TupleShape;

pub(super) fn could_be_go_type_under_subst(
    lang: &Known,
    decls: &TypeDecls,
    ty: &IrType,
    depth: usize,
) -> bool {
    if depth > MAX_LAYOUT_DEPTH {
        return true;
    }
    let Ok(unfolded) = unfold_head(decls, ty) else {
        return true;
    };
    match &*unfolded {
        IrType::Var(_) | IrType::App { .. } | IrType::Exists { .. } | IrType::Record { .. } => true,
        IrType::Forall { constraints, .. } => constraints.is_empty(),
        IrType::Fun { .. } => false,
        IrType::Tuple(items) => TupleShape::could_be_tuple_under_subst(lang, decls, items, depth),
        IrType::Named { module, name, args } => {
            lang.is(Lang::Option, module, name)
                || lang.is(Lang::Field, module, name)
                || (lang.is(Lang::List, module, name)
                    && args.len() == 1
                    && (GoType::of_depth(lang, decls, Some(&args[0]), depth + 1).is_some()
                        || could_be_go_type_under_subst(lang, decls, &args[0], depth + 1)))
                || AdtShape::could_be_adt_under_subst(lang, decls, &unfolded)
        }
    }
}

pub(super) fn reaches_recursive_alias(decls: &TypeDecls<'_>, ty: &IrType) -> bool {
    fn is_rec_alias(decls: &TypeDecls<'_>, m: &str, n: &str) -> bool {
        fn walk(
            decls: &TypeDecls<'_>,
            t: &IrType,
            target: (&str, &str),
            seen: &mut HashSet<(String, String)>,
        ) -> bool {
            match t {
                IrType::Named { module, name, args } => {
                    if module == target.0 && name == target.1 {
                        return true;
                    }
                    if args.iter().any(|a| walk(decls, a, target, seen)) {
                        return true;
                    }
                    let Some(alias) = decls
                        .get(&(module.as_str(), name.as_str()))
                        .and_then(|info| info.decl.alias.as_deref())
                    else {
                        return false;
                    };
                    seen.insert((module.clone(), name.clone())) && walk(decls, alias, target, seen)
                }
                IrType::Var(_) => false,
                IrType::App { head, args } => {
                    walk(decls, head, target, seen)
                        || args.iter().any(|a| walk(decls, a, target, seen))
                }
                IrType::Fun { param, result, .. } => {
                    walk(decls, param, target, seen) || walk(decls, result, target, seen)
                }
                IrType::Tuple(items) => items.iter().any(|x| walk(decls, x, target, seen)),
                IrType::Record { fields, .. } => {
                    fields.iter().any(|(_, x)| walk(decls, x, target, seen))
                }
                IrType::Forall { body, .. } => walk(decls, body, target, seen),
                IrType::Exists { contract, body, .. } => {
                    walk(decls, contract, target, seen) || walk(decls, body, target, seen)
                }
            }
        }
        decls
            .get(&(m, n))
            .and_then(|info| info.decl.alias.as_deref())
            .is_some_and(|alias| walk(decls, alias, (m, n), &mut HashSet::new()))
    }

    fn scan(decls: &TypeDecls<'_>, t: &IrType, visited: &mut HashSet<(String, String)>) -> bool {
        match t {
            IrType::Named { module, name, args } => {
                if is_rec_alias(decls, module, name) || args.iter().any(|a| scan(decls, a, visited))
                {
                    return true;
                }
                let Some(alias) = decls
                    .get(&(module.as_str(), name.as_str()))
                    .and_then(|info| info.decl.alias.as_deref())
                else {
                    return false;
                };
                visited.insert((module.clone(), name.clone())) && scan(decls, alias, visited)
            }
            IrType::Var(_) => false,
            IrType::App { head, args } => {
                scan(decls, head, visited) || args.iter().any(|a| scan(decls, a, visited))
            }
            IrType::Fun { param, result, .. } => {
                scan(decls, param, visited) || scan(decls, result, visited)
            }
            IrType::Tuple(items) => items.iter().any(|x| scan(decls, x, visited)),
            IrType::Record { fields, .. } => fields.iter().any(|(_, x)| scan(decls, x, visited)),
            IrType::Forall { body, .. } => scan(decls, body, visited),
            IrType::Exists { contract, body, .. } => {
                scan(decls, contract, visited) || scan(decls, body, visited)
            }
        }
    }

    scan(decls, ty, &mut HashSet::new())
}
