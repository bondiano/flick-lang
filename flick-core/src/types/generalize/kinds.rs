//! The kinds of the variables a type infers: what each position it takes
//! says a row or capture variable is.

use std::collections::HashMap;

use crate::types::Checker;
use crate::types::classes::capability::capability_class;
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::ty::Type;

/// The kinds of the parameters of a type constructor, by its definition.
pub(in crate::types) fn param_kinds(checker: &Checker<'_>, head: &Type) -> Vec<Kind> {
    let Type::Con { module, name } = head else {
        return Vec::new();
    };
    if capability_class(module, name).is_some() {
        return Vec::new();
    }
    let mut kinds = Vec::new();
    let mut kind = checker.env.type_def(module, name).map(|d| &d.kind);
    while let Some(Kind::Arrow(param, result)) = kind {
        kinds.push((**param).clone());
        kind = Some(result);
    }
    kinds
}

/// Records kind evidence in the original preorder, keeping the last kind
/// assigned to each root. Roots without evidence have kind `Type`.
pub(in crate::types) fn kinds_of(
    ty: &Type,
    params: &dyn Fn(&Type) -> Vec<Kind>,
) -> HashMap<u32, Kind> {
    let mut kinds = HashMap::new();
    let mut remember = |t: &Type, kind: Kind| {
        row_metas(t, &mut |root| {
            if kind == Kind::Type {
                kinds.remove(&root);
            } else {
                kinds.insert(root, kind.clone());
            }
        });
    };
    ty.visit(&mut |t| match t {
        Type::Record(row) => {
            if let Some(tail) = row.tail.as_deref() {
                remember(tail, Kind::Row(Box::new(Kind::Type)));
            }
        }
        Type::Captured { captures, .. } | Type::Bounded { captures, .. } => {
            remember(captures, Kind::CaptureRow);
        }
        Type::Fun {
            effects: Some(e), ..
        } => {
            // At this arrow a root shared by both rows is a service root.
            remember(&e.errors, Kind::ErrorRow);
            remember(&e.services, Kind::ServiceRow);
            if let Some(provides) = &e.provides {
                remember(provides, Kind::ServiceRow);
            }
        }
        Type::App { .. } => {
            let (head, args) = t.spine();
            let rows: Vec<Kind> = if head.is_lang(Lang::Eff) {
                vec![Kind::ServiceRow, Kind::ErrorRow]
            } else if head.is_lang(Lang::Layer) {
                vec![Kind::ServiceRow, Kind::ErrorRow, Kind::ServiceRow]
            } else {
                params(head)
            };
            for (arg, row) in args.iter().zip(rows) {
                if !matches!(row, Kind::Meta(_)) {
                    remember(arg, row);
                }
            }
        }
        _ => {}
    });
    kinds
}

/// The root of an argument or leaves of its row expression. The types of
/// row entries are visited separately as children of the enclosing type.
pub(super) fn row_metas(ty: &Type, f: &mut impl FnMut(u32)) {
    match ty {
        Type::Meta(meta) => {
            if let Some(root) = meta.inference_type_root() {
                f(root);
            }
        }
        Type::Row(row) => {
            if let Some(tail) = row.tail.as_deref() {
                row_metas(tail, f);
            }
        }
        Type::Union(a, b) => {
            row_metas(a, f);
            row_metas(b, f);
        }
        Type::Without { row, .. } => row_metas(row, f),
        _ => {}
    }
}
