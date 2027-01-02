//! What the code of another module reads of a module: its declarations and
//! the signatures of its items, without the bodies it never looks into and
//! without places in the source.

use std::collections::BTreeMap;

use flick_ir::{
    Exported, Exports, Expr, ExprKind, FileId, Item, ItemKind, Lit, Module, ParamOwnership,
    ResultOwnership, Span,
};

use super::schema_resolve::global_call;

/// `module` with only what the code of another module reads; that of a release
/// build also reads what its functions do with their arguments, if `release`.
pub fn outline(module: Module, release: bool) -> Module {
    let mut outline = Module {
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        exports: Exports {
            values: (module.exports.values.into_iter())
                .filter(|_| release)
                .filter_map(ownership_alone)
                .collect(),
            ..Exports::default()
        },
        ..module
    };
    outline.items.iter_mut().for_each(item);
    let nowhere = Span::new(FileId::new(0), 0, 0);
    outline.each_span_mut(&mut |span| *span = nowhere);
    outline
}

/// `value` with its ownership summary, if that says more than none does.
fn ownership_alone(value: Exported) -> Option<Exported> {
    let summary = value.ownership?;
    let telling = summary.result != ResultOwnership::SharedOrUnknown
        || !summary.required_capabilities.is_empty()
        || (summary.params.iter()).any(|param| *param != ParamOwnership::default());
    telling.then_some(Exported {
        name: value.name,
        sync: None,
        projection: None,
        ownership: Some(summary),
    })
}

fn item(item: &mut Item) {
    match &mut item.kind {
        ItemKind::Value { dicts, body, .. } => match body.kind {
            ExprKind::Lambda { .. } => function(body),
            ExprKind::Dicts(..) if !dicts.is_empty() => {}
            _ if dicts.is_empty() && stands_for_more(body) => {}
            _ => leave_out(body),
        },
        ItemKind::Instance { methods, .. } => {
            for (_, method) in methods {
                match method.kind {
                    ExprKind::Lambda { .. } => function(method),
                    ExprKind::Global { .. } => {}
                    _ => leave_out(method),
                }
            }
        }
        _ => {}
    }
}

/// Whether the user of a value reads its body: an alias is followed to what it
/// names, and a schema or a codec is compiled for the type it describes.
fn stands_for_more(body: &Expr) -> bool {
    global_call(body)
        .is_some_and(|(module, _, args)| args.is_empty() || matches!(module, "Schema" | "Codec"))
}

/// Leaves the body of a function out, but not of one that may be a test or a
/// default of an `Option`, which a call is compiled without.
fn function(lambda: &mut Expr) {
    if let ExprKind::Lambda { params, body } = &mut lambda.kind
        && !(params.len() <= 2 && tells_options(body))
    {
        leave_out(body);
    }
}

fn tells_options(body: &Expr) -> bool {
    match &body.kind {
        ExprKind::Not(inner) => matches!(&inner.kind, ExprKind::App { func, .. }
            if matches!(func.kind, ExprKind::Global { .. })),
        ExprKind::Match(_, arms) => {
            arms.len() == 2
                && (arms.iter())
                    .all(|arm| matches!(arm.body.kind, ExprKind::Lit(_) | ExprKind::Local(_)))
        }
        _ => false,
    }
}

fn leave_out(body: &mut Expr) {
    body.kind = ExprKind::Lit(Lit::Unit);
}
