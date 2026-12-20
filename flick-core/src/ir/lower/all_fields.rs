//! A closed shape supplies one ordinary instance of `Record.AllFields`.
//! Its arguments carry the predicate's dictionaries in canonical label order.

use crate::ir::{Expr, ExprKind, Item, ItemKind, Lit, Param, Pat, Stage};
use crate::resolve::Module;
use crate::source::Span;
use crate::types::lang::{self, Lang};
use flick_ir::{Dict, InstanceInfo};

/// The span of the whole module, which anchors the instances generated for it.
/// The tree of an inline module with generated code can list its tokens out of
/// source order, so its first start may lie past its last end.
pub(super) fn root_span(module: &Module<'_>) -> Span {
    let (first, last) = module.tree.range();
    Span::new(module.file, first.min(last), first.max(last))
}

pub(super) fn instance(module: &str, name: &str, labels: &[String], span: Span) -> Item {
    let at = |kind| Expr::new(kind, span);
    let local = |name: &str| at(ExprKind::Local(name.to_owned()));
    let apply = |func, arg| {
        at(ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        })
    };
    let results = labels.iter().map(|label| {
        let visitor = at(ExprKind::Dicts(
            Box::new(local("visit")),
            vec![Dict::Given(label.clone())],
        ));
        let field = local("record").read_field(label.clone(), span);
        apply(
            apply(visitor, at(ExprKind::Lit(Lit::String(label.clone())))),
            field,
        )
    });
    let params = [
        Pat::Wild,
        Pat::Bind("visit".into()),
        Pat::Bind("record".into()),
    ]
    .map(|pat| Param {
        pat,
        stage: Stage::Pure,
        ty: None,
        binder_types: Vec::new(),
    });
    let method = at(ExprKind::Lambda {
        params: params.into(),
        body: Box::new(at(ExprKind::List(results.collect()))),
    });
    let class = lang::item(Lang::AllFields);
    let info = InstanceInfo {
        module: module.to_owned(),
        name: name.to_owned(),
        class: (class.module.clone(), class.name.clone()),
        span: (span.start, span.end),
        context: labels.to_vec(),
        supers: Vec::new(),
        derived: None,
        defaults: Vec::new(),
        generic: None,
        enumerates: None,
    };
    Item {
        kind: ItemKind::Instance {
            info: Box::new(info),
            methods: vec![("map_fields".into(), method)],
        },
        span,
    }
}
