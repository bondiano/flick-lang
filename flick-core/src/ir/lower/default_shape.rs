//! Compiler-generated structural `Default` instances for tuples and closed
//! records. Each instance takes the component `Default` dictionaries in order
//! and constructs the tuple or record from their `default` values.

use std::collections::BTreeMap;

use crate::ir::{Expr, ExprKind, Item, ItemKind};
use crate::source::Span;
use crate::types::DefaultShape;
use crate::types::lang::{self, Lang};
use flick_ir::{Dict, InstanceInfo};

pub(super) fn extend_items(
    module: &str,
    shapes: &BTreeMap<String, DefaultShape>,
    span: Span,
    items: &mut Vec<Item>,
) {
    for (name, shape) in shapes {
        items.push(instance(module, name, shape, span));
    }
}

fn instance(module: &str, name: &str, shape: &DefaultShape, span: Span) -> Item {
    let at = |kind| Expr::new(kind, span);
    let field_default = |param: &str| {
        at(ExprKind::Method {
            dict: Dict::Given(param.to_owned()),
            name: "default".into(),
            type_args: Vec::new(),
        })
    };
    let (context, body) = match shape {
        DefaultShape::Tuple(arity) => {
            let params: Vec<String> = (0..*arity).map(|i| format!("$d{i}")).collect();
            let items: Vec<Expr> = params.iter().map(|p| field_default(p)).collect();
            (params, at(ExprKind::Tuple(items)))
        }
        DefaultShape::Record(labels) => {
            let params: Vec<String> = (0..labels.len()).map(|i| format!("$d{i}")).collect();
            let fields: Vec<(String, Expr)> = labels
                .iter()
                .zip(&params)
                .map(|(label, param)| (label.clone(), field_default(param)))
                .collect();
            (params, at(ExprKind::Record(fields)))
        }
    };
    let class = lang::item(Lang::DefaultClass);
    let info = InstanceInfo {
        module: module.to_owned(),
        name: name.to_owned(),
        class: (class.module.clone(), class.name.clone()),
        span: (span.start, span.end),
        context,
        supers: Vec::new(),
        derived: None,
        defaults: Vec::new(),
        generic: None,
        enumerates: None,
    };
    Item {
        kind: ItemKind::Instance {
            info: Box::new(info),
            methods: vec![("default".into(), body)],
        },
        span,
    }
}
