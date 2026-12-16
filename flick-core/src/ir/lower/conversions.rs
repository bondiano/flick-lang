use super::{Expr, ExprKind, Item, ItemKind};
use crate::source::Span;
use crate::types::Dict;
use crate::types::lang::{self, Lang};

/// Project the checked From method with the same dictionary parameters.
/// Its body and any local bindings remain solely in the original instance.
pub(super) fn into_companion(from: &flick_ir::InstanceInfo, name: &str, span: Span) -> Item {
    let role = lang::item(Lang::Into);
    let mut info = from.clone();
    info.class = (role.module.clone(), role.name.clone());
    name.clone_into(&mut info.name);
    let method = Expr::new(
        ExprKind::Method {
            dict: Dict::Instance {
                module: from.module.clone(),
                name: from.name.clone(),
                args: from.context.iter().cloned().map(Dict::Given).collect(),
            },
            name: lang::item(Lang::FromValue).name.clone(),
            type_args: Vec::new(),
        },
        span,
    );
    Item {
        kind: ItemKind::Instance {
            info: Box::new(info),
            methods: vec![(lang::item(Lang::IntoMethod).name.clone(), method)],
        },
        span,
    }
}
