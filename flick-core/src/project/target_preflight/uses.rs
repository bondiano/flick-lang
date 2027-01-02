//! What environment preflight and pruning read of a module of the project,
//! apart from its IR: for each item, the names it defines and those its
//! bodies use. A module that did not change keeps its summary, so a build
//! walks the IR of the modules it lowered anew only. The walk that explains a
//! problem still reads the IR.

use serde::{Deserialize, Serialize};

use super::gated::needs_adapter;
use super::locals::{deferred_local, reachable_block_stmts};
use super::refs::{Reference, collect_expr_references, collect_item_references};
use crate::ir::{Expr, ExprKind, Item, ItemKind, Module, reach};
use crate::types::ConName;

/// The items of a module, in its order.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct ModuleUses {
    pub(super) items: Box<[ItemUses]>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct ItemUses {
    pub(super) names: Box<[ConName]>,
    pub(super) uses: Box<[Use]>,
    /// The uses of local functions nothing reaches.
    pub(super) dead: Box<[Use]>,
    /// The services its bodies perform, as `Module.Service`.
    pub(super) performs: Box<[ConName]>,
    /// Whether only the Effect adapter implements it.
    pub(super) adapter: bool,
    /// Whether it can run something when its module loads.
    pub(super) eager: bool,
    pub(super) instance: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub(super) enum Use {
    Value(ConName, ConName),
    Module(ConName),
    Constructor(ConName, ConName),
}

impl ModuleUses {
    pub(crate) fn of(module: &Module) -> Self {
        Self {
            items: module.items.iter().map(ItemUses::of).collect(),
        }
    }
}

impl ItemUses {
    fn of(item: &Item) -> Self {
        let mut uses = Vec::new();
        collect_item_references(item, true, None, 0, None, &mut uses);
        let mut dead = Vec::new();
        let mut performs = Vec::new();
        item.each_body(&mut |body| {
            dead_references(body, &mut dead);
            performed(body, &mut performs);
        });
        performs.sort_unstable();
        performs.dedup();
        Self {
            names: (reach::defined(item).iter())
                .map(|name| name.as_str().into())
                .collect(),
            uses: each_once(uses),
            dead: each_once(dead),
            performs: performs.into(),
            adapter: matches!(&item.kind, ItemKind::Foreign(foreign) if needs_adapter(foreign)),
            eager: is_eager(item),
            instance: matches!(item.kind, ItemKind::Instance { .. }),
        }
    }
}

fn each_once(references: Vec<Reference>) -> Box<[Use]> {
    let mut uses: Vec<_> = (references.into_iter())
        .map(|reference| match reference {
            Reference::Value { key, .. } => {
                Use::Value(key.0.as_str().into(), key.1.as_str().into())
            }
            Reference::ModuleOnly { module, .. } => Use::Module(module.as_str().into()),
            Reference::Constructor { module, symbol, .. } => {
                Use::Constructor(module.as_str().into(), symbol.as_str().into())
            }
        })
        .collect();
    uses.sort_unstable();
    uses.dedup();
    uses.into()
}

/// The references of each local function of `expr` nothing reaches.
fn dead_references(expr: &Expr, out: &mut Vec<Reference>) {
    if let ExprKind::Block(stmts, result) = &expr.kind {
        for (stmt, active) in stmts.iter().zip(reachable_block_stmts(stmts, result)) {
            if !active && let Some((_, _, value)) = deferred_local(stmt) {
                collect_expr_references(value, &|_| None, 0, None, out);
            }
        }
    }
    expr.each_child(&mut |child| dead_references(child, out));
}

fn performed(expr: &Expr, out: &mut Vec<ConName>) {
    if let ExprKind::Perform { effect, .. } = &expr.kind {
        out.push(effect.as_str().into());
    }
    expr.each_child(&mut |child| performed(child, out));
}

/// Whether loading the module of `item` runs a part of it.
fn is_eager(item: &Item) -> bool {
    let runs = |body: &Expr| {
        !matches!(
            body.kind,
            ExprKind::Lambda { .. }
                | ExprKind::Task(_)
                | ExprKind::Abstract(..)
                | ExprKind::Global { .. }
        )
    };
    match &item.kind {
        ItemKind::Value { dicts, body, .. } => dicts.is_empty() && runs(body),
        ItemKind::Destructure { .. } => true,
        ItemKind::Instance { info, methods } => {
            info.context.is_empty() && methods.iter().any(|(_, body)| runs(body))
        }
        _ => false,
    }
}
