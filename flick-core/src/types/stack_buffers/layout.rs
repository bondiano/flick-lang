//! Constant layout, alignment and `Buffer.Size` capacity validation for `Buffer.Stack`.

use std::iter;

use super::Refusal;
use crate::consteval::{self, Const};
use crate::iface::Namespace;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::ty::{Index, Type};
use crate::types::typing::Ref;

const MAX_ALIGN: u32 = 4_096;

const ELEMENTS: [(&str, u8); 7] = [
    ("u8", 1),
    ("u16", 2),
    ("u32", 4),
    ("i32", 4),
    ("i64", 8),
    ("f32", 4),
    ("f64", 8),
];

impl Checker<'_> {
    pub(super) fn validate_layout<'n>(&self, raw: &'n Node) -> Result<(u8, u32, u32), Refusal<'n>> {
        let layout = unparen(raw);
        if layout.kind != K::RecordExpr {
            return Err((
                layout,
                "a host stack buffer layout must be a record literal written in place".into(),
            ));
        }
        let field = |label: &str| {
            layout
                .nodes()
                .filter(|f| f.kind == K::RecordField)
                .find(|f| {
                    f.child_tokens()
                        .any(|t| t.kind == K::Ident && t.text(self.text) == label)
                })
                .and_then(|f| f.nodes().last())
        };
        let elem_width = field("element")
            .and_then(|e| self.arena_witness(e))
            .and_then(|w| ELEMENTS.iter().find(|(n, _)| *n == w))
            .map(|(_, w)| *w)
            .ok_or_else(|| {
                (
                    layout,
                    "a host stack buffer element must be a constant scalar witness of `Arena`"
                        .to_owned(),
                )
            })?;
        let align_i128 = field("align")
            .and_then(|a| integer(a, self.text))
            .ok_or_else(|| {
                (
                    layout,
                    "a host stack buffer alignment must be a constant integer".to_owned(),
                )
            })?;
        let align = u32::try_from(align_i128)
            .ok()
            .filter(|&a| a >= u32::from(elem_width) && a <= MAX_ALIGN && a.is_power_of_two());
        let Some(align) = align else {
            return Err((
                layout,
                format!(
                    "a host stack buffer alignment must be a power of two between {elem_width} and {MAX_ALIGN}"
                ),
            ));
        };
        let cap_node = field("capacity").ok_or_else(|| {
            (
                layout,
                "a host stack buffer layout must include a constant `capacity`".to_owned(),
            )
        })?;
        let count = self.static_size_count(cap_node).ok_or_else(|| {
            (
                cap_node,
                "a host stack buffer requires a statically known constant capacity; dynamic sizes such as `Buffer.with_size` are refused"
                    .to_owned(),
            )
        })?;
        if count.checked_mul(u32::from(elem_width)).is_none() {
            return Err((cap_node, "host stack buffer byte size overflows".into()));
        }
        Ok((elem_width, align, count))
    }

    fn static_size_count(&self, node: &Node) -> Option<u32> {
        let node = unparen(node);
        for (range, ty) in self.typing.pending_types.iter().rev() {
            if *range == node.range()
                && let Some(k) = self.extract_size_nat(ty)
            {
                return Some(k);
            }
        }
        match node.kind {
            K::AppExpr => {
                let children: Vec<&Node> = node.nodes().collect();
                let (head, args) = children.split_first()?;
                if let [arg] = args
                    && let Some(Ref::Value { module, name }) = self.typing.names.get(&head.range())
                    && module == "Buffer"
                {
                    let inner = self.static_size_count(arg)?;
                    return match name.as_str() {
                        "next" => inner.checked_add(1),
                        "double" => inner.checked_mul(2),
                        _ => None,
                    };
                }
                None
            }
            _ => match self.typing.names.get(&node.range()) {
                Some(Ref::Value { module, name }) if module == "Buffer" => match name.as_str() {
                    "zero" => Some(0),
                    "one" => Some(1),
                    _ => None,
                },
                Some(Ref::Value { module, name }) if module == &self.env.module => {
                    let ty = self.env.value(&self.env.entity(Namespace::Value, name))?;
                    self.extract_size_nat(ty)
                }
                _ => None,
            },
        }
    }

    fn extract_size_nat(&self, ty: &Type) -> Option<u32> {
        let zonked = self.store.zonk(ty);
        let Type::App { head, arg } = zonked else {
            return None;
        };
        let is_size =
            matches!(&*head, Type::Con { module, name } if module == "Buffer" && name == "Size");
        if !is_size {
            return None;
        }
        match &*arg {
            Type::Index(idx) => match **idx {
                Index::Int(k) if k >= 0 => u32::try_from(k).ok(),
                _ => None,
            },
            _ => None,
        }
    }

    fn arena_witness(&self, node: &Node) -> Option<&str> {
        match self.typing.names.get(&node.range()) {
            Some(Ref::Value { module, name }) if module == "Arena" => Some(name.as_str()),
            _ => None,
        }
    }
}

/// `node` and the nodes below it, in the order of the text. It walks with a
/// stack of its own: an expression nests as deep as a chain of operators is
/// long.
pub(super) fn preorder(node: &Node) -> impl Iterator<Item = &Node> {
    let mut pending = vec![node];
    iter::from_fn(move || {
        let node = pending.pop()?;
        let below = pending.len();
        pending.extend(node.nodes());
        pending[below..].reverse();
        Some(node)
    })
}

pub(super) fn unparen(mut node: &Node) -> &Node {
    while node.kind == K::ParenExpr {
        match node.nodes().next() {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

pub(super) fn integer(node: &Node, text: &str) -> Option<i128> {
    match consteval::eval(node, text)? {
        #[allow(clippy::cast_possible_truncation)]
        Const::Number(n) if n.fract() == 0.0 && n.abs() < 2f64.powi(53) => Some(n as i128),
        Const::BigInt(n) => Some(n),
        _ => None,
    }
}
