//! `Static.area` and `Static.table` reserve storage before the program runs,
//! once per instance. Each may only be the whole body of a top-level `let`
//! of a value whose type fixes the element count, with a known location, a
//! constant layout and constant elements (`FLICK-T138`).

use std::collections::HashSet;

use super::open_blocks::members;
use super::ty::{Index, Type};
use super::typing::Ref;
use super::{Checker, let_parts};
use crate::consteval::{self, Const};
use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::{self, Lang};

/// The location witnesses of `Arena`, by their code.
const LOCATIONS: [&str; 5] = [
    "managed_memory",
    "linear_memory",
    "internal_ram",
    "external_ram",
    "read_only_flash",
];

/// The element witnesses of `Arena` and their widths in bytes.
const ELEMENTS: [(&str, i128); 7] = [
    ("u8", 1),
    ("u16", 2),
    ("u32", 4),
    ("i32", 4),
    ("i64", 8),
    ("f32", 4),
    ("f64", 8),
];

type Refusal<'n> = (&'n Node, String);

impl Checker<'_> {
    /// Reports every reservation that is not a top-level constant.
    pub(super) fn static_reservations(&mut self, tree: &Node) {
        let decls: Vec<&Node> = tree
            .nodes()
            .filter(|n| !matches!(n.kind, K::ModuleHeader | K::ImportDecl))
            .collect();
        let mut placed = HashSet::new();
        for decl in members(&decls).filter(|d| d.kind == K::LetDecl) {
            let parts = let_parts(decl, self.text);
            let (Some(name), Some(body)) = (parts.name, parts.body) else {
                continue;
            };
            let Some(call) = sole_expression(body).filter(|n| n.kind == K::AppExpr) else {
                continue;
            };
            let children: Vec<&Node> = call.nodes().collect();
            let Some((head, args)) = children.split_first() else {
                continue;
            };
            let Some(lang) = self.reservation(head) else {
                continue;
            };
            placed.insert(head.range());
            let refused = if parts.params.is_empty() {
                self.constant(lang, &name, call, args)
            } else {
                Err((
                    *head,
                    "a reservation is a value, so its `let` takes no parameters".into(),
                ))
            };
            if let Err((node, why)) = refused {
                let span = self.span(node);
                self.error(codes::T138, span, why);
            }
        }
        let mut stray = Vec::new();
        for decl in &decls {
            self.stray(decl, &placed, &mut stray);
        }
        for span in stray {
            self.error(
                codes::T138,
                span,
                "a reservation may only be the whole body of a top-level `let`",
            );
        }
    }

    fn stray(&self, node: &Node, placed: &HashSet<(u32, u32)>, out: &mut Vec<Span>) {
        if !placed.contains(&node.range()) && self.reservation(node).is_some() {
            out.push(self.span(node));
        }
        for child in node.nodes() {
            self.stray(child, placed, out);
        }
    }

    /// Whether `node` names `Static.area` or `Static.table`.
    fn reservation(&self, node: &Node) -> Option<Lang> {
        let Some(Ref::Value { module, name }) = self.typing.names.get(&node.range()) else {
            return None;
        };
        [Lang::StaticArea, Lang::StaticTable]
            .into_iter()
            .find(|&l| lang::is(l, module, name))
    }

    /// The `Arena` witness `node` names, if it names one.
    fn witness(&self, node: &Node) -> Option<&str> {
        match self.typing.names.get(&node.range()) {
            Some(Ref::Value { module, name }) if module == "Arena" => Some(name.as_str()),
            _ => None,
        }
    }

    fn constant<'n>(
        &self,
        lang: Lang,
        name: &str,
        call: &'n Node,
        args: &[&'n Node],
    ) -> Result<(), Refusal<'n>> {
        let [location, layout, elements] = args else {
            return Err((
                call,
                "a reservation takes its location, layout and elements".into(),
            ));
        };
        let area = lang == Lang::StaticArea;
        match self.witness(location) {
            Some("read_only_flash") if area => {
                return Err((
                    location,
                    "an area is writable, so it cannot be in read-only flash".into(),
                ));
            }
            Some(w) if LOCATIONS.contains(&w) => {}
            _ => return Err((location, "the location must be a witness of `Arena`".into())),
        }
        let layout = unparen(layout);
        if layout.kind != K::RecordExpr {
            return Err((
                layout,
                "the layout must be a record written in place".into(),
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
        let width = field("element")
            .and_then(|e| self.witness(e))
            .and_then(|w| ELEMENTS.iter().find(|(n, _)| *n == w))
            .map(|(_, width)| *width)
            .ok_or_else(|| {
                (
                    layout,
                    "the element must be a witness of `Arena`".to_owned(),
                )
            })?;
        let align = field("align")
            .and_then(|a| integer(a, self.text))
            .ok_or_else(|| {
                (
                    layout,
                    "the alignment must be a constant integer".to_owned(),
                )
            })?;
        if align < width || align & (align - 1) != 0 {
            return Err((
                layout,
                format!("the alignment must be a power of two of at least {width}"),
            ));
        }
        let count = self.count(name).ok_or_else(|| {
            (
                call,
                "the type of the reserved value must fix its element count".to_owned(),
            )
        })?;
        let elements = unparen(elements);
        if area {
            if !scalar(elements, self.text) {
                return Err((elements, "an area's fill must be a constant number".into()));
            }
        } else {
            let values: Vec<&Node> = elements.nodes().collect();
            if elements.kind != K::ListExpr || !values.iter().all(|v| scalar(v, self.text)) {
                return Err((
                    elements,
                    "a table's elements must be a list of constant numbers".into(),
                ));
            }
            if i128::try_from(values.len()).ok() != Some(count) {
                return Err((
                    elements,
                    format!("the table holds {count} elements, not {}", values.len()),
                ));
            }
        }
        Ok(())
    }

    /// The element count `n` of the top-level value `name`, of type
    /// `Static.Area m n a` or `Static.Table m n a`, when it is a number.
    fn count(&self, name: &str) -> Option<i128> {
        let ty = self.env.value(&self.env.entity(Namespace::Value, name))?;
        let Type::App { head, arg: _ } = ty else {
            return None;
        };
        let Type::App { head: _, arg: n } = &**head else {
            return None;
        };
        match &**n {
            Type::Index(index) => match **index {
                Index::Int(k) if k >= 0 => Some(k),
                _ => None,
            },
            _ => None,
        }
    }
}

/// The one expression a `let` body block holds.
fn sole_expression(body: &Node) -> Option<&Node> {
    let mut nodes = body.nodes();
    let only = nodes.next()?;
    nodes.next().is_none().then_some(only)
}

fn unparen(mut node: &Node) -> &Node {
    while node.kind == K::ParenExpr {
        match node.nodes().next() {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

/// A number the compiler can evaluate: a literal, or literals combined.
fn scalar(node: &Node, text: &str) -> bool {
    !matches!(
        consteval::eval(node, text),
        None | Some(Const::String(_) | Const::Bool(_))
    )
}

/// The value of an integer constant.
fn integer(node: &Node, text: &str) -> Option<i128> {
    match consteval::eval(node, text)? {
        // an integer of 53 bits or fewer is exact as a `Number`
        #[allow(clippy::cast_possible_truncation)]
        Const::Number(n) if n.fract() == 0.0 && n.abs() < 2f64.powi(53) => Some(n as i128),
        Const::BigInt(n) => Some(n),
        _ => None,
    }
}
