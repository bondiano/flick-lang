//! Which list a list has the length of. `List.map`, `List.reverse` and
//! `List.sort` give as many elements as they take, so `let ys = List.map f
//! xs` makes `List.length ys` the length of `xs`. Every other operation ends
//! the relation: a filter shortens the list, and nothing is known of what a
//! function of the program does.

use super::Checker;
use super::arith::ArithExpr;
use super::formula::Value;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::children::arguments;
use crate::types::lang::{self, Lang};
use crate::types::sugar_lints::unparen;
use crate::types::typing::Ref;

/// What a `let` binds its name to, when facts may tell of it.
pub(in crate::types) struct Bound {
    /// The value the name is another name of.
    pub(super) value: Option<Value>,
    /// The collection the bound list has the length of.
    pub(super) counted: Option<Value>,
    /// Bounded integer arithmetic expression defining the binding.
    pub(super) arith: Option<ArithExpr>,
}

/// How many arguments a function takes, when its last is a list and its
/// result a list as long.
fn preserving(module: &str, name: &str) -> Option<usize> {
    // the pure map is an item; the map a program names is beside it
    let map = lang::table().find(Lang::ListMap);
    if map.is_some_and(|m| m.module == module && (name == "map" || name == m.name)) {
        return Some(2);
    }
    [Lang::ListReverse, Lang::ListSort]
        .into_iter()
        .any(|item| lang::is(item, module, name))
        .then_some(1)
}

impl Checker<'_> {
    /// The collection whose length the collection `node` has: itself, or
    /// what the operations that keep the length were given.
    pub(super) fn proof_counted(&self, node: &Node) -> Option<Value> {
        let mut node = unparen(node);
        loop {
            if let Some(value) = self.proof_value(node) {
                return Some(self.proofs.counted(value));
            }
            let children: Vec<&Node> = node.nodes().collect();
            // `xs |> f a` applies `f a` to `xs`
            let (function, piped) = match children[..] {
                [list, function] if node.kind == K::BinExpr && node.has_token(K::PipeGt) => {
                    (unparen(function), Some(list))
                }
                _ => (node, None),
            };
            let parts: Vec<&Node> = function.nodes().collect();
            let (head, mut given) = match (function.kind, &parts[..]) {
                (K::AppExpr, [head, rest @ ..]) => (*head, arguments(rest)),
                _ => (function, Vec::new()),
            };
            given.extend(piped);
            let Some(Ref::Value { module, name }) = self.typing.names.get(&head.range()) else {
                return None;
            };
            if preserving(module, name)? != given.len()
                || given.iter().any(|a| a.kind == K::HoleExpr)
            {
                return None;
            }
            node = unparen(given.last()?);
        }
    }
}
