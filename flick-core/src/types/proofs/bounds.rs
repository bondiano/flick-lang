//! Reads of a collection at an index the path proves is within it. Each
//! `get_proven i xs` of the standard library is an obligation: the facts of
//! its path prove `i >= 0` and `i < length xs`, with the length of that very
//! collection. The operation is no function: a use not applied to both
//! arguments is an error, as nothing would prove what it is given later.

use std::collections::HashSet;
use std::mem;
use std::rc::Rc;

use super::Checker;
use super::formula::{Atom, Fact, Literal, Value};
use super::interval::{Bound, Op};
use super::logic::Formula;
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::children::arguments;
use crate::types::lang::{self, Lang};
use crate::types::sugar_lints::unparen;
use crate::types::typing::{Range, Ref};

/// What the operations are named, wherever they are.
pub(super) const PROVEN: &str = "get_proven";

/// Each operation, and what counts the elements of its collection.
const OPERATIONS: [(Lang, Lang); 4] = [
    (Lang::ListGetProven, Lang::ListLength),
    (Lang::BytesGetProven, Lang::BytesLength),
    (Lang::ChunkGetProven, Lang::ChunkSize),
    (Lang::BufferGetProven, Lang::BufferLength),
];

/// `get_proven index collection`, and the facts of its path.
pub(super) struct Read {
    operation: Lang,
    length: Lang,
    at: Range,
    index: Value,
    collection: Value,
    facts: Vec<Fact>,
    span: Span,
    /// The two arguments as written.
    arguments: [Span; 2],
}

/// What `is_empty xs` of a module that counts is: `length xs < 1`.
pub(super) fn emptiness(module: &str, name: &str, of: &Value) -> Option<Formula<Atom>> {
    let (_, length) = (OPERATIONS.into_iter())
        .find(|(_, l)| name == "is_empty" && lang::item(*l).module == module)?;
    Some(Formula::Atom(Atom::Compare {
        value: Value::Length(length, Rc::new(of.clone())),
        op: Op::Lt,
        bound: Bound::Int(1),
    }))
}

impl Checker<'_> {
    /// The operation the value a name refers to is, and its length.
    fn proven_operation(&self, at: Range) -> Option<(Lang, Lang)> {
        let Some(Ref::Value { module, name }) = self.typing.names.get(&at) else {
            return None;
        };
        (OPERATIONS.into_iter()).find(|(operation, _)| lang::is(*operation, module, name))
    }

    /// `length xs` of a collection a fact may be about.
    pub(super) fn proof_length(&self, node: &Node) -> Option<Value> {
        let children: Vec<&Node> = node.nodes().collect();
        let (head, rest) = children.split_first()?;
        let [argument] = arguments(rest)[..] else {
            return None;
        };
        let Some(Ref::Value { module, name }) = self.typing.names.get(&head.range()) else {
            return None;
        };
        let (_, length) = (OPERATIONS.into_iter()).find(|(_, l)| lang::is(*l, module, name))?;
        let of = self.proof_value(argument)?;
        Some(Value::Length(length, Rc::new(of)))
    }

    pub(super) fn note_read(&mut self, head: &Node, args: &[&Node]) {
        if !self.proofs.indexes {
            return;
        }
        let at = head.range();
        let (Some((operation, length)), [index, collection, ..]) =
            (self.proven_operation(at), args)
        else {
            return;
        };
        if args.iter().any(|a| a.kind == K::HoleExpr) {
            return;
        }
        let value = |node: &Node| {
            (self.proof_value(node))
                .or_else(|| self.proof_literal(node).map(Value::Lit))
                .unwrap_or_else(|| Value::Once(unparen(node).range()))
        };
        self.proofs.reads.push(Read {
            operation,
            length,
            at,
            index: value(index),
            collection: value(collection),
            facts: self.cx.facts.clone(),
            span: Span::new(self.file, at.0, collection.range().1),
            arguments: [self.span(index), self.span(collection)],
        });
    }

    /// Decides each read once the module is solved.
    pub(super) fn discharge_reads(&mut self, summaries: &[Option<Formula<Atom>>]) {
        if !self.proofs.indexes {
            return;
        }
        let reads = mem::take(&mut self.proofs.reads);
        let applied: HashSet<Range> = reads.iter().map(|r| r.at).collect();
        let mut unapplied: Vec<(Range, Lang)> = (self.typing.names.keys())
            .filter(|at| !applied.contains(at))
            .filter_map(|at| Some((*at, self.proven_operation(*at)?.0)))
            .collect();
        unapplied.sort_unstable_by_key(|(at, _)| *at);
        for ((start, end), operation) in unapplied {
            let shown = lang_shown(operation);
            let message = format!(
                "`{shown}` reads only where it is applied to an index and a collection: it is no function to name alone, pass, pipe into or apply in part"
            );
            self.error(codes::T142, Span::new(self.file, start, end), message);
        }
        for read in reads {
            self.decide_read(&read, summaries);
        }
    }

    fn decide_read(&mut self, read: &Read, summaries: &[Option<Formula<Atom>>]) {
        let length = Value::Length(read.length, Rc::new(read.collection.clone()));
        let from_zero = Formula::Atom(Atom::Compare {
            value: read.index.clone(),
            op: Op::Ge,
            bound: Bound::Int(0),
        });
        let within = match &read.index {
            // `3 < length xs` compares the length with a constant
            Value::Lit(Literal::Number(bits)) => Formula::Atom(Atom::Compare {
                value: length.clone(),
                op: Op::Gt,
                #[allow(clippy::cast_possible_truncation, reason = "a literal `Int`")]
                bound: Bound::Int(f64::from_bits(*bits) as i32),
            }),
            index => Formula::Atom(Atom::Order {
                left: index.clone(),
                op: Op::Lt,
                right: length.clone(),
            }),
        };
        let knowledge = self.established(&read.facts, &[&read.index, &length], summaries);
        let missing: Vec<String> = [&from_zero, &within]
            .into_iter()
            .filter(|goal| knowledge.holds(goal) != Some(true))
            .map(|goal| format!("`{}`", self.proof_shown(goal)))
            .collect();
        if missing.is_empty() {
            return;
        }
        let shown = lang_shown(read.operation);
        let checked = shown.replace(PROVEN, "get");
        let [index, collection] = read
            .arguments
            .map(|s| &self.text[s.start as usize..s.end as usize]);
        // an expression is evaluated again where it is compared again
        let once = [(&read.index, "index"), (&read.collection, "collection")]
            .into_iter()
            .find(|(v, _)| matches!(v, Value::Once(_)))
            .map_or_else(String::new, |(_, what)| {
                format!("; bind the {what} with `let` and compare that name")
            });
        let message = format!(
            "cannot prove this index is within the collection: nothing here establishes {}{once}; `{checked} {index} {collection}` returns an `Option` instead",
            missing.join(" and ")
        );
        self.error(codes::T142, read.span, message);
    }
}

/// The name of a lang item as a program writes it.
pub(super) fn lang_shown(item: Lang) -> String {
    let of = lang::item(item);
    // the module a program imports, not the private one that defines it
    let public = of.module.split('.').next().unwrap_or(&of.module);
    format!("{public}.{}", of.name)
}
