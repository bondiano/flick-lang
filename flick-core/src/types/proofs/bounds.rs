//! Reads of a map at a key, or of a collection at an index, that the path
//! proves is in it. `HashMap.get k m` needs `HashMap.has k m` to have
//! given `true` for that key and that map.
//! Each
//! `get i xs` of the standard library is an obligation: the facts of
//! its path prove `i >= 0` and `i < length xs`, with the length of that very
//! collection. The operation is no function: a use not applied to both
//! arguments is an error, as nothing would prove what it is given later.

use std::collections::HashSet;
use std::mem;
use std::rc::Rc;

use super::Checker;
use super::formula::{Atom, Fact, Literal, Raw, Value};
use super::interval::{Bound, Op};
use super::logic::Formula;
use super::loops::{LoopId, read_length_values};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::children::arguments;
use crate::types::lang::{self, Lang};
use crate::types::sugar_lints::unparen;
use crate::types::ty::Type;
use crate::types::typing::{Range, Ref};

/// What the operations are named, wherever they are.
pub(super) const PROVEN: &str = "get";

/// Each operation, and what counts the elements of its collection.
const OPERATIONS: [(Lang, Lang); 4] = [
    (Lang::ListGetProven, Lang::ListLength),
    (Lang::BytesGetProven, Lang::BytesLength),
    (Lang::ChunkGetProven, Lang::ChunkSize),
    (Lang::BufferGetProven, Lang::BufferLength),
];

/// `get key collection`, and the facts of its path.
#[derive(Clone)]
pub(super) struct Read {
    pub(super) operation: Lang,
    pub(super) proof: Proof,
    pub(super) at: Range,
    pub(super) key: Value,
    pub(super) collection: Value,
    /// The collection it has the length of.
    pub(super) counted: Value,
    pub(super) facts: Vec<Fact>,
    /// Enclosing loops visible from this read site, outermost to innermost.
    pub(super) enclosing_loops: Vec<LoopId>,
    pub(super) span: Span,
    /// The two arguments as written.
    pub(super) arguments: [Span; 2],
}

/// What `is_empty xs` of a module that counts is: `length xs < 1`.
pub(super) fn emptiness(module: &str, name: &str, of: &Value) -> Option<Formula<Atom>> {
    let (_, length) = (OPERATIONS.into_iter())
        .filter(|_| name == "is_empty")
        .find(|(_, l)| {
            lang::table()
                .find(*l)
                .is_some_and(|item| item.module == module)
        })?;
    Some(Formula::Atom(Atom::Compare {
        value: Value::Length(length, Rc::new(of.clone())),
        op: Op::Lt,
        bound: Bound::Int(1),
    }))
}

/// What proves a read.
#[derive(Clone)]
pub(super) enum Proof {
    /// The index is from zero and below this length of the collection.
    Within(Lang),
    /// The map, of this type, has the key.
    Member(Type),
}

/// Why a proven read's obligation did not discharge.
pub(super) enum ProofFailure {
    NonCanonicalHashMap,
    Missing(Vec<String>),
}

impl Checker<'_> {
    /// `HashMap.has key map`.
    pub(super) fn proof_member(
        &self,
        head: &Node,
        key: &Node,
        map: &Node,
        value: &dyn Fn(&Node) -> Option<Value>,
    ) -> Formula<Raw> {
        let at = head.range();
        if !matches!(self.typing.names.get(&at), Some(Ref::Value { module, name })
            if lang::is(Lang::HashMapHas, module, name))
        {
            return Formula::Opaque;
        }
        match (self.proof_operand(key, value), value(map)) {
            (Some(key), Some(map)) => Formula::Atom(Raw {
                atom: Atom::Member { key, map },
                at,
            }),
            _ => Formula::Opaque,
        }
    }

    /// The operation the value a name refers to is, and what counts the
    /// elements it reads, unless they are of a map.
    fn proven_operation(&self, at: Range) -> Option<(Lang, Option<Lang>)> {
        let Some(Ref::Value { module, name }) = self.typing.names.get(&at) else {
            return None;
        };
        if lang::is(Lang::HashMapGetProven, module, name) {
            return Some((Lang::HashMapGetProven, None));
        }
        (OPERATIONS.into_iter())
            .find(|(operation, _)| lang::is(*operation, module, name))
            .map(|(operation, length)| (operation, Some(length)))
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
        let of = self.proof_counted(argument)?;
        Some(Value::Length(length, Rc::new(of)))
    }

    pub(super) fn note_read(&mut self, head: &Node, args: &[&Node], params: &[Type]) {
        if !self.proofs.indexes {
            return;
        }
        let at = head.range();
        let (Some((operation, length)), [key, collection, ..], [_, of, ..]) =
            (self.proven_operation(at), args, params)
        else {
            return;
        };
        if args.iter().any(|a| a.kind == K::HoleExpr) {
            return;
        }
        let read = self.build_read(
            operation,
            length,
            at,
            Span::new(self.file, at.0, collection.range().1),
            key,
            collection,
            of,
        );
        self.proofs.reads.push(read);
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "shared read-site constructor for `get` and adaptive `xs[i]`"
    )]
    pub(super) fn build_read(
        &mut self,
        operation: Lang,
        length: Option<Lang>,
        at: Range,
        span: Span,
        key: &Node,
        collection: &Node,
        collection_ty: &Type,
    ) -> Read {
        // Direct reads of a `let mut` index or collection remain unsupported
        // (`docs/formal/refinements.md` §10, preserving `opt/bounds.rs`
        // immutability preconditions); bind an immutable snapshot with `let`.
        let value = |node: &Node| {
            let inner = unparen(node);
            if self.proofs.mut_read_at(inner.range()).is_some() {
                return Value::Once(inner.range());
            }
            (self.proof_value(node))
                .or_else(|| self.proof_literal(node).map(Value::Lit))
                .unwrap_or_else(|| Value::Once(inner.range()))
        };
        let key_value = value(key);
        let read = value(collection);
        let counted = if self
            .proofs
            .mut_read_at(unparen(collection).range())
            .is_some()
        {
            read.clone()
        } else {
            self.proof_counted(collection)
                .unwrap_or_else(|| read.clone())
        };
        let enclosing_loops = self.active_enclosing_loops();
        if !enclosing_loops.is_empty() {
            let lengths = read_length_values(length, &counted, &read);
            self.note_loop_read(&enclosing_loops, &lengths);
        }
        Read {
            operation,
            proof: length.map_or_else(|| Proof::Member(collection_ty.clone()), Proof::Within),
            at,
            key: key_value,
            counted,
            collection: read,
            facts: self.cx.facts.clone(),
            enclosing_loops,
            span,
            arguments: [self.span(key), self.span(collection)],
        }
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
                "`{shown}` reads only where it is applied to both arguments: it is no function to name alone, pass, pipe into or apply in part"
            );
            self.error(codes::T142, Span::new(self.file, start, end), message);
        }
        if reads.is_empty() {
            return;
        }
        let loop_invariants = self.infer_loop_invariants(summaries);
        for read in reads {
            self.decide_read(&read, summaries, &loop_invariants);
        }
    }

    pub(super) fn check_read_proof(
        &self,
        read: &Read,
        summaries: &[Option<Formula<Atom>>],
        loop_invariants: &[Vec<Formula<Atom>>],
    ) -> Result<(), ProofFailure> {
        // each goal, and how it reads of the collection as written
        let goals = match &read.proof {
            Proof::Within(length) => within(*length, &read.key, &read.counted)
                .into_iter()
                .zip(within(*length, &read.key, &read.collection))
                .collect(),
            Proof::Member(of) => {
                let (_, written) = self.store.spine(of);
                let canonical = written.first().is_some_and(|witness| {
                    matches!(self.store.resolve(witness), Type::Con { module, name }
                        if lang::is(Lang::EqHashCanonical, &module, &name))
                });
                if !canonical {
                    return Err(ProofFailure::NonCanonicalHashMap);
                }
                let has = Formula::Atom(Atom::Member {
                    key: read.key.clone(),
                    map: read.collection.clone(),
                });
                vec![(has.clone(), has)]
            }
        };
        let lengths = goals.iter().filter_map(|(goal, _)| match goal {
            Formula::Atom(Atom::Order { right, .. }) => Some(right),
            Formula::Atom(Atom::Compare { value, .. }) => Some(value),
            _ => None,
        });
        let subjects: Vec<&Value> = [&read.key, &read.collection]
            .into_iter()
            .chain(lengths)
            .collect();
        let extra: Vec<Formula<Atom>> = read
            .enclosing_loops
            .iter()
            .flat_map(|&id| loop_invariants[id].iter().cloned())
            .collect();
        let knowledge = self.established_with(&read.facts, &extra, &subjects, summaries);
        let missing: Vec<String> = (goals.iter())
            .filter(|(goal, _)| knowledge.holds(goal) != Some(true))
            .map(|(_, shown)| format!("`{}`", self.proof_shown(shown)))
            .collect();
        if missing.is_empty() {
            Ok(())
        } else {
            Err(ProofFailure::Missing(missing))
        }
    }

    fn decide_read(
        &mut self,
        read: &Read,
        summaries: &[Option<Formula<Atom>>],
        loop_invariants: &[Vec<Formula<Atom>>],
    ) {
        let Err(failure) = self.check_read_proof(read, summaries, loop_invariants) else {
            return;
        };
        let message = match failure {
            ProofFailure::NonCanonicalHashMap => {
                "cannot prove this key is in the map: only a map of `EqHash.Canonical` keys is read by proof, and this one has another witness; `HashMap.lookup` returns an `Option` instead".to_owned()
            }
            ProofFailure::Missing(missing) => {
                let checked = checked_fallback(read.operation);
                let [key, collection] = read
                    .arguments
                    .map(|s| &self.text[s.start as usize..s.end as usize]);
                let (what, of) = match read.proof {
                    Proof::Within(_) => ("index", "within the collection"),
                    Proof::Member(_) => ("key", "in the map"),
                };
                let once = read_once_hint(read, what);
                format!(
                    "cannot prove this {what} is {of}: nothing here establishes {}{once}; `{checked} {key} {collection}` returns an `Option` instead",
                    missing.join(" and ")
                )
            }
        };
        self.error(codes::T142, read.span, message);
    }
}

pub(super) fn read_once_hint(read: &Read, what: &str) -> String {
    [(&read.key, what), (&read.collection, "collection")]
        .into_iter()
        .find(|(v, _)| matches!(v, Value::Once(_)))
        .map_or_else(String::new, |(_, what)| {
            format!("; bind the {what} with `let` and compare that name")
        })
}

/// `key >= 0` and `key < length collection`.
fn within(length: Lang, key: &Value, collection: &Value) -> Vec<Formula<Atom>> {
    let length = Value::Length(length, Rc::new(collection.clone()));
    let from_zero = Atom::Compare {
        value: key.clone(),
        op: Op::Ge,
        bound: Bound::Int(0),
    };
    let below = match key {
        // `3 < length xs` compares the length with a constant
        Value::Lit(Literal::Number(bits)) => Atom::Compare {
            value: length,
            op: Op::Gt,
            #[allow(clippy::cast_possible_truncation, reason = "a literal `Int`")]
            bound: Bound::Int(f64::from_bits(*bits) as i32),
        },
        key => Atom::Order {
            left: key.clone(),
            op: Op::Lt,
            right: length,
        },
    };
    vec![Formula::Atom(from_zero), Formula::Atom(below)]
}

/// The checked `Option`-returning counterpart of a proven read operation.
fn checked_fallback(item: Lang) -> &'static str {
    match item {
        Lang::ListGetProven => "List.at",
        Lang::BytesGetProven => "Bytes.at",
        Lang::ChunkGetProven => "Chunk.at",
        Lang::BufferGetProven => "Buffer.at",
        Lang::HashMapGetProven => "HashMap.lookup",
        _ => unreachable!("not a proven read operation"),
    }
}

/// The name of a lang item as a program writes it.
pub(super) fn lang_shown(item: Lang) -> String {
    let of = lang::item(item);
    // the module a program imports, not the private one that defines it
    let public = of.module.split('.').next().unwrap_or(&of.module);
    format!("{public}.{}", of.name)
}
