//! Values of a type with an invariant made where the compiler proves the
//! invariant holds. A plugin declares the invariant of an `unboxed` type
//! (`@invariant$of`), the companions `check : Base -> Bool` and `value : T
//! -> Base`, and the member `prove`. Every application of the type's
//! constructor, the plugin's own code included, is an obligation: the facts
//! of its path must prove the check holds for its argument. `T.prove e` is
//! that application where the program writes it. Neither is a function: a
//! use other than applied to one argument is an error. The contract is
//! `docs/formal/refinements.md`.

mod adaptive;
mod adaptive_context;
mod arith;
mod bounds;
mod contract;
mod discharge;
mod exported;
mod flow;
#[cfg(test)]
mod flow_tests;
mod formula;
mod interval;
mod lengths;
mod logic;
#[cfg(test)]
mod loop_props;
mod loops;
#[cfg(test)]
mod props;
mod rel;
#[cfg(test)]
mod rel_tests;
mod shown;

use std::collections::{HashMap, HashSet};
use std::mem;

pub(in crate::types) use adaptive::ProofTrialMark;
pub(in crate::types) use arith::{ArithExpr, ArithOp};
pub(in crate::types) use flow::{ExitKind, Flow, LoopKind};
pub(super) use formula::Fact;
use formula::Value;
use lengths::Bound;
use logic::Formula;

use super::Checker;
use super::Rep;
use super::lang::Lang;
use super::sugar_lints::unparen;
use super::ty::Type;
use super::typing::{Constructor, Range, Ref, range};
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::numeric::Num;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::types::ConName;

/// The invariant of a type, as its block declares it.
pub(super) struct Contract<'a> {
    module: String,
    ty: String,
    constructor: String,
    /// The companions, by their names in the module: `T$check`, `T$value`.
    check: String,
    value: String,
    /// The member `T.prove` spells.
    prove: String,
    /// Whether the compiler proves its check: a type without parameters
    /// over `Int`, `Float`, `String` or `Bool`.
    active: bool,
    /// The attribute, where a contract that does not hold is reported.
    at: Span,
    /// The body of `let T$check = …`.
    body: Option<&'a Node>,
    /// The check of an imported invariant, as its interface gives it.
    summary: Option<Formula<formula::Atom>>,
    /// The base of an imported invariant: its constructor is hidden, so
    /// `T.prove` is typed from it.
    base: Option<Type>,
}

/// An application of a constructor whose check must hold.
struct Pending {
    contract: usize,
    subject: Value,
    facts: Vec<Fact>,
    /// The application and its argument.
    span: Span,
    argument: Span,
}

#[derive(Default)]
pub(super) struct Proofs<'a> {
    contracts: Vec<Contract<'a>>,
    pending: Vec<Pending>,
    /// Each use of a constructor with an invariant in an expression, and
    /// whose it is.
    uses: Vec<(Range, Span, usize)>,
    /// The uses applied to an argument.
    applied: HashSet<Range>,
    /// The uses the program writes `T.prove`.
    spelled: HashSet<Range>,
    /// The value an immutable `let y = x` binds `y` to, by `y`'s binder.
    aliases: Vec<(u32, Value)>,
    /// The SSA `(binder_offset, version)` read at each `Binding::Mut` `NameExpr`
    /// (a small list costs less code than a specialized `HashMap`).
    mut_reads: Vec<(Range, u32, u32)>,
    /// Known equalities for `(binder_offset, version)` of `let mut` locals
    /// initialized or assigned from a known `Value` or literal.
    mut_aliases: Vec<((u32, u32), Value)>,
    /// Declared types of tracked `let mut` locals (by binder offset); only
    /// `Int` bindings participate in settled refinement proofs (`#2760`).
    mut_types: Vec<(u32, Type)>,
    /// Bounded integer arithmetic definitions for immutable locals and SSA
    /// versions (`#2761`).
    arith_defs: Vec<(Value, ArithExpr)>,
    /// The lists whose length is another collection's, by their binder.
    counted: Vec<(u32, Value)>,
    /// The primitive comparisons, by their range, and the type they compare.
    compared: HashMap<Range, Num>,
    /// Where a dictionary is passed, read when the module is solved.
    given: HashSet<Range>,
    /// Whether the module names an operation that reads at a proven index.
    indexes: bool,
    /// The applications of those operations, each to be proved.
    reads: Vec<bounds::Read>,
    /// Tight-indexing reads `container[index]` whose result adapts between
    /// `elem_ty` and `Option elem_ty` at scope end.
    adaptive_reads: Vec<adaptive::AdaptiveRead>,
    /// Saved `adaptive_reads` marks for enclosing `apart` scopes.
    held_adaptive_marks: Vec<usize>,
    /// Recorded loop metadata for inductive invariant inference (`#2763`).
    loop_records: Vec<loops::LoopRecord>,
}

impl Proofs<'_> {
    /// The proofs of a module with this text and CST.
    pub(super) fn of(text: &str, tree: &Node) -> Self {
        let indexes = contains_ident(text, bounds::PROVEN)
            || (text.as_bytes().contains(&b'[') && adaptive::contains_index_expr(tree));
        Proofs {
            indexes,
            ..Proofs::default()
        }
    }

    /// Whether facts are gathered: the module has an invariant to prove, or
    /// reads at a proven index.
    pub(super) fn enabled(&self) -> bool {
        self.indexes || self.contracts.iter().any(|c| c.active)
    }
}

/// Whether `text` contains `ident` as a standalone identifier token.
fn contains_ident(text: &str, ident: &str) -> bool {
    let bytes = text.as_bytes();
    let mut pos = 0;
    while let Some(rel) = text[pos..].find(ident) {
        let start = pos + rel;
        let end = start + ident.len();
        let before_ok = start == 0 || !is_ident_byte(bytes[start - 1]);
        let after_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if before_ok && after_ok {
            return true;
        }
        pos = start + 1;
    }
    false
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

impl Proofs<'_> {
    fn aliased(&self, at: u32) -> Value {
        let alias = self.aliases.iter().rev().find(|(of, _)| *of == at);
        alias.map_or(Value::Local(at), |(_, v)| v.clone())
    }

    pub(super) fn mut_read_at(&self, at: Range) -> Option<(u32, u32)> {
        self.mut_reads
            .iter()
            .rev()
            .find(|(r, _, _)| *r == at)
            .map(|&(_, binder, ver)| (binder, ver))
    }

    pub(super) fn mut_aliased(&self, at: u32, ver: u32) -> Value {
        let alias = self
            .mut_aliases
            .iter()
            .rev()
            .find(|((of, v), _)| *of == at && *v == ver);
        alias.map_or(Value::Mut(at, ver), |(_, v)| v.clone())
    }

    /// The collection whose length `value` has: itself, or another.
    fn counted(&self, value: Value) -> Value {
        let Value::Local(at) = value else {
            return value;
        };
        let other = self.counted.iter().rev().find(|(of, _)| *of == at);
        other.map_or(value, |(_, v)| v.clone())
    }

    /// The invariant whose `value` companion is `module.name`.
    fn projected_by(&self, module: &str, name: &str) -> Option<usize> {
        (self.contracts.iter()).position(|c| c.active && c.module == module && c.value == name)
    }

    /// The invariant whose check is `module.name`.
    fn checked_by(&self, module: &str, name: &str) -> Option<usize> {
        (self.contracts.iter()).position(|c| c.active && c.module == module && c.check == name)
    }

    /// The invariant whose constructor is `module.name`.
    pub(in crate::types) fn bound(&self, module: &str, name: &str) -> Option<usize> {
        (self.contracts.iter())
            .position(|c| c.active && c.module == module && c.constructor == name)
    }
}

impl Checker<'_> {
    /// Notes that the comparison at `at` settled to the primitive one of `num`.
    pub(super) fn note_compared(&mut self, at: Range, num: Num) {
        if self.proofs.enabled() && matches!(num, Num::Int | Num::Float) {
            self.proofs.compared.insert(at, num);
        }
    }

    /// A body that runs apart, a function's or a task's, starts with no
    /// facts: when it runs, the path that made it may tell nothing.
    pub(super) fn set_facts_aside(&mut self) {
        let facts = mem::take(&mut self.cx.facts);
        self.cx.held_facts.push(facts);
        let reachable = mem::replace(&mut self.cx.proof_flow.reachable, true);
        self.cx.proof_flow.held_reachable.push(reachable);
        let paths = mem::take(&mut self.cx.proof_flow.paths);
        self.cx.proof_flow.held_paths.push(paths);
        let floor = mem::replace(
            &mut self.cx.proof_flow.loop_floor,
            self.cx.proof_flow.loops.len(),
        );
        self.cx.proof_flow.held_loop_floors.push(floor);
        self.proofs
            .held_adaptive_marks
            .push(self.proofs.adaptive_reads.len());
    }

    pub(super) fn take_facts_back(&mut self) {
        self.cx.facts = self.cx.held_facts.pop().unwrap_or_default();
        self.cx.proof_flow.reachable = self.cx.proof_flow.held_reachable.pop().unwrap_or(true);
        self.cx.proof_flow.paths = self.cx.proof_flow.held_paths.pop().unwrap_or_default();
        self.cx.proof_flow.loop_floor = self.cx.proof_flow.held_loop_floors.pop().unwrap_or(0);
    }

    /// Whether the `let mut` binder at `at` settled to primitive `Int`.
    pub(super) fn is_mut_int(&self, at: u32) -> bool {
        self.proofs
            .mut_types
            .iter()
            .rev()
            .find(|(of, _)| *of == at)
            .is_some_and(|(_, ty)| self.whnf(ty).is_lang(Lang::Int))
    }

    /// The resolved proof `Value` (or literal) of a single-expression RHS,
    /// read in the current state before updating a `let` or `let mut` binding.
    pub(in crate::types) fn proof_expr_value(&self, node: &Node) -> Option<Value> {
        if !self.proofs.enabled() {
            return None;
        }
        let body = unparen(node);
        let mut statements = body.nodes();
        let only = match (statements.next(), statements.next()) {
            (Some(only), None) => only,
            _ => body,
        };
        self.proof_value(only)
            .or_else(|| self.proof_literal(only).map(Value::Lit))
    }

    /// The value `let` binds to the binder at `at` when it names another:
    /// facts of either are facts of both. Or the collection it has the
    /// length of. Read before the binder is in scope.
    pub(super) fn let_alias(&self, parts: &super::bindings::LetParts) -> Option<Bound> {
        if !self.proofs.enabled() || parts.is_function() || parts.rec {
            return None;
        }
        let body = unparen(parts.body?);
        let mut statements = body.nodes();
        let only = match (statements.next(), statements.next()) {
            (Some(only), None) => only,
            _ => body,
        };
        let value = self.proof_value(only);
        let counted = match value {
            Some(_) => None,
            None => self.proof_counted(only),
        };
        let arith = match (&value, &counted) {
            (None, None) => self.proof_arith_expr(only),
            _ => None,
        };
        Some(Bound {
            value,
            counted,
            arith,
        })
    }

    pub(super) fn proof_alias(&mut self, at: u32, bound: Option<Bound>) {
        if let Some(Bound {
            value,
            counted,
            arith,
        }) = bound
        {
            self.proofs.aliases.extend(value.map(|v| (at, v)));
            self.proofs.counted.extend(counted.map(|v| (at, v)));
            self.proofs
                .arith_defs
                .extend(arith.map(|e| (Value::Local(at), e)));
        }
    }

    /// Notes a use of a constructor with an invariant, in an expression.
    pub(super) fn note_constructor(&mut self, module: &str, name: &str, span: Span) {
        if let Some(index) = self.proofs.bound(module, name) {
            self.proofs.uses.push((range(span), span, index));
        }
    }

    /// `T.prove`: the constructor of `T` where `T` has an invariant whose
    /// member it is. Not a use of it applied yet.
    pub(super) fn prove_member(&mut self, ty: &Entity, member: &str, span: Span) -> Option<Type> {
        let contract = (self.proofs.contracts.iter())
            .find(|c| c.module == ty.module && c.ty == ty.name && c.prove == member)?;
        if !contract.active {
            let message = format!(
                "cannot prove the check of `{}`: the compiler proves the check of a type without parameters over `Int`, `Float`, `String` or `Bool`; `{}.parse` checks a value when the program runs",
                ty.name, ty.name
            );
            self.error(codes::T077, span, message);
            return Some(Type::Error);
        }
        let entity = Entity {
            module: contract.module.clone(),
            namespace: Namespace::Constructor,
            name: contract.constructor.clone(),
        };
        self.proofs.spelled.insert(range(span));
        // an imported type's constructor is hidden: `Base -> T`, unboxed
        if let Some(base) = contract.base.clone() {
            let (module, ty) = (contract.module.clone(), contract.ty.clone());
            let made = Type::pure_fun(
                base,
                Type::Con {
                    module: ConName::new(&module),
                    name: ConName::new(&ty),
                },
            );
            self.note_constructor(&module, &entity.name, span);
            let constructor = Constructor {
                module,
                ty,
                name: entity.name,
                arity: 1,
                rep: Rep::Unboxed,
                dicts: 0,
                fields: Vec::new(),
                type_args: Vec::new(),
            };
            self.record_name(span, Ref::Constructor(constructor));
            return Some(made);
        }
        let scheme = self.env.value(&entity).cloned()?;
        let live = self.live_scheme(&scheme);
        let (mut t, type_args) = self.instantiate_args(&live, span);
        self.record_entity_args(&entity, &mut t, type_args, span);
        Some(t)
    }

    /// `head args` where `head` is a constructor with an invariant: the
    /// check must hold for the first argument.
    pub(super) fn note_construction(&mut self, head: &Node, args: &[&Node], params: &[Type]) {
        self.note_read(head, args, params);
        let at = head.range();
        let Some(Ref::Constructor(c)) = self.typing.names.get(&at) else {
            return;
        };
        let (Some(contract), Some(argument)) =
            (self.proofs.bound(&c.module, &c.name), args.first())
        else {
            return;
        };
        self.proofs.applied.insert(at);
        let arg_inner = unparen(argument);
        let subject = if self.proofs.mut_read_at(arg_inner.range()).is_some() {
            Value::Once(arg_inner.range())
        } else {
            (self.proof_value(argument))
                .or_else(|| self.proof_literal(argument).map(Value::Lit))
                .unwrap_or_else(|| Value::Once(arg_inner.range()))
        };
        let span = Span::new(self.file, at.0, argument.range().1);
        self.proofs.pending.push(Pending {
            contract,
            subject,
            facts: self.cx.facts.clone(),
            span,
            argument: self.span(argument),
        });
    }
}
