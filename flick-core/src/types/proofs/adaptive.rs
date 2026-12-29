//! Proof-adaptive tight indexing (`xs[i]`, `m[k]`):
//! when a concrete proof-capable collection (`List`, `Bytes`, `Chunk`,
//! `Buffer`, `HashMap`) is indexed with `container[index]`, the expression
//! produces `v` (lowering to the proven `get`) if the path or loop invariant
//! proves the read and context does not demand `Option v`, and falls back to
//! `Option v` (lowering to `at`/`lookup` via `Index`) otherwise.

use std::mem;

use super::Checker;
use super::bounds::{self, ProofFailure, Read, read_once_hint};
use super::formula::Atom;
use super::logic::Formula;
use super::loops::LoopId;
use crate::diagnostics::codes;
use crate::numeric::Num;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Domain;
use crate::types::classes::Dict;
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;
use crate::types::typing::{IndexWorker, Range, range};

/// A tight-indexing read `container[index]` whose result type adapts between
/// `elem_ty` (proven) and `Option elem_ty` (checked fallback) at scope end.
pub(super) struct AdaptiveRead {
    pub(super) read: Read,
    pub(super) key: Range,
    pub(super) elem_ty: Type,
    pub(super) option_ty: Type,
    pub(super) result_ty: Type,
    pub(super) fallback_worker: Option<IndexWorker>,
    pub(super) fallback_dict: Dict,
    pub(super) proven_type_args: Vec<(Kind, Type)>,
    pub(super) fallback_type_args: Vec<(Kind, Type)>,
}

/// Whether `tree` contains any `K::IndexExpr` node.
pub(super) fn contains_index_expr(tree: &Node) -> bool {
    let mut stack = vec![tree];
    while let Some(node) = stack.pop() {
        if node.kind == K::IndexExpr {
            return true;
        }
        for child in node.nodes() {
            stack.push(child);
        }
    }
    false
}

impl Checker<'_> {
    /// Attempts to register `container[index]` as a proof-adaptive read on one
    /// of the five proof-capable stdlib collections. Returns `Some(result_ty)`
    /// (a fresh meta resolved at the end of the enclosing scope) when eligible.
    #[allow(
        clippy::too_many_arguments,
        reason = "receives checked index_expr pieces directly from indexing.rs"
    )]
    pub(in crate::types) fn note_adaptive_read(
        &mut self,
        node: &Node,
        container_node: &Node,
        index_node: Option<&Node>,
        dict: &Dict,
        container_ty: &Type,
        key_ty: &Type,
        elem_ty: &Type,
        option_ty: &Type,
        fallback_worker: Option<IndexWorker>,
    ) -> Option<Type> {
        if !self.proofs.indexes {
            return None;
        }
        let index_node = index_node?;
        if container_node.kind == K::HoleExpr || index_node.kind == K::HoleExpr {
            return None;
        }
        let (operation, length, proven_type_args) =
            self.adaptive_target(dict, container_ty, key_ty, elem_ty)?;
        let key = node.range();
        let span = self.span(node);
        let read = self.build_read(
            operation,
            length,
            key,
            span,
            index_node,
            container_node,
            container_ty,
        );
        let result_ty = self.fresh();
        let fallback_type_args = match fallback_worker {
            Some(IndexWorker::ListGet) => vec![(Kind::Type, elem_ty.clone())],
            _ => Vec::new(),
        };
        self.proofs.adaptive_reads.push(AdaptiveRead {
            read,
            key,
            elem_ty: elem_ty.clone(),
            option_ty: option_ty.clone(),
            result_ty: result_ty.clone(),
            fallback_worker,
            fallback_dict: dict.clone(),
            proven_type_args,
            fallback_type_args,
        });
        Some(result_ty)
    }

    /// Lowers every unresolved adaptive read's result meta so inner `let`
    /// bindings (such as `let value = values[middle]`) never prematurely
    /// generalize `?r` before the enclosing scope proves or falls back.
    pub(in crate::types) fn lower_adaptive_metas(&mut self) {
        if self.proofs.adaptive_reads.is_empty() {
            return;
        }
        let tys: Vec<Type> = self
            .proofs
            .adaptive_reads
            .iter()
            .map(|r| r.result_ty.clone())
            .collect();
        for ty in &tys {
            self.store.lower(ty);
        }
    }

    /// Resolves adaptive reads introduced inside the `apart` scope currently
    /// closing (`leave_apart`).
    pub(in crate::types) fn resolve_current_adaptive_reads(&mut self) {
        let mark = self.proofs.held_adaptive_marks.pop().unwrap_or(0);
        self.resolve_adaptive_reads_since(mark);
    }

    /// Resolves all adaptive reads from `mark..` once all facts, loop
    /// back-edges, and surrounding context constraints in the scope are known.
    pub(in crate::types) fn resolve_adaptive_reads_since(&mut self, mark: usize) {
        if self.proofs.adaptive_reads.len() <= mark {
            return;
        }
        let reads: Vec<AdaptiveRead> = self.proofs.adaptive_reads.drain(mark..).collect();
        self.note_concrete_proof_ops();
        self.solve_classes(false);
        self.proofs.given = self.typing.dictionary_sites();
        let summaries: Vec<Option<Formula<Atom>>> = (0..self.proofs.contracts.len())
            .map(|i| self.check_summary(i))
            .collect();
        let needed_loops: Vec<LoopId> = reads
            .iter()
            .flat_map(|r| r.read.enclosing_loops.iter().copied())
            .collect();
        let loop_invariants = self.infer_loop_invariants_for(&needed_loops, &summaries);

        // Pass 1: resolve reads already constrained by context (demanding
        // `Option` or ruling out `Option`). Refresh concrete proof ops after
        // any proven read binds a meta so later reads that branch on its value
        // observe its concrete `Int` type.
        let mut unconstrained = Vec::new();
        for ar in reads {
            let (fits_elem, fits_opt, demands_option) = self.classify_adaptive_context(&ar);
            if demands_option || !fits_opt {
                if self.decide_adaptive_read(
                    ar,
                    fits_elem,
                    fits_opt,
                    demands_option,
                    &summaries,
                    &loop_invariants,
                ) {
                    self.note_concrete_proof_ops();
                }
            } else {
                unconstrained.push(ar);
            }
        }

        if unconstrained.is_empty() {
            return;
        }

        // Pass 2: among unconstrained reads, settle unproven fallbacks before
        // proven ones so shared metas (such as `if c then xs[i] else xs[0]`)
        // settle consistently to `Option` regardless of branch order.
        let mut proven = Vec::new();
        for ar in unconstrained {
            let (fits_elem, fits_opt, demands_option) = self.classify_adaptive_context(&ar);
            if demands_option {
                self.finish_adaptive_fallback(ar);
                continue;
            }
            if !fits_opt {
                self.decide_adaptive_read(
                    ar,
                    fits_elem,
                    fits_opt,
                    false,
                    &summaries,
                    &loop_invariants,
                );
                continue;
            }
            match self.check_read_proof(&ar.read, &summaries, &loop_invariants) {
                Ok(()) => proven.push(ar),
                Err(_) => self.finish_adaptive_fallback(ar),
            }
        }

        // Pass 3: finalize proven unconstrained reads, re-checking whether an
        // unproven sibling unified their shared meta to `Option`.
        for ar in proven {
            let (fits_elem, fits_opt, demands_option) = self.classify_adaptive_context(&ar);
            if demands_option {
                self.finish_adaptive_fallback(ar);
            } else if fits_elem {
                self.finish_adaptive_proven(ar);
            } else {
                self.decide_adaptive_read(
                    ar,
                    fits_elem,
                    fits_opt,
                    false,
                    &summaries,
                    &loop_invariants,
                );
            }
        }
    }

    /// Records already-concrete primitive `Int`/`Float` comparisons and `Int`
    /// arithmetic/literals in `proofs.compared` and `typing.numeric` without
    /// defaulting any inference meta or consuming pending operators/literals.
    pub(super) fn note_concrete_proof_ops(&mut self) {
        let lits: Vec<(Range, Type)> = self
            .literals
            .iter()
            .map(|l| (range(l.span), l.ty.clone()))
            .collect();
        for (at, ty) in lits {
            if self.whnf(&ty).is_lang(Lang::Int) {
                self.typing.numeric.entry(at).or_insert(Num::Int);
            }
        }
        let ops: Vec<(Range, Domain, Type)> = self
            .cx
            .operators
            .iter()
            .filter(|op| matches!(op.domain, Domain::Ordered | Domain::Numeric))
            .map(|op| (range(op.span), op.domain, op.ty.clone()))
            .collect();
        for (at, domain, ty) in ops {
            let head = self.whnf(&ty);
            match domain {
                Domain::Ordered => {
                    for num in [Num::Int, Num::Float] {
                        if head.is_lang(num.lang()) {
                            self.note_compared(at, num);
                            break;
                        }
                    }
                }
                Domain::Numeric => {
                    if head.is_lang(Lang::Int) {
                        self.typing.numeric.entry(at).or_insert(Num::Int);
                    }
                }
                Domain::Concat => {}
            }
        }
    }

    fn can_unify_types(&mut self, left: &Type, right: &Type) -> bool {
        self.inference_trial(|this| Err::<(), bool>(this.unify(left, right).is_ok()))
            .err()
            .unwrap_or(false)
    }

    fn classify_adaptive_context(&mut self, ar: &AdaptiveRead) -> (bool, bool, bool) {
        let res = self.whnf(&ar.result_ty);
        let unconstrained = matches!(res, Type::Meta(_))
            && !res
                .inference_meta_root()
                .is_some_and(|m| self.store.is_numeric(m));
        if unconstrained {
            return (true, true, false);
        }
        let fits_elem = self.can_unify_types(&ar.result_ty, &ar.elem_ty);
        let fits_opt = self.can_unify_types(&ar.result_ty, &ar.option_ty);
        let elem_is_meta = matches!(self.whnf(&ar.elem_ty), Type::Meta(_));
        let res_is_option = res.spine().0.is_lang(Lang::Option);
        let demands_option = fits_opt && (!fits_elem || (res_is_option && elem_is_meta));
        (fits_elem, fits_opt, demands_option)
    }

    fn decide_adaptive_read(
        &mut self,
        ar: AdaptiveRead,
        fits_elem: bool,
        fits_opt: bool,
        demands_option: bool,
        summaries: &[Option<Formula<Atom>>],
        loop_invariants: &[Vec<Formula<Atom>>],
    ) -> bool {
        if demands_option {
            self.finish_adaptive_fallback(ar);
            return false;
        }

        match self.check_read_proof(&ar.read, summaries, loop_invariants) {
            Ok(()) if fits_elem => {
                self.finish_adaptive_proven(ar);
                true
            }
            Ok(()) => {
                // Context already demands an unrelated type (neither `elem_ty` nor `Option elem_ty`).
                let elem = ar.elem_ty.clone();
                let res_ty = ar.result_ty.clone();
                let span = ar.read.span;
                self.finish_adaptive_proven(ar);
                self.expect(&elem, &res_ty, span);
                true
            }
            Err(_) if fits_opt => {
                self.finish_adaptive_fallback(ar);
                false
            }
            Err(failure) if fits_elem => {
                self.report_adaptive_unproven(&ar, failure);
                self.finish_adaptive_proven(ar);
                true
            }
            Err(_) => {
                let opt = ar.option_ty.clone();
                let res_ty = ar.result_ty.clone();
                let span = ar.read.span;
                self.finish_adaptive_fallback(ar);
                self.expect(&opt, &res_ty, span);
                false
            }
        }
    }

    fn finish_adaptive_proven(&mut self, ar: AdaptiveRead) {
        let _ = self.unify(&ar.result_ty, &ar.elem_ty);
        self.typing
            .builtin_index
            .insert(ar.key, IndexWorker::Proven(ar.read.operation));
        self.record_type_args(ar.key, ar.proven_type_args);
    }

    fn finish_adaptive_fallback(&mut self, ar: AdaptiveRead) {
        let _ = self.unify(&ar.result_ty, &ar.option_ty);
        if let Some(worker) = ar.fallback_worker {
            self.typing.builtin_index.insert(ar.key, worker);
            self.record_type_args(ar.key, ar.fallback_type_args);
        } else {
            self.record_dict(ar.read.span, 0, ar.fallback_dict);
        }
    }

    fn report_adaptive_unproven(&mut self, ar: &AdaptiveRead, failure: ProofFailure) {
        let expr = &self.text[ar.read.span.start as usize..ar.read.span.end as usize];
        let message = match failure {
            ProofFailure::NonCanonicalHashMap => format!(
                "cannot prove this key is in the map: only a map of `EqHash.Canonical` keys is read by proof, and this one has another witness; without a proof, `{expr}` returns an `Option` (handle it with `orelse` or `match`)"
            ),
            ProofFailure::Missing(missing) => {
                let (what, of) = match ar.read.proof {
                    bounds::Proof::Within(_) => ("index", "within the collection"),
                    bounds::Proof::Member(_) => ("key", "in the map"),
                };
                let once = read_once_hint(&ar.read, what);
                format!(
                    "cannot prove this {what} is {of}: nothing here establishes {}{once}; without a proof, `{expr}` returns an `Option` (handle it with `orelse` or `match`)",
                    missing.join(" and ")
                )
            }
        };
        self.error(codes::T142, ar.read.span, message);
    }

    /// Identifies the proven read lang item, optional length lang item, and
    /// proven callee type arguments for a concrete built-in `Index` instance.
    fn adaptive_target(
        &self,
        dict: &Dict,
        container_ty: &Type,
        key_ty: &Type,
        elem_ty: &Type,
    ) -> Option<AdaptiveTarget> {
        let Dict::Instance { module, .. } = dict else {
            return None;
        };
        if !self.env.is_builtin(module) {
            return None;
        }
        let (bare, _) = self.whnf_captured(container_ty);
        let (head, args) = bare.spine();
        let available = |op: Lang| {
            lang::table()
                .find(op)
                .is_some_and(|item| self.env.value(&item.entity()).is_some())
        };
        if head.is_lang(Lang::List) && available(Lang::ListGetProven) {
            return Some((
                Lang::ListGetProven,
                Some(Lang::ListLength),
                vec![(Kind::Type, elem_ty.clone())],
            ));
        }
        if head.is_lang(Lang::Bytes) && available(Lang::BytesGetProven) {
            return Some((Lang::BytesGetProven, Some(Lang::BytesLength), Vec::new()));
        }
        let Type::Con {
            module: ty_mod,
            name: ty_name,
        } = head
        else {
            return None;
        };
        if ty_name == "Chunk"
            && lang::table()
                .find(Lang::ChunkGetProven)
                .is_some_and(|item| {
                    item.module == *ty_mod && self.env.value(&item.entity()).is_some()
                })
        {
            return Some((
                Lang::ChunkGetProven,
                Some(Lang::ChunkSize),
                vec![(Kind::Type, elem_ty.clone())],
            ));
        }
        if ty_name == "Buffer"
            && lang::table()
                .find(Lang::BufferGetProven)
                .is_some_and(|item| {
                    item.module == *ty_mod && self.env.value(&item.entity()).is_some()
                })
            && let [loc, cap, _] = args[..]
        {
            return Some((
                Lang::BufferGetProven,
                Some(Lang::BufferLength),
                vec![
                    (Kind::Type, loc.clone()),
                    (Kind::Nat, cap.clone()),
                    (Kind::Type, elem_ty.clone()),
                ],
            ));
        }
        if ty_name == "HashMap"
            && lang::table()
                .find(Lang::HashMapGetProven)
                .is_some_and(|item| {
                    item.module == *ty_mod && self.env.value(&item.entity()).is_some()
                })
            && let [witness, _, _] = args[..]
        {
            return Some((
                Lang::HashMapGetProven,
                None,
                vec![
                    (Kind::Type, key_ty.clone()),
                    (Kind::Type, witness.clone()),
                    (Kind::Type, elem_ty.clone()),
                ],
            ));
        }
        None
    }
}

type AdaptiveTarget = (Lang, Option<Lang>, Vec<(Kind, Type)>);

/// Snapshot of proof-tracker lengths rolled back on speculative rec trials.
#[derive(Clone, Copy)]
pub(in crate::types) struct ProofTrialMark {
    reads: usize,
    adaptive_reads: usize,
    held_adaptive_marks: usize,
    loop_records: usize,
}

impl Checker<'_> {
    pub(in crate::types) fn mark_proof_trial(&self) -> ProofTrialMark {
        ProofTrialMark {
            reads: self.proofs.reads.len(),
            adaptive_reads: self.proofs.adaptive_reads.len(),
            held_adaptive_marks: self.proofs.held_adaptive_marks.len(),
            loop_records: self.proofs.loop_records.len(),
        }
    }

    pub(in crate::types) fn rollback_proof_trial(&mut self, mark: ProofTrialMark) {
        self.proofs.reads.truncate(mark.reads);
        self.proofs.adaptive_reads.truncate(mark.adaptive_reads);
        self.proofs
            .held_adaptive_marks
            .truncate(mark.held_adaptive_marks);
        self.proofs.loop_records.truncate(mark.loop_records);
        let _ = mem::take(&mut self.proofs.given);
    }
}
