//! Two folds over one `let` list in one loop: `let ys = List.map f xs;
//! (List.sum ys, List.count_by p ys)` computes each element once, hands it to
//! both accumulators and builds no `ys`.
//!
//! The loop takes the place of the `let`. Until the last fold, only the folds
//! and expressions nothing can observe may run. At most one of the list and
//! the two folds may fail or diverge, and it still meets the elements in
//! their order, so the program ends as it did.
//!
//! The Lean proofs in `Formal/Equiv/ListFuse` cover one fold over a list. That
//! two folds may share its loop rests on the conditions above and on tests.

use std::vec::IntoIter;

use super::lets::{collect_block_uses, stmt_target_mut, stmt_target_ref};
use super::recognize::match_step;
use super::rewrite::emit_shared_segment;
use super::{
    FuseMode, Producer, Step, StepKind, classify_producer, collect_chain_steps, segment_end,
};
use crate::Known;
use crate::ir::{BinOp, Expr, ExprKind, Pat, Stmt};
use crate::opt::walk::{droppable, total};

/// Fuses the first list of a block that two folds share. Returns whether
/// there was one.
pub(super) fn fuse_shared(
    stmts: &mut Vec<Stmt>,
    result: &mut Expr,
    fresh: &mut usize,
    lang: &Known<'_>,
    mode: FuseMode,
) -> bool {
    if mode == FuseMode::MultiStepRange {
        return false;
    }
    let (uses, _) = collect_block_uses(stmts, result, lang);
    let found = (uses.iter().enumerate()).find_map(|(at, uses)| match *uses {
        Some((2, last)) => Some((at, shared_list(stmts, result, at, last, lang, mode)?)),
        _ => None,
    });
    let Some((at, shared)) = found else {
        return false;
    };
    let (run, results) = emit_shared_segment(shared.producer, shared.steps, fresh, lang);
    let mut results = results.into_iter();
    let targets = stmts[at + 1..].iter_mut().filter_map(stmt_target_mut);
    for target in targets.chain([result]) {
        replace_folds(target, &shared.name, lang, &mut results);
    }
    stmts.splice(at..=at, run);
    true
}

struct Shared {
    name: String,
    producer: Producer,
    /// The steps that make the list, then the two folds.
    steps: Vec<Step>,
}

/// The list the statement `at` binds, if one loop can run its two uses. The
/// second of them is in the statement `last`, or in `result` after them all.
fn shared_list(
    stmts: &[Stmt],
    result: &Expr,
    at: usize,
    last: usize,
    lang: &Known<'_>,
    mode: FuseMode,
) -> Option<Shared> {
    let Stmt::Let {
        pat: Pat::Bind(name),
        value,
        ..
    } = &stmts[at]
    else {
        return None;
    };
    let mut folds = Folds {
        name,
        lang,
        found: Vec::new(),
    };
    let mut bound = Vec::new();
    for stmt in &stmts[at + 1..last] {
        let unobserved = match stmt {
            Stmt::Let { pat, value, .. } => {
                pat.binders(&mut bound);
                pat.irrefutable() && folds.run_first(value)
            }
            Stmt::Var { name, value, .. } => {
                bound.push(name);
                folds.run_first(value)
            }
            Stmt::Fun { name, .. } => {
                bound.push(name);
                true
            }
            Stmt::Assign(_, value) | Stmt::Expr(value) => folds.run_first(value),
        };
        if !unobserved {
            return None;
        }
    }
    let end = stmts.get(last).map_or(Some(result), stmt_target_ref)?;
    if !folds.run_first(end) || folds.found.len() != 2 {
        return None;
    }
    // the folds move above the statements between, so they cannot read them
    let mut arguments = folds.found.iter().flat_map(|fold| &fold.args);
    if arguments.any(|arg| bound.iter().any(|name| arg.uses(name) > 0)) {
        return None;
    }

    let (mut steps, source) = collect_chain_steps(value, lang);
    if steps.iter().any(|step| step.kind.is_consumer()) {
        return None;
    }
    let (producer, source_total, generated) = classify_producer(source, lang);
    let left = mode == FuseMode::DeferKnownLists && producer.is_known_static(lang);
    steps.extend(folds.found);
    let end = segment_end(&producer, &steps, 0, generated, source_total, lang);
    (!left && end == steps.len()).then(|| Shared {
        name: name.clone(),
        producer,
        steps,
    })
}

/// The folds over the list `name`, in the order they run.
struct Folds<'a> {
    name: &'a str,
    lang: &'a Known<'a>,
    found: Vec<Step>,
}

impl Folds<'_> {
    /// Collects the folds of `e` until there are two. Returns `false` if
    /// something that can be observed may run before the second.
    fn run_first(&mut self, e: &Expr) -> bool {
        if self.found.len() == 2 {
            return true;
        }
        if is_fold_over(e, self.name, self.lang) {
            self.found.extend(collect_chain_steps(e, self.lang).0);
            return true;
        }
        if e.uses(self.name) == 0 {
            return droppable(e);
        }
        match &e.kind {
            ExprKind::Tuple(items) | ExprKind::List(items) => {
                items.iter().all(|item| self.run_first(item))
            }
            ExprKind::Record(fields) => fields.iter().all(|(_, value)| self.run_first(value)),
            ExprKind::Field(inner, _) | ExprKind::Not(inner) | ExprKind::Neg(_, inner) => {
                self.run_first(inner)
            }
            ExprKind::Binary(op, left, right) if !matches!(op, BinOp::And | BinOp::Or) => {
                self.run_first(left)
                    && self.run_first(right)
                    && (total(*op) || self.found.len() == 2)
            }
            // the call runs after its argument, and after both folds
            ExprKind::App { func, arg, .. } => {
                func.uses(self.name) == 0
                    && droppable(func)
                    && self.run_first(arg)
                    && self.found.len() == 2
            }
            _ => false,
        }
    }
}

/// Whether `e` reads the whole list `name` into one value, and its arguments
/// may be evaluated at any time.
fn is_fold_over(e: &Expr, name: &str, lang: &Known<'_>) -> bool {
    match_step(e, lang).is_some_and(|step| {
        matches!(
            step.kind,
            StepKind::Sum | StepKind::Length | StepKind::CountBy | StepKind::FoldLeft
        ) && matches!(&step.inner.kind, ExprKind::Local(list) if list == name)
            && (step.args.iter()).all(|arg| droppable(arg) && arg.uses(name) == 0)
    })
}

/// Puts `results` in the place of the folds over `name`, in their order.
fn replace_folds(e: &mut Expr, name: &str, lang: &Known<'_>, results: &mut IntoIter<Expr>) {
    if results.as_slice().is_empty() {
        return;
    }
    if is_fold_over(e, name, lang) {
        *e = results.next().expect("two results for two folds");
        return;
    }
    e.each_child_mut(&mut |child| replace_folds(child, name, lang, results));
}
