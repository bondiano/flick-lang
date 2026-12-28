//! Path-sensitive control-flow state for refinement proofs: reachability,
//! fallthrough facts past `break`/`continue`, and exact loop exit targets
//! (`docs/formal/refinements.md` §10).

use std::rc::Rc;

use super::Checker;
use super::formula::{Fact, Raw};
use super::logic::Formula;

/// Whether a loop can terminate on its own condition (`while`, `for`) or exits
/// only through an explicit `break` targeting it (`loop`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::types) enum LoopKind {
    Infinite,
    Conditional,
}

/// Whether a loop exit leaves the target loop or starts its next iteration.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::types) enum ExitKind {
    Break,
    Continue,
}

/// Control-flow state for refinement proofs within one top-level item.
pub(in crate::types) struct Flow {
    /// Whether execution can reach the current point without having taken an
    /// unconditional `break` or `continue`.
    pub(super) reachable: bool,
    /// Active loop frames, parallel to `cx.mutation.loops` when proofs are
    /// enabled.
    pub(super) loops: Vec<LoopProofFrame>,
    /// Saved `reachable` flags across deferred bodies (`fun`, `task`, lazy
    /// `for`, handler arm, `defer`).
    pub(super) held_reachable: Vec<bool>,
}

impl Default for Flow {
    fn default() -> Self {
        Self {
            reachable: true,
            loops: Vec::new(),
            held_reachable: Vec::new(),
        }
    }
}

pub(super) struct LoopProofFrame {
    entry_facts: Vec<Fact>,
    entry_reachable: bool,
    /// Whether any reachable `break` resolved specifically to this loop frame.
    has_break: bool,
}

/// Saved refinement flow state at a control-flow fork.
#[derive(Clone)]
pub(in crate::types) struct FlowSnapshot {
    facts: Vec<Fact>,
    reachable: bool,
}

impl Checker<'_> {
    /// Captures the current path facts and reachability before branching.
    pub(in crate::types) fn proof_snapshot(&self) -> FlowSnapshot {
        if !self.proofs.enabled() {
            return FlowSnapshot {
                facts: Vec::new(),
                reachable: true,
            };
        }
        FlowSnapshot {
            facts: self.cx.facts.clone(),
            reachable: self.cx.proof_flow.reachable,
        }
    }

    /// Restores path facts and reachability to a previously captured snapshot.
    pub(in crate::types) fn proof_restore(&mut self, snap: &FlowSnapshot) {
        if !self.proofs.enabled() {
            return;
        }
        self.cx.facts.clone_from(&snap.facts);
        self.cx.proof_flow.reachable = snap.reachable;
    }

    /// Records `fact == result` on the current path.
    pub(in crate::types) fn proof_push_fact(
        &mut self,
        fact: Option<&Rc<Formula<Raw>>>,
        result: bool,
    ) {
        if !self.proofs.enabled() {
            return;
        }
        if let Some(fact) = fact {
            self.cx.facts.push((Rc::clone(fact), result));
        }
    }

    /// Joins refinement flow across `branches` forked from `before`.
    ///
    /// - If every branch unconditionally exited, the join point is unreachable.
    /// - If exactly one branch falls through, its facts carry past the join
    ///   (for example, `if low >= high then break None` carries `!(low >= high)`).
    /// - If two or more branches fall through, only facts present on every
    ///   continuing branch survive.
    pub(in crate::types) fn proof_join_branches(
        &mut self,
        before: &FlowSnapshot,
        branches: &[FlowSnapshot],
    ) {
        if !self.proofs.enabled() {
            return;
        }
        let continuing: Vec<&FlowSnapshot> = branches.iter().filter(|b| b.reachable).collect();
        match continuing.as_slice() {
            [] => {
                self.cx.facts.clone_from(&before.facts);
                self.cx.proof_flow.reachable = false;
            }
            [only] => {
                self.cx.facts.clone_from(&only.facts);
                self.cx.proof_flow.reachable = true;
            }
            [first, rest @ ..] => {
                let common: Vec<Fact> = first
                    .facts
                    .iter()
                    .filter(|(f, r)| {
                        rest.iter().all(|other| {
                            other
                                .facts
                                .iter()
                                .any(|(g, r2)| *r == *r2 && Rc::ptr_eq(f, g))
                        })
                    })
                    .cloned()
                    .collect();
                self.cx.facts = common;
                self.cx.proof_flow.reachable = true;
            }
        }
    }

    /// Enters a loop frame in lockstep with `cx.mutation.loops`.
    pub(in crate::types) fn proof_enter_loop(&mut self) {
        if !self.proofs.enabled() {
            return;
        }
        self.cx.proof_flow.loops.push(LoopProofFrame {
            entry_facts: self.cx.facts.clone(),
            entry_reachable: self.cx.proof_flow.reachable,
            has_break: false,
        });
    }

    /// Records a resolved `break` or `continue` targeting `cx.mutation.loops[target_idx]`.
    pub(in crate::types) fn proof_on_loop_exit(&mut self, target_idx: usize, kind: ExitKind) {
        if !self.proofs.enabled() || !self.cx.proof_flow.reachable {
            return;
        }
        if kind == ExitKind::Break
            && let Some(frame) = self.cx.proof_flow.loops.get_mut(target_idx)
        {
            frame.has_break = true;
        }
        self.cx.proof_flow.reachable = false;
    }

    /// Leaves the innermost loop frame, dropping loop-local facts so they never
    /// escape into later iterations or after the loop.
    pub(in crate::types) fn proof_leave_loop(&mut self, kind: LoopKind) {
        if !self.proofs.enabled() {
            return;
        }
        let Some(frame) = self.cx.proof_flow.loops.pop() else {
            return;
        };
        self.cx.facts = frame.entry_facts;
        self.cx.proof_flow.reachable = match kind {
            LoopKind::Infinite => frame.entry_reachable && frame.has_break,
            LoopKind::Conditional => frame.entry_reachable,
        };
    }
}

#[cfg(test)]
mod tests {
    use crate::diagnostics::{Severity, codes};
    use crate::source::SourceMap;

    fn errors(source: &str) -> Vec<(String, String)> {
        let mut sources = SourceMap::default();
        let file = sources.add("flow_test.fl", source);
        crate::check(&sources, file)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| (d.code.to_string(), d.message))
            .collect()
    }

    #[test]
    fn reversed_literal_guard_before_break_proves_read() {
        let source = "\
module App.FlowTest exposing (..)
import List

read_rev : Int -> List Int -> Option Int
let read_rev i values =
  loop {
    if 0 > i then break None
    if List.length values <= i then break None
    break (Some (List.get_proven i values))
  }
";
        assert_eq!(errors(source), Vec::<(String, String)>::new());
    }

    #[test]
    fn match_with_all_other_arms_breaking_carries_surviving_arm() {
        let source = "\
module App.FlowTest exposing (..)
import List

read_match : Bool -> Int -> List Int -> Option Int
let read_match ok i values =
  loop {
    match ok with
    | false -> break None
    | true ->
      if i < 0 then break None
    if i >= List.length values then break None
    break (Some (List.get_proven i values))
  }
";
        assert_eq!(errors(source), Vec::<(String, String)>::new());
    }

    #[test]
    fn non_strict_guard_does_not_prove_strict_inequality() {
        let source = "\
module App.FlowTest exposing (..)
import List

bad : Int -> List Int -> Option Int
let bad low values =
  let high = List.length values
  loop {
    if low < 0 then break None
    if low > high then break None
    break (Some (List.get_proven low values))
  }
";
        let errs = errors(source);
        assert_eq!(errs.len(), 1, "{errs:?}");
        assert_eq!(errs[0].0, codes::T142.to_string());
        assert!(errs[0].1.contains("`low < List.length values`"), "{errs:?}");
    }
}
