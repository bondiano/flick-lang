//! Path-sensitive control-flow state for refinement proofs: reachability,
//! fallthrough facts past `break`/`continue`, exact loop exit targets, and
//! SSA versioning of `let mut` locals (`docs/formal/refinements.md` §10).

use std::collections::HashSet;
use std::rc::Rc;

use super::Checker;
use super::arith::ArithExpr;
use super::formula::{Fact, Raw, Value};
use super::logic::Formula;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::ty::Type;
use crate::types::typing::Range;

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
    /// Current SSA version of each tracked `let mut` local, keyed by binder
    /// byte offset.
    pub(super) versions: Vec<(u32, u32)>,
    /// Monotonically increasing SSA version counter (never decremented on
    /// restore, so distinct writes and joins always receive distinct versions).
    next_version: u32,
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
            versions: Vec::new(),
            next_version: 0,
            loops: Vec::new(),
            held_reachable: Vec::new(),
        }
    }
}

impl Flow {
    fn fresh_version(&mut self) -> u32 {
        self.next_version = self.next_version.saturating_add(1);
        self.next_version
    }

    pub(super) fn version_of(&self, at: u32) -> Option<u32> {
        self.versions
            .iter()
            .rev()
            .find(|(of, _)| *of == at)
            .map(|(_, ver)| *ver)
    }

    pub(super) fn set_version(&mut self, at: u32, ver: u32) {
        if let Some((_, existing)) = self.versions.iter_mut().rev().find(|(of, _)| *of == at) {
            *existing = ver;
        } else {
            self.versions.push((at, ver));
        }
    }
}

pub(super) struct LoopProofFrame {
    entry_facts: Vec<Fact>,
    entry_versions: Vec<(u32, u32)>,
    entry_reachable: bool,
    /// Outer `let mut` binders potentially assigned inside this loop.
    modified: Vec<u32>,
    /// Whether any reachable `break` resolved specifically to this loop frame.
    has_break: bool,
}

/// Saved refinement flow state at a control-flow fork.
#[derive(Clone)]
pub(in crate::types) struct FlowSnapshot {
    facts: Vec<Fact>,
    versions: Vec<(u32, u32)>,
    reachable: bool,
}

impl Checker<'_> {
    /// Captures the current path facts, versions, and reachability before branching.
    pub(in crate::types) fn proof_snapshot(&self) -> FlowSnapshot {
        if !self.proofs.enabled() {
            return FlowSnapshot {
                facts: Vec::new(),
                versions: Vec::new(),
                reachable: true,
            };
        }
        FlowSnapshot {
            facts: self.cx.facts.clone(),
            versions: self.cx.proof_flow.versions.clone(),
            reachable: self.cx.proof_flow.reachable,
        }
    }

    /// Restores path facts, versions, and reachability to a previously captured snapshot.
    pub(in crate::types) fn proof_restore(&mut self, snap: &FlowSnapshot) {
        if !self.proofs.enabled() {
            return;
        }
        self.cx.facts.clone_from(&snap.facts);
        self.cx.proof_flow.versions.clone_from(&snap.versions);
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

    /// The current proof `Value` of a tracked `let mut` local before a write.
    pub(in crate::types) fn proof_mut_current_value(&self, at: u32) -> Option<Value> {
        if !self.proofs.enabled() {
            return None;
        }
        let ver = self.cx.proof_flow.version_of(at)?;
        Some(self.proofs.mut_aliased(at, ver))
    }

    /// Initializes SSA tracking for a newly declared `let mut` local at `at`.
    pub(in crate::types) fn proof_init_mut(
        &mut self,
        at: u32,
        ty: Type,
        init: Option<Value>,
        arith: Option<ArithExpr>,
    ) {
        if !self.proofs.enabled() {
            return;
        }
        self.proofs.mut_types.push((at, ty));
        let ver = self.cx.proof_flow.fresh_version();
        self.cx.proof_flow.set_version(at, ver);
        if let Some(value) = init {
            self.proofs.mut_aliases.push(((at, ver), value));
        } else if let Some(expr) = arith {
            self.proofs.arith_defs.push((Value::Mut(at, ver), expr));
        }
    }

    /// Records a write to `let mut` local `at` on paths that complete the RHS.
    /// Does not apply the write if the RHS unconditionally exited (`!reachable`).
    pub(in crate::types) fn proof_write_mut(
        &mut self,
        at: u32,
        rhs: Option<Value>,
        arith: Option<ArithExpr>,
    ) {
        if !self.proofs.enabled() || !self.cx.proof_flow.reachable {
            return;
        }
        let ver = self.cx.proof_flow.fresh_version();
        self.cx.proof_flow.set_version(at, ver);
        if let Some(value) = rhs {
            self.proofs.mut_aliases.push(((at, ver), value));
        } else if let Some(expr) = arith {
            self.proofs.arith_defs.push((Value::Mut(at, ver), expr));
        }
    }

    /// Records the exact SSA version read by a `Binding::Mut` `NameExpr`.
    pub(in crate::types) fn proof_note_mut_read(&mut self, at_range: Range, binder_at: u32) {
        if !self.proofs.enabled() {
            return;
        }
        let ver = self.cx.proof_flow.version_of(binder_at).unwrap_or_else(|| {
            let fresh = self.cx.proof_flow.fresh_version();
            self.cx.proof_flow.set_version(binder_at, fresh);
            fresh
        });
        self.proofs.mut_reads.insert(at_range, (binder_at, ver));
    }

    /// Conservatively allocates fresh opaque versions for any tracked `let mut`
    /// local whose name appears as an assignment target inside `node`.
    pub(in crate::types) fn proof_invalidate_assigned_in(&mut self, node: &Node) {
        if !self.proofs.enabled() || self.cx.proof_flow.versions.is_empty() {
            return;
        }
        let assigned = collect_assigned_names(node, self.text);
        if assigned.is_empty() {
            return;
        }
        let modified = self.tracked_mut_binders_matching(&assigned);
        for at in modified {
            let ver = self.cx.proof_flow.fresh_version();
            self.cx.proof_flow.set_version(at, ver);
        }
    }

    fn tracked_mut_binders_matching(&self, names: &HashSet<&str>) -> Vec<u32> {
        let mut out = Vec::new();
        for &(at, _) in &self.cx.proof_flow.versions {
            let matches_name = self
                .cx
                .locals
                .iter()
                .rev()
                .find(|l| l.at == Some(at))
                .is_some_and(|l| names.contains(l.name.as_str()));
            if matches_name && !out.contains(&at) {
                out.push(at);
            }
        }
        out
    }

    /// Joins refinement flow across `branches` forked from `before`.
    ///
    /// - If every branch unconditionally exited, the join point is unreachable.
    /// - If exactly one branch falls through, its facts and versions carry past
    ///   the join (for example, `if low >= high then break None` carries `!(low >= high)`).
    /// - If two or more branches fall through, only facts present on every
    ///   continuing branch survive, and any `let mut` local whose version differs
    ///   across branches receives a fresh opaque join version.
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
                self.cx.proof_flow.versions.clone_from(&before.versions);
                self.cx.proof_flow.reachable = false;
            }
            [only] => {
                self.cx.facts.clone_from(&only.facts);
                self.cx.proof_flow.versions.clone_from(&only.versions);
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
                let mut joined_versions = Vec::with_capacity(before.versions.len());
                for &(at, _) in &before.versions {
                    let first_ver = snapshot_version(first, at);
                    let agreed = first_ver.filter(|v| {
                        rest.iter()
                            .all(|other| snapshot_version(other, at) == Some(*v))
                    });
                    let ver = agreed.unwrap_or_else(|| self.cx.proof_flow.fresh_version());
                    joined_versions.push((at, ver));
                }
                self.cx.facts = common;
                self.cx.proof_flow.versions = joined_versions;
                self.cx.proof_flow.reachable = true;
            }
        }
    }

    /// Enters a loop frame in lockstep with `cx.mutation.loops`, assigning fresh
    /// header versions to every outer `let mut` local potentially modified in
    /// `node` so pre-loop facts never leak across iterations without a verified
    /// invariant.
    pub(in crate::types) fn proof_enter_loop(&mut self, node: &Node) {
        if !self.proofs.enabled() {
            return;
        }
        let entry_facts = self.cx.facts.clone();
        let entry_versions = self.cx.proof_flow.versions.clone();
        let entry_reachable = self.cx.proof_flow.reachable;
        let assigned = collect_assigned_names(node, self.text);
        let modified = self.tracked_mut_binders_matching(&assigned);
        for &at in &modified {
            let hdr_ver = self.cx.proof_flow.fresh_version();
            self.cx.proof_flow.set_version(at, hdr_ver);
        }
        self.cx.proof_flow.loops.push(LoopProofFrame {
            entry_facts,
            entry_versions,
            entry_reachable,
            modified,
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

    /// Leaves the innermost loop frame, dropping loop-local facts and assigning
    /// fresh post-loop opaque versions to every modified outer `let mut` local
    /// while preserving unmodified outer locals.
    pub(in crate::types) fn proof_leave_loop(&mut self, kind: LoopKind) {
        if !self.proofs.enabled() {
            return;
        }
        let Some(frame) = self.cx.proof_flow.loops.pop() else {
            return;
        };
        let mut post_versions = Vec::with_capacity(frame.entry_versions.len());
        for (at, entry_ver) in frame.entry_versions {
            let ver = if frame.modified.contains(&at) {
                self.cx.proof_flow.fresh_version()
            } else {
                entry_ver
            };
            post_versions.push((at, ver));
        }
        self.cx.facts = frame.entry_facts;
        self.cx.proof_flow.versions = post_versions;
        self.cx.proof_flow.reachable = match kind {
            LoopKind::Infinite => frame.entry_reachable && frame.has_break,
            LoopKind::Conditional => frame.entry_reachable,
        };
    }
}

fn snapshot_version(snap: &FlowSnapshot, at: u32) -> Option<u32> {
    snap.versions
        .iter()
        .rev()
        .find(|(of, _)| *of == at)
        .map(|(_, ver)| *ver)
}

/// Collects identifier names written by any `AssignStmt` inside `node` (stopping
/// at deferred boundaries `fun`/`task`/`lazy`, which cannot assign outer
/// `let mut` variables).
fn collect_assigned_names<'t>(node: &Node, text: &'t str) -> HashSet<&'t str> {
    let mut names = HashSet::new();
    collect_assigned_names_rec(node, text, &mut names);
    names
}

fn collect_assigned_names_rec<'t>(node: &Node, text: &'t str, out: &mut HashSet<&'t str>) {
    if matches!(
        node.kind,
        K::FunExpr | K::ClauseFunExpr | K::TaskExpr | K::LazyExpr
    ) {
        return;
    }
    if node.kind == K::AssignStmt
        && let Some(target) = node.nodes().next()
        && !matches!(target.kind, K::FieldExpr | K::IndexExpr)
        && let Some(tok) = target.child_tokens().find(|t| t.kind == K::Ident)
    {
        out.insert(tok.text(text));
    }
    for child in node.nodes() {
        collect_assigned_names_rec(child, text, out);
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

    #[test]
    fn shadowed_mut_does_not_overwrite_outer_snapshot() {
        let source = "\
module App.FlowTest exposing (..)
import List

shadow : Int -> Int -> List Int -> Int
let shadow a b xs =
  let mut i = a
  i = i + 1
  if i >= 0 && i < List.length xs then {
    let outer = i
    let _ =
      let mut i = b
      i = i - 1
      i
    List.get_proven outer xs
  } else
    0
";
        assert_eq!(errors(source), Vec::<(String, String)>::new());
    }

    #[test]
    fn aborted_rhs_assignment_does_not_write_on_fallthrough_path() {
        let source = "\
module App.FlowTest exposing (..)
import List

aborted_write : Bool -> Int -> List Int -> Option Int
let aborted_write flag start xs =
  let mut i = start
  i = i + 1
  loop {
    if i < 0 || i >= List.length xs then break None
    if flag then i = break None
    let snap = i
    break (Some (List.get_proven snap xs))
  }
";
        assert_eq!(errors(source), Vec::<(String, String)>::new());
    }
}
