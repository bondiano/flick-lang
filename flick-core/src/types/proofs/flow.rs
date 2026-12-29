//! Path-sensitive control-flow state for refinement proofs: reachability,
//! fallthrough facts past `break`/`continue`, exact loop exit targets, and
//! SSA versioning of `let mut` locals (`docs/formal/refinements.md` §10).

use std::mem;
use std::rc::Rc;

use super::Checker;
use super::arith::ArithExpr;
use super::formula::{Raw, Value};
use super::logic::Formula;
use super::loops::{LoopId, LoopRecord, MAX_LOOP_PATHS, PathState};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::ty::Type;
use crate::types::typing::Range;

/// Loop termination form: `loop` exits only via `break`, `while`/`for` via condition.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::types) enum LoopKind {
    Infinite,
    Conditional,
}

/// Loop exit direction.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::types) enum ExitKind {
    Break,
    Continue,
}

/// Per-item control-flow state for refinement proofs.
pub(in crate::types) struct Flow {
    /// False after an unconditional `break` or `continue` on the current path.
    pub(super) reachable: bool,
    /// Current SSA version of each tracked `let mut` local (`(binder_offset, version)`).
    pub(super) versions: Vec<(u32, u32)>,
    /// Monotonic SSA version counter (never decremented on restore).
    next_version: u32,
    /// Active loop frames, parallel to `cx.mutation.loops` when proofs are enabled.
    pub(super) loops: Vec<LoopProofFrame>,
    /// Start of the current (non-deferred) body in `loops`.
    pub(super) loop_floor: usize,
    /// Bounded path states inside active loops for correlated branch updates.
    pub(super) paths: Vec<PathState>,
    /// Saved `reachable`, `paths`, and `loop_floor` across deferred bodies.
    pub(super) held_reachable: Vec<bool>,
    pub(super) held_paths: Vec<Vec<PathState>>,
    pub(super) held_loop_floors: Vec<usize>,
    /// Snapshot arena indexed by `FlowSnapshot(idx + 1)`.
    snaps: Vec<FlowSnapshotData>,
}

impl Default for Flow {
    fn default() -> Self {
        Self {
            reachable: true,
            versions: Vec::new(),
            next_version: 0,
            loops: Vec::new(),
            loop_floor: 0,
            paths: Vec::new(),
            held_reachable: Vec::new(),
            held_paths: Vec::new(),
            held_loop_floors: Vec::new(),
            snaps: Vec::new(),
        }
    }
}

impl Flow {
    fn fresh_version(&mut self) -> u32 {
        self.next_version = self.next_version.saturating_add(1);
        self.next_version
    }

    pub(super) fn version_of(&self, at: u32) -> Option<u32> {
        version_in(&self.versions, at)
    }

    pub(super) fn set_version(&mut self, at: u32, ver: u32) {
        set_version_in(&mut self.versions, at, ver);
    }
}

pub(super) fn version_in(versions: &[(u32, u32)], at: u32) -> Option<u32> {
    for &(of, ver) in versions.iter().rev() {
        if of == at {
            return Some(ver);
        }
    }
    None
}

fn set_version_in(versions: &mut Vec<(u32, u32)>, at: u32, ver: u32) {
    for (of, existing) in versions.iter_mut().rev() {
        if *of == at {
            *existing = ver;
            return;
        }
    }
    versions.push((at, ver));
}

pub(super) struct LoopProofFrame {
    pub(super) id: LoopId,
    entry: PathState,
    entry_paths: Vec<PathState>,
    entry_reachable: bool,
    /// Outer `let mut` binders potentially assigned inside this loop.
    modified: Vec<u32>,
    /// Whether any reachable `break` resolved specifically to this loop frame.
    has_break: bool,
}

/// Copyable handle to a saved refinement flow snapshot (`0` = proofs disabled).
#[derive(Clone, Copy)]
pub(in crate::types) struct FlowSnapshot(usize);

struct FlowSnapshotData {
    state: PathState,
    paths: Vec<PathState>,
    reachable: bool,
}

impl Checker<'_> {
    /// Captures the current path facts, versions, and reachability before branching.
    #[inline(never)]
    pub(in crate::types) fn proof_snapshot(&mut self) -> FlowSnapshot {
        if !self.proofs.enabled() {
            return FlowSnapshot(0);
        }
        let data = FlowSnapshotData {
            state: PathState {
                facts: self.cx.facts.clone(),
                versions: self.cx.proof_flow.versions.clone(),
            },
            paths: self.cx.proof_flow.paths.clone(),
            reachable: self.cx.proof_flow.reachable,
        };
        self.cx.proof_flow.snaps.push(data);
        FlowSnapshot(self.cx.proof_flow.snaps.len())
    }

    /// Restores path facts, versions, and reachability to a previously captured snapshot.
    #[inline(never)]
    pub(in crate::types) fn proof_restore(&mut self, snap: FlowSnapshot) {
        let Some(idx) = snap.0.checked_sub(1) else {
            return;
        };
        let Some(inner) = self.cx.proof_flow.snaps.get(idx) else {
            return;
        };
        self.cx.facts.clone_from(&inner.state.facts);
        self.cx
            .proof_flow
            .versions
            .clone_from(&inner.state.versions);
        self.cx.proof_flow.paths.clone_from(&inner.paths);
        self.cx.proof_flow.reachable = inner.reachable;
    }

    /// Records `fact == result` on the current path.
    #[inline(never)]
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
            for path in &mut self.cx.proof_flow.paths {
                path.facts.push((Rc::clone(fact), result));
            }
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
    #[inline(never)]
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
        self.record_mut_version(at, init, arith);
    }

    /// Records a write to `let mut` local `at` on paths that complete the RHS.
    /// Does not apply the write if the RHS unconditionally exited (`!reachable`).
    #[inline(never)]
    pub(in crate::types) fn proof_write_mut(
        &mut self,
        at: u32,
        rhs: Option<Value>,
        arith: Option<ArithExpr>,
    ) {
        if !self.proofs.enabled() || !self.cx.proof_flow.reachable {
            return;
        }
        self.record_mut_version(at, rhs, arith);
    }

    fn record_mut_version(&mut self, at: u32, alias: Option<Value>, arith: Option<ArithExpr>) {
        let ver = self.cx.proof_flow.fresh_version();
        self.cx.proof_flow.set_version(at, ver);
        for path in &mut self.cx.proof_flow.paths {
            set_version_in(&mut path.versions, at, ver);
        }
        if let Some(value) = alias {
            self.proofs.mut_aliases.push(((at, ver), value));
        } else if let Some(expr) = arith {
            self.proofs.arith_defs.push((Value::Mut(at, ver), expr));
        }
    }

    /// Records the exact SSA version read by a `Binding::Mut` `NameExpr`.
    #[inline(never)]
    pub(in crate::types) fn proof_note_mut_read(&mut self, at_range: Range, binder_at: u32) {
        if !self.proofs.enabled() {
            return;
        }
        let ver = self.cx.proof_flow.version_of(binder_at).unwrap_or_else(|| {
            let fresh = self.cx.proof_flow.fresh_version();
            self.cx.proof_flow.set_version(binder_at, fresh);
            fresh
        });
        self.proofs.mut_reads.push((at_range, binder_at, ver));
    }

    /// Conservatively allocates fresh opaque versions for any tracked `let mut`
    /// local whose name appears as an assignment target inside `node`.
    #[inline(never)]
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
            for path in &mut self.cx.proof_flow.paths {
                set_version_in(&mut path.versions, at, ver);
            }
        }
    }

    fn tracked_mut_binders_matching(&self, names: &[&str]) -> Vec<u32> {
        let mut out = Vec::new();
        for &(at, _) in &self.cx.proof_flow.versions {
            let matches_name = self
                .cx
                .locals
                .iter()
                .rev()
                .find(|l| l.at == Some(at))
                .is_some_and(|l| names.contains(&l.name.as_str()));
            if matches_name && !out.contains(&at) {
                out.push(at);
            }
        }
        out
    }

    /// Joins flow across `branches` forked from `before` (0 continuing -> unreachable,
    /// 1 -> carry its facts/versions, >=2 -> intersect facts and allocate fresh join
    /// versions for disagreeing `let mut` locals).
    #[inline(never)]
    pub(in crate::types) fn proof_join_branches(
        &mut self,
        before: FlowSnapshot,
        branches: &[FlowSnapshot],
    ) {
        let Some(before_idx) = before.0.checked_sub(1) else {
            return;
        };
        if before_idx >= self.cx.proof_flow.snaps.len() {
            return;
        }
        let in_loop = self.cx.proof_flow.loops.len() > self.cx.proof_flow.loop_floor;
        let (mut merged, fresh_needed) =
            merge_snapshots(&self.cx.proof_flow.snaps, before_idx, branches, in_loop);
        if fresh_needed {
            for (_, ver) in &mut merged.state.versions {
                if *ver == 0 {
                    *ver = self.cx.proof_flow.fresh_version();
                }
            }
        }
        self.cx.facts = merged.state.facts;
        self.cx.proof_flow.versions = merged.state.versions;
        self.cx.proof_flow.reachable = merged.reachable;
        if in_loop {
            if merged.reachable && merged.paths.is_empty() {
                self.cx.proof_flow.paths = vec![PathState {
                    facts: self.cx.facts.clone(),
                    versions: self.cx.proof_flow.versions.clone(),
                }];
            } else {
                self.cx.proof_flow.paths = merged.paths;
            }
        }
        self.cx.proof_flow.snaps.truncate(before_idx);
    }

    /// Enters a loop frame in lockstep with `cx.mutation.loops`, allocating fresh
    /// header versions for outer `let mut` locals potentially assigned in `node`.
    #[inline(never)]
    pub(in crate::types) fn proof_enter_loop(&mut self, node: &Node) {
        if !self.proofs.enabled() {
            return;
        }
        let entry = PathState {
            facts: self.cx.facts.clone(),
            versions: self.cx.proof_flow.versions.clone(),
        };
        let entry_paths = mem::take(&mut self.cx.proof_flow.paths);
        let entry_reachable = self.cx.proof_flow.reachable;
        let assigned = collect_assigned_names(node, self.text);
        let modified = self.tracked_mut_binders_matching(&assigned);
        let mut modified_hdr = Vec::with_capacity(modified.len());
        for &at in &modified {
            let hdr_ver = self.cx.proof_flow.fresh_version();
            self.cx.proof_flow.set_version(at, hdr_ver);
            modified_hdr.push((at, hdr_ver));
        }
        let parent = (self.cx.proof_flow.loops.len() > self.cx.proof_flow.loop_floor)
            .then(|| self.cx.proof_flow.loops.last().map(|f| f.id))
            .flatten();
        let id = self.proofs.loop_records.len();
        let supported = entry_reachable && matches!(node.kind, K::LoopExpr | K::WhileExpr);
        self.proofs.loop_records.push(LoopRecord {
            parent,
            entry: entry.clone(),
            modified: modified_hdr,
            back_edges: Vec::new(),
            supported,
            has_reads: false,
            read_lengths: Vec::new(),
        });
        if entry_reachable {
            self.cx.proof_flow.paths = vec![PathState {
                facts: self.cx.facts.clone(),
                versions: self.cx.proof_flow.versions.clone(),
            }];
        }
        self.cx.proof_flow.loops.push(LoopProofFrame {
            id,
            entry,
            entry_paths,
            entry_reachable,
            modified,
            has_break: false,
        });
    }

    /// Records a resolved `break` or `continue` targeting `cx.mutation.loops[target_idx]`.
    #[inline(never)]
    pub(in crate::types) fn proof_on_loop_exit(&mut self, target_idx: usize, kind: ExitKind) {
        if !self.proofs.enabled() || !self.cx.proof_flow.reachable {
            return;
        }
        if let Some(frame) = self.cx.proof_flow.loops.get_mut(target_idx) {
            let target_id = frame.id;
            match kind {
                ExitKind::Break => frame.has_break = true,
                ExitKind::Continue => self.record_back_edges_to(target_id),
            }
        }
        self.cx.proof_flow.reachable = false;
        self.cx.proof_flow.paths.clear();
    }

    /// Leaves the innermost loop frame, restoring pre-loop facts and allocating
    /// fresh post-loop versions for modified outer `let mut` locals.
    #[inline(never)]
    pub(in crate::types) fn proof_leave_loop(&mut self, kind: LoopKind) {
        if !self.proofs.enabled() {
            return;
        }
        let Some(frame) = self.cx.proof_flow.loops.pop() else {
            return;
        };
        let mut post_versions = Vec::with_capacity(frame.entry.versions.len());
        let mut post_updates = Vec::new();
        for (at, entry_ver) in frame.entry.versions {
            let ver = if frame.modified.contains(&at) {
                let fresh = self.cx.proof_flow.fresh_version();
                post_updates.push((at, fresh));
                fresh
            } else {
                entry_ver
            };
            post_versions.push((at, ver));
        }
        let mut restored_paths = frame.entry_paths;
        for path in &mut restored_paths {
            for &(at, fresh) in &post_updates {
                set_version_in(&mut path.versions, at, fresh);
            }
        }
        self.cx.facts = frame.entry.facts;
        self.cx.proof_flow.versions = post_versions;
        self.cx.proof_flow.paths = restored_paths;
        self.cx.proof_flow.reachable = match kind {
            LoopKind::Infinite => frame.entry_reachable && frame.has_break,
            LoopKind::Conditional => frame.entry_reachable,
        };
    }
}

fn live_snap(snaps: &[FlowSnapshotData], snap: FlowSnapshot) -> Option<&FlowSnapshotData> {
    let inner = snaps.get(snap.0.checked_sub(1)?)?;
    inner.reachable.then_some(inner)
}

fn merge_snapshots(
    snaps: &[FlowSnapshotData],
    before_idx: usize,
    branches: &[FlowSnapshot],
    in_loop: bool,
) -> (FlowSnapshotData, bool) {
    let before = &snaps[before_idx];
    let mut first_live: Option<&FlowSnapshotData> = None;
    let mut live_count = 0usize;
    let mut total_paths = 0usize;
    for &snap in branches {
        if let Some(inner) = live_snap(snaps, snap) {
            if first_live.is_none() {
                first_live = Some(inner);
            }
            live_count += 1;
            total_paths += inner.paths.len();
        }
    }
    let Some(first) = first_live else {
        return (
            FlowSnapshotData {
                state: before.state.clone(),
                paths: Vec::new(),
                reachable: false,
            },
            false,
        );
    };
    if live_count == 1 {
        return (
            FlowSnapshotData {
                state: first.state.clone(),
                paths: first.paths.clone(),
                reachable: true,
            },
            false,
        );
    }
    let mut common = Vec::new();
    for (f, r) in &first.state.facts {
        let mut in_all = true;
        for &snap in branches {
            let Some(other) = live_snap(snaps, snap) else {
                continue;
            };
            if !other
                .state
                .facts
                .iter()
                .any(|(g, r2)| *r == *r2 && Rc::ptr_eq(f, g))
            {
                in_all = false;
                break;
            }
        }
        if in_all {
            common.push((Rc::clone(f), *r));
        }
    }
    let mut fresh_needed = false;
    let mut joined_versions = Vec::with_capacity(before.state.versions.len());
    for &(at, _) in &before.state.versions {
        let first_ver = version_in(&first.state.versions, at);
        let mut agreed = first_ver;
        if let Some(v) = first_ver {
            for &snap in branches {
                if let Some(other) = live_snap(snaps, snap)
                    && version_in(&other.state.versions, at) != Some(v)
                {
                    agreed = None;
                    break;
                }
            }
        }
        if let Some(ver) = agreed {
            joined_versions.push((at, ver));
        } else {
            fresh_needed = true;
            joined_versions.push((at, 0));
        }
    }
    let mut paths = Vec::new();
    if in_loop && total_paths > 0 && total_paths <= MAX_LOOP_PATHS {
        paths.reserve(total_paths);
        for &snap in branches {
            if let Some(other) = live_snap(snaps, snap) {
                for p in &other.paths {
                    paths.push(p.clone());
                }
            }
        }
    }
    (
        FlowSnapshotData {
            state: PathState {
                facts: common,
                versions: joined_versions,
            },
            paths,
            reachable: true,
        },
        fresh_needed,
    )
}

/// Collects identifier names written by any `AssignStmt` inside `node` (stopping
/// at deferred boundaries `fun`/`task`/`lazy`, which cannot assign outer
/// `let mut` variables).
fn collect_assigned_names<'t>(node: &Node, text: &'t str) -> Vec<&'t str> {
    let mut names = Vec::new();
    collect_assigned_names_rec(node, text, &mut names);
    names
}

fn collect_assigned_names_rec<'t>(node: &Node, text: &'t str, out: &mut Vec<&'t str>) {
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
        let name = tok.text(text);
        if !out.contains(&name) {
            out.push(name);
        }
    }
    for child in node.nodes() {
        collect_assigned_names_rec(child, text, out);
    }
}
