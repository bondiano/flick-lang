//! Bounded inductive loop-invariant inference and verification for proven
//! collection reads (`docs/formal/refinements.md` §10, `#2763`).
//!
//! Only loops enclosing at least one proven `get` read pay inference cost. For
//! each eligible `loop` / `while`, candidate bounds over modified primitive
//! `Int` locals are filtered against entry facts and then iteratively narrowed
//! (Houdini fixed point) until every surviving invariant is preserved on every
//! reachable back-edge (normal fallthrough and matching `continue`). Budget
//! exhaustion or unsupported constructs fail closed (`Vec::new()`).

use std::rc::Rc;

use super::Checker;
use super::arith::exact_i32_from_bits;
use super::discharge::Established;
use super::flow::version_in;
use super::formula::{Atom, Fact, Literal, Value};
use super::interval::{Bound, Op};
use super::logic::Formula;
use crate::types::lang::Lang;

/// Unique index of a recorded loop in `Proofs::loop_records`.
pub(super) type LoopId = usize;

/// Maximum distinct branch paths tracked inside a loop before collapsing to
/// the conservative joined state.
pub(super) const MAX_LOOP_PATHS: usize = 16;
/// Maximum recorded back-edges per loop; exceeding it marks the loop unsupported.
pub(super) const MAX_BACK_EDGES: usize = 64;
/// Maximum modified `Int` locals considered for invariant candidates per loop.
const MAX_MODIFIED_VARS: usize = 8;
/// Maximum upper/lower anchor values paired with modified locals.
const MAX_ANCHORS: usize = 8;
/// Maximum candidate invariants seeded per loop.
const MAX_CANDIDATES: usize = 64;
/// Maximum Houdini fixed-point iterations; non-convergence fails closed.
const MAX_HOUDINI_ROUNDS: usize = 16;

/// One tracked control-flow path inside an active loop body (also used for
/// recorded back-edges returning to a loop header).
#[derive(Clone)]
pub(super) struct PathState {
    pub(super) facts: Vec<Fact>,
    pub(super) versions: Vec<(u32, u32)>,
}

/// Per-loop proof metadata collected during the walk and solved at discharge.
pub(super) struct LoopRecord {
    pub(super) parent: Option<LoopId>,
    pub(super) entry: PathState,
    /// `(binder_offset, header_version)` for each outer `let mut` local
    /// potentially assigned inside this loop.
    pub(super) modified: Vec<(u32, u32)>,
    pub(super) back_edges: Vec<PathState>,
    pub(super) supported: bool,
    pub(super) has_reads: bool,
    /// Collection lengths referenced by proven reads inside this loop.
    pub(super) read_lengths: Vec<Value>,
}

/// Compact `Copy` endpoint of a candidate bound (`vars[i]`, `anchors[j]`, or `i32`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Endpoint {
    Var(u8),
    Anchor(u8),
    Const(i32),
}

impl Endpoint {
    fn resolve(self, vals: &[Value], anchors: &[Value]) -> Value {
        match self {
            Endpoint::Var(i) => vals[usize::from(i)].clone(),
            Endpoint::Anchor(i) => anchors[usize::from(i)].clone(),
            Endpoint::Const(k) => Value::Lit(Literal::Number(f64::from(k).to_bits())),
        }
    }
}

/// Candidate header invariant `lhs <= rhs` (or `lhs < rhs` when `strict`).
#[derive(Clone, Copy, PartialEq, Eq)]
struct Candidate {
    lhs: Endpoint,
    rhs: Endpoint,
    strict: bool,
}

impl Candidate {
    fn new(lhs: Endpoint, rhs: Endpoint, strict: bool) -> Self {
        Self { lhs, rhs, strict }
    }

    fn instantiate(self, vals: &[Value], anchors: &[Value]) -> Formula<Atom> {
        if !self.strict {
            match (self.lhs, self.rhs) {
                (Endpoint::Const(c), Endpoint::Var(i)) => {
                    return Formula::Atom(Atom::Compare {
                        value: vals[usize::from(i)].clone(),
                        op: Op::Ge,
                        bound: Bound::Int(c),
                    });
                }
                (Endpoint::Var(i), Endpoint::Const(c)) => {
                    return Formula::Atom(Atom::Compare {
                        value: vals[usize::from(i)].clone(),
                        op: Op::Le,
                        bound: Bound::Int(c),
                    });
                }
                _ => {}
            }
        }
        let (l, r) = if self.strict {
            (self.lhs, self.rhs)
        } else {
            (self.rhs, self.lhs)
        };
        let ord = Formula::Atom(Atom::Order {
            left: l.resolve(vals, anchors),
            op: Op::Lt,
            right: r.resolve(vals, anchors),
        });
        if self.strict {
            ord
        } else {
            Formula::Not(Box::new(ord))
        }
    }
}

impl Checker<'_> {
    /// Records the normal end-of-body back-edges for the innermost active loop
    /// before `proof_leave_loop` restores pre-loop facts and versions.
    #[inline(never)]
    pub(in crate::types) fn proof_finish_loop_body(&mut self) {
        if !self.proofs.enabled() || !self.cx.proof_flow.reachable {
            return;
        }
        let Some(frame) = self.cx.proof_flow.loops.last() else {
            return;
        };
        let loop_id = frame.id;
        self.record_back_edges_to(loop_id);
    }

    pub(super) fn record_back_edges_to(&mut self, loop_id: LoopId) {
        let Some(rec) = self.proofs.loop_records.get_mut(loop_id) else {
            return;
        };
        if !rec.supported {
            return;
        }
        let paths = &self.cx.proof_flow.paths;
        if paths.is_empty() {
            if rec.back_edges.len() >= MAX_BACK_EDGES {
                rec.supported = false;
                return;
            }
            rec.back_edges.push(PathState {
                facts: self.cx.facts.clone(),
                versions: self.cx.proof_flow.versions.clone(),
            });
            return;
        }
        if rec.back_edges.len() + paths.len() > MAX_BACK_EDGES {
            rec.supported = false;
            return;
        }
        for p in paths {
            rec.back_edges.push(p.clone());
        }
    }

    /// Active enclosing loop ids visible from the current (non-deferred) body.
    pub(super) fn active_enclosing_loops(&self) -> Vec<LoopId> {
        let frames = &self.cx.proof_flow.loops[self.cx.proof_flow.loop_floor..];
        let mut out = Vec::with_capacity(frames.len());
        for f in frames {
            out.push(f.id);
        }
        out
    }

    /// Marks every enclosing loop as containing a proven read and records
    /// associated collection lengths for candidate seeding.
    pub(super) fn note_loop_read(&mut self, enclosing: &[LoopId], lengths: &[Value]) {
        for &id in enclosing {
            if let Some(rec) = self.proofs.loop_records.get_mut(id) {
                rec.has_reads = true;
                for len in lengths {
                    if rec.read_lengths.len() < MAX_ANCHORS && !rec.read_lengths.contains(len) {
                        rec.read_lengths.push(len.clone());
                    }
                }
            }
        }
    }

    /// Infers and inductively validates header invariants for every loop that
    /// encloses a proven read (outermost to innermost).
    #[inline(never)]
    pub(super) fn infer_loop_invariants(
        &self,
        summaries: &[Option<Formula<Atom>>],
    ) -> Vec<Vec<Formula<Atom>>> {
        let count = self.proofs.loop_records.len();
        let mut validated: Vec<Vec<Formula<Atom>>> = vec![Vec::new(); count];
        for id in 0..count {
            let rec = &self.proofs.loop_records[id];
            if !rec.supported || !rec.has_reads {
                continue;
            }
            let parent_invs = rec.parent.map_or_default(|p| validated[p].as_slice());
            validated[id] = self.infer_single_loop(rec, parent_invs, summaries);
        }
        validated
    }

    /// Infers header invariants only for the requested loops and their
    /// ancestors (used when resolving adaptive `xs[i]` reads per scope).
    #[inline(never)]
    pub(super) fn infer_loop_invariants_for(
        &self,
        needed: &[LoopId],
        summaries: &[Option<Formula<Atom>>],
    ) -> Vec<Vec<Formula<Atom>>> {
        let count = self.proofs.loop_records.len();
        let mut validated: Vec<Vec<Formula<Atom>>> = vec![Vec::new(); count];
        if needed.is_empty() {
            return validated;
        }
        let mut active = vec![false; count];
        for &id in needed {
            let mut cur = Some(id);
            while let Some(c) = cur {
                if c >= count || active[c] {
                    break;
                }
                active[c] = true;
                cur = self.proofs.loop_records[c].parent;
            }
        }
        for id in 0..count {
            if !active[id] {
                continue;
            }
            let rec = &self.proofs.loop_records[id];
            if !rec.supported || !rec.has_reads {
                continue;
            }
            let parent_invs = rec.parent.map_or_default(|p| validated[p].as_slice());
            validated[id] = self.infer_single_loop(rec, parent_invs, summaries);
        }
        validated
    }

    fn infer_single_loop(
        &self,
        rec: &LoopRecord,
        parent_invs: &[Formula<Atom>],
        summaries: &[Option<Formula<Atom>>],
    ) -> Vec<Formula<Atom>> {
        let mut vars = Vec::new();
        for &(at, hdr) in &rec.modified {
            if self.is_mut_int(at) {
                vars.push((at, hdr));
                if vars.len() >= MAX_MODIFIED_VARS {
                    break;
                }
            }
        }
        if vars.is_empty() {
            return Vec::new();
        }

        let mut entry_vals = Vec::with_capacity(vars.len());
        let mut hdr_vals = Vec::with_capacity(vars.len());
        for &(at, hdr_ver) in &vars {
            entry_vals.push(self.version_value(&rec.entry.versions, at));
            hdr_vals.push(Value::Mut(at, hdr_ver));
        }
        let anchors = self.collect_anchors(rec, &entry_vals);
        let mut candidates = seed_candidates(vars.len(), &entry_vals, anchors.len());
        if candidates.is_empty() {
            return Vec::new();
        }

        let zero_lit = Value::Lit(Literal::Number(0.0_f64.to_bits()));
        let entry_subjects = collect_subjects(&[&entry_vals, &anchors], &zero_lit);
        let entry_est =
            self.established_with(&rec.entry.facts, parent_invs, &entry_subjects, summaries);
        filter_candidates(&mut candidates, &entry_est, &entry_vals, &anchors);
        if candidates.is_empty() {
            return Vec::new();
        }

        let mut converged = false;
        for _ in 0..MAX_HOUDINI_ROUNDS {
            let before = candidates.len();
            let mut assumed = Vec::with_capacity(parent_invs.len() + candidates.len());
            assumed.extend_from_slice(parent_invs);
            for &c in &candidates {
                assumed.push(c.instantiate(&hdr_vals, &anchors));
            }
            for edge in &rec.back_edges {
                let mut edge_vals = Vec::with_capacity(vars.len());
                for &(at, _) in &vars {
                    edge_vals.push(self.version_value(&edge.versions, at));
                }
                let subjects = collect_subjects(&[&hdr_vals, &edge_vals, &anchors], &zero_lit);
                let edge_est = self.established_with(&edge.facts, &assumed, &subjects, summaries);
                filter_candidates(&mut candidates, &edge_est, &edge_vals, &anchors);
                if candidates.is_empty() {
                    return Vec::new();
                }
            }
            if candidates.len() == before {
                converged = true;
                break;
            }
        }

        if !converged {
            return Vec::new();
        }

        let mut out = Vec::with_capacity(candidates.len());
        for &c in &candidates {
            out.push(c.instantiate(&hdr_vals, &anchors));
        }
        out
    }

    fn version_value(&self, versions: &[(u32, u32)], at: u32) -> Value {
        version_in(versions, at).map_or(Value::Mut(at, 0), |ver| self.proofs.mut_aliased(at, ver))
    }

    fn push_anchor(&self, anchors: &mut Vec<Value>, v: &Value) {
        if anchors.len() < MAX_ANCHORS
            && !matches!(v, Value::Lit(_) | Value::Once(_))
            && self.value_muts_are_int(v)
            && !anchors.contains(v)
        {
            anchors.push(v.clone());
        }
    }

    fn collect_anchors(&self, rec: &LoopRecord, entry_vals: &[Value]) -> Vec<Value> {
        let mut anchors = Vec::new();
        for len in &rec.read_lengths {
            self.push_anchor(&mut anchors, len);
        }
        for val in entry_vals {
            self.push_anchor(&mut anchors, val);
        }
        for (fact, _) in &rec.entry.facts {
            fact.each_atom(&mut |raw| match &raw.atom {
                Atom::Order { left, right, .. } => {
                    self.push_anchor(&mut anchors, left);
                    self.push_anchor(&mut anchors, right);
                }
                Atom::Compare { value, .. } => self.push_anchor(&mut anchors, value),
                _ => {}
            });
        }
        anchors
    }
}

fn collect_subjects<'a>(groups: &[&'a [Value]], extra: &'a Value) -> Vec<&'a Value> {
    let mut out = Vec::new();
    for group in groups {
        for v in *group {
            out.push(v);
        }
    }
    out.push(extra);
    out
}

fn filter_candidates(
    candidates: &mut Vec<Candidate>,
    est: &Established,
    vals: &[Value],
    anchors: &[Value],
) {
    let mut write = 0;
    for read in 0..candidates.len() {
        let c = candidates[read];
        if est.holds(&c.instantiate(vals, anchors)) == Some(true) {
            candidates[write] = c;
            write += 1;
        }
    }
    candidates.truncate(write);
}

fn push_candidate(out: &mut Vec<Candidate>, c: Candidate) {
    if out.len() < MAX_CANDIDATES && !out.contains(&c) {
        out.push(c);
    }
}

#[allow(
    clippy::cast_possible_truncation,
    reason = "var_count <= MAX_MODIFIED_VARS (8) and anchor_count <= MAX_ANCHORS (8)"
)]
fn seed_candidates(var_count: usize, entry_vals: &[Value], anchor_count: usize) -> Vec<Candidate> {
    let mut out = Vec::new();
    let vc = var_count as u8;
    let ac = anchor_count as u8;

    for i in 0..vc {
        push_candidate(
            &mut out,
            Candidate::new(Endpoint::Const(0), Endpoint::Var(i), false),
        );
    }
    for i in 0..vc {
        for j in 0..vc {
            if i != j {
                push_candidate(
                    &mut out,
                    Candidate::new(Endpoint::Var(i), Endpoint::Var(j), false),
                );
            }
        }
    }
    for j in 0..ac {
        for i in 0..vc {
            push_candidate(
                &mut out,
                Candidate::new(Endpoint::Var(i), Endpoint::Anchor(j), false),
            );
            push_candidate(
                &mut out,
                Candidate::new(Endpoint::Var(i), Endpoint::Anchor(j), true),
            );
            push_candidate(
                &mut out,
                Candidate::new(Endpoint::Anchor(j), Endpoint::Var(i), false),
            );
        }
    }
    for (i, val) in entry_vals.iter().enumerate() {
        if let Value::Lit(Literal::Number(bits)) = val
            && let Some(k) = exact_i32_from_bits(*bits)
        {
            let vi = Endpoint::Var(i as u8);
            if k != 0 {
                push_candidate(&mut out, Candidate::new(Endpoint::Const(k), vi, false));
            }
            push_candidate(&mut out, Candidate::new(vi, Endpoint::Const(k), false));
        }
    }
    for i in 0..vc {
        for j in 0..vc {
            if i != j {
                push_candidate(
                    &mut out,
                    Candidate::new(Endpoint::Var(i), Endpoint::Var(j), true),
                );
            }
        }
    }
    out
}

/// Collects collection length values referenced by a read's proof obligations.
pub(super) fn read_length_values(
    length: Option<Lang>,
    counted: &Value,
    collection: &Value,
) -> Vec<Value> {
    let Some(length) = length else {
        return Vec::new();
    };
    let mut out = vec![Value::Length(length, Rc::new(counted.clone()))];
    if collection != counted {
        out.push(Value::Length(length, Rc::new(collection.clone())));
    }
    out
}
