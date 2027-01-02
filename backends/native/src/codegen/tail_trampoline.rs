//! Direct and mutual tail-call SCC analysis for constant-stack lowering.
//!
//! - On `TailStrategy::MustTail` (`x86_64-unknown-linux-gnu`), direct and mutually
//!   recursive SCCs with congruent signatures emit `tailcc` + `musttail call tailcc`.
//! - On `TailStrategy::LoopTrampoline` (freestanding `wasm32`), direct tail recursion
//!   lowers to a local `br` loop and mutual tail-recursive SCCs lower to a single
//!   switch-based trampoline loop — running 1,000,000+ steps in constant stack.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SymbolId};
use flick_ir::StorageOp;

use super::target::TailStrategy;
use super::types::LlvmType;

/// Signature metadata for one lowered top-level function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnSig {
    pub llvm_name: String,
    pub dict_count: usize,
    pub params: Vec<(String, LlvmType)>,
    pub ret: LlvmType,
}

/// How one function participates in tail-call elimination.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TailMode {
    /// Ordinary `ccc` function with no recursive tail-call cycle.
    Normal,
    /// Uses `tailcc` internal body + `musttail call tailcc` (`x86_64`).
    MustTail { scc_id: usize },
    /// Self-recursive loop via `alloca` param slots (`wasm32`).
    LoopSelf,
    /// Member of a mutually recursive SCC trampoline (`wasm32`).
    TrampolineScc { scc_id: usize, tag: u32 },
}

/// One mutually recursive SCC sharing a common trampoline dispatcher (`wasm32`)
/// or congruent `tailcc` signature (`x86_64`).
#[derive(Debug, Clone)]
pub struct TailScc {
    pub id: usize,
    pub members: Vec<SymbolId>,
    pub member_params: Vec<Vec<LlvmType>>,
    pub ret: LlvmType,
}

/// Whole-module tail-call elimination plan.
#[derive(Debug, Default)]
pub struct TailPlan {
    pub modes: BTreeMap<SymbolId, TailMode>,
    pub sccs: Vec<TailScc>,
}

impl TailPlan {
    /// Computes tail-call modes for all top-level functions in `sigs`.
    #[must_use]
    pub fn build(
        sigs: &BTreeMap<SymbolId, FnSig>,
        bodies: &BTreeMap<SymbolId, &SpecExpr>,
        strategy: TailStrategy,
    ) -> Self {
        let mut graph: BTreeMap<SymbolId, BTreeSet<SymbolId>> = BTreeMap::new();
        for (sym, body) in bodies {
            let mut edges = BTreeSet::new();
            collect_tail_callees(body, sigs, &mut edges);
            graph.insert(sym.clone(), edges);
        }

        let raw_sccs = tarjan_sccs(&graph);
        let mut plan = Self::default();
        for sym in sigs.keys() {
            plan.modes.insert(sym.clone(), TailMode::Normal);
        }

        for mut comp in raw_sccs {
            comp.sort();
            let is_self_loop =
                comp.len() == 1 && graph.get(&comp[0]).is_some_and(|e| e.contains(&comp[0]));
            if comp.len() == 1 && !is_self_loop {
                continue;
            }
            let first_sig = &sigs[&comp[0]];
            let same_ret = comp.iter().all(|s| sigs[s].ret == first_sig.ret);
            if !same_ret {
                continue;
            }
            let same_sig = comp.iter().all(|s| {
                let sig = &sigs[s];
                sig.params.len() == first_sig.params.len()
                    && sig
                        .params
                        .iter()
                        .zip(&first_sig.params)
                        .all(|(a, b)| a.1 == b.1)
            });

            let scc_id = plan.sccs.len();
            let member_params: Vec<Vec<LlvmType>> = comp
                .iter()
                .map(|s| sigs[s].params.iter().map(|(_, t)| *t).collect())
                .collect();
            let ret = first_sig.ret;
            let has_agg = matches!(ret, LlvmType::Agg(_))
                || member_params
                    .iter()
                    .flatten()
                    .any(|t| matches!(t, LlvmType::Agg(_)));
            match strategy {
                TailStrategy::MustTail if same_sig && !has_agg => {
                    for sym in &comp {
                        plan.modes
                            .insert(sym.clone(), TailMode::MustTail { scc_id });
                    }
                    plan.sccs.push(TailScc {
                        id: scc_id,
                        members: comp,
                        member_params,
                        ret,
                    });
                }
                TailStrategy::MustTail | TailStrategy::LoopTrampoline => {
                    if comp.len() == 1 {
                        plan.modes.insert(comp[0].clone(), TailMode::LoopSelf);
                    } else {
                        for (idx, sym) in comp.iter().enumerate() {
                            let tag = u32::try_from(idx).unwrap_or(0);
                            plan.modes
                                .insert(sym.clone(), TailMode::TrampolineScc { scc_id, tag });
                        }
                        plan.sccs.push(TailScc {
                            id: scc_id,
                            members: comp,
                            member_params,
                            ret,
                        });
                    }
                }
            }
        }
        plan
    }

    #[must_use]
    pub fn mode(&self, sym: &SymbolId) -> TailMode {
        self.modes.get(sym).cloned().unwrap_or(TailMode::Normal)
    }

    #[must_use]
    pub fn scc_tag(&self, scc_id: usize, sym: &SymbolId) -> Option<u32> {
        self.sccs.get(scc_id).and_then(|scc| {
            scc.members
                .iter()
                .position(|m| m == sym)
                .and_then(|i| u32::try_from(i).ok())
        })
    }
}

/// Unwraps curried `App(App(...(CallDirect { target }, a0), ...), an)` into `(target, args)`
/// when the call is saturated for `sigs[target]`.
#[must_use]
pub fn extract_direct_call<'a>(
    expr: &'a SpecExpr,
    sigs: &BTreeMap<SymbolId, FnSig>,
) -> Option<(&'a SymbolId, Vec<&'a SpecExpr>)> {
    let mut args = Vec::new();
    let mut cur = expr;
    while let SpecExprKind::App { func, arg, .. } = &cur.kind {
        args.push(arg.as_ref());
        cur = func.as_ref();
    }
    let (SpecExprKind::CallDirect { target, dicts } | SpecExprKind::CallFallback { target, dicts }) =
        &cur.kind
    else {
        return None;
    };
    if !dicts.is_empty() {
        return None;
    }
    args.reverse();
    let sig = sigs.get(target)?;
    if args.len() == sig.params.len() {
        Some((target, args))
    } else {
        None
    }
}

fn collect_tail_callees(
    expr: &SpecExpr,
    sigs: &BTreeMap<SymbolId, FnSig>,
    out: &mut BTreeSet<SymbolId>,
) {
    match &expr.kind {
        SpecExprKind::If(_, then_br, else_br) => {
            collect_tail_callees(then_br, sigs, out);
            collect_tail_callees(else_br, sigs, out);
        }
        SpecExprKind::Block(_, tail) => collect_tail_callees(tail, sigs, out),
        SpecExprKind::Binary(flick_ir::BinOp::And | flick_ir::BinOp::Or, _, rhs) => {
            collect_tail_callees(rhs, sigs, out);
        }
        SpecExprKind::Lift(inner, _) => collect_tail_callees(inner, sigs, out),
        SpecExprKind::Storage(StorageOp::AtOnce | StorageOp::RegionParam { .. }, args, _) => {
            for body in args {
                collect_tail_callees(body, sigs, out);
            }
        }
        SpecExprKind::Match(_, arms) => {
            for arm in arms {
                collect_tail_callees(&arm.body, sigs, out);
            }
        }
        SpecExprKind::App { .. } => {
            if let Some((target, _)) = extract_direct_call(expr, sigs) {
                out.insert(target.clone());
            }
        }
        _ => {}
    }
}

struct Tarjan<'a> {
    graph: &'a BTreeMap<SymbolId, BTreeSet<SymbolId>>,
    index: u32,
    indices: BTreeMap<SymbolId, u32>,
    lowlinks: BTreeMap<SymbolId, u32>,
    stack: Vec<SymbolId>,
    on_stack: BTreeSet<SymbolId>,
    sccs: Vec<Vec<SymbolId>>,
}

fn tarjan_sccs(graph: &BTreeMap<SymbolId, BTreeSet<SymbolId>>) -> Vec<Vec<SymbolId>> {
    let mut state = Tarjan {
        graph,
        index: 0,
        indices: BTreeMap::new(),
        lowlinks: BTreeMap::new(),
        stack: Vec::new(),
        on_stack: BTreeSet::new(),
        sccs: Vec::new(),
    };
    for node in graph.keys() {
        if !state.indices.contains_key(node) {
            state.strong_connect(node);
        }
    }
    state.sccs
}

impl Tarjan<'_> {
    fn strong_connect(&mut self, v: &SymbolId) {
        let idx = self.index;
        self.index += 1;
        self.indices.insert(v.clone(), idx);
        self.lowlinks.insert(v.clone(), idx);
        self.stack.push(v.clone());
        self.on_stack.insert(v.clone());

        if let Some(neighbors) = self.graph.get(v) {
            for w in neighbors {
                if !self.graph.contains_key(w) {
                    continue;
                }
                if !self.indices.contains_key(w) {
                    self.strong_connect(w);
                    let lw = self.lowlinks[w];
                    let lv = self.lowlinks[v];
                    self.lowlinks.insert(v.clone(), lv.min(lw));
                } else if self.on_stack.contains(w) {
                    let iw = self.indices[w];
                    let lv = self.lowlinks[v];
                    self.lowlinks.insert(v.clone(), lv.min(iw));
                }
            }
        }

        if self.lowlinks[v] == self.indices[v] {
            let mut comp = Vec::new();
            while let Some(w) = self.stack.pop() {
                self.on_stack.remove(&w);
                let done = &w == v;
                comp.push(w);
                if done {
                    break;
                }
            }
            self.sccs.push(comp);
        }
    }
}
