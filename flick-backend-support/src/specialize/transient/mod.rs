//! Post-specialization dead-version transient collection session
//! materialization over [`super::SpecializedProgram`] (`#2563`).

mod chains;
mod emit;
mod escape;
mod ops;
mod safety;
mod walk;

use std::collections::BTreeMap;

use flick_ir::{LangItem, Lit, Span, Stage, TypeRef};

use crate::Known;
use crate::opt::transient::{
    CollectionKind, DeclineReason, SessionMarker, TRANSIENT_MODULE, TransientCaps, TransientStats,
};

use super::{
    SpecExpr, SpecExprKind, SpecPat, SpecStmt, SpecializedDef, SpecializedProgram, SymbolId,
    ValueRep,
};

/// Materializes approved transient collection sessions in place across
/// `program`, returning deterministic acceptance and decline statistics.
pub fn materialize_specialized_transients(
    program: &mut SpecializedProgram,
    lang_items: &[LangItem],
    caps: TransientCaps,
) -> TransientStats {
    if caps.is_empty() {
        return TransientStats::default();
    }
    let lang = Known::of(lang_items);
    let defs_snapshot = program.definitions.clone();
    let mut stats = TransientStats::default();
    let mut fresh = 0usize;

    for def in program.definitions.values_mut() {
        if matches!(
            def.source.0.as_str(),
            "HashMap" | "HashSet" | "Trie" | "HashRing" | "List" | "List.Core"
        ) {
            continue;
        }
        let mut rw = SpecRewriter {
            module_name: &def.source.0,
            defs: &defs_snapshot,
            lang: &lang,
            caps,
            stats: &mut stats,
            fresh: &mut fresh,
        };
        def.body = rw.rewrite_expr(&def.body);
    }
    stats
}

pub(super) struct ActiveSpecMut {
    pub(super) sess_name: String,
    pub(super) collection: CollectionKind,
    pub(super) var_rep: ValueRep,
    pub(super) var_ty: Option<TypeRef>,
    pub(super) end_stmt_idx: Option<usize>,
}

pub(super) struct SpecRewriter<'a> {
    pub(super) module_name: &'a str,
    pub(super) defs: &'a BTreeMap<SymbolId, SpecializedDef>,
    pub(super) lang: &'a Known<'a>,
    pub(super) caps: TransientCaps,
    pub(super) stats: &'a mut TransientStats,
    pub(super) fresh: &'a mut usize,
}

impl SpecRewriter<'_> {
    pub(super) fn next_name(&mut self, prefix: &str) -> String {
        let id = *self.fresh;
        *self.fresh += 1;
        format!("$sts_{prefix}_{id}")
    }

    pub(super) fn record_decline(&mut self, reason: DeclineReason) {
        let slot = match reason {
            DeclineReason::DisabledByTarget => &mut self.stats.declined_disabled,
            DeclineReason::MultiUse => &mut self.stats.declined_multi_use,
            DeclineReason::CapturedByClosure => &mut self.stats.declined_captured,
            DeclineReason::StoredInData => &mut self.stats.declined_stored,
            DeclineReason::CrossesFiber => &mut self.stats.declined_fiber,
            DeclineReason::UnknownCall => &mut self.stats.declined_unknown_call,
            DeclineReason::EscapesHandle => &mut self.stats.declined_handle,
            DeclineReason::TooShort => &mut self.stats.declined_too_short,
            DeclineReason::MixedCollection => &mut self.stats.declined_mixed,
        };
        *slot = slot.saturating_add(1);
    }

    pub(super) fn rewrite_expr(&mut self, e: &SpecExpr) -> SpecExpr {
        if let Some(rewritten) = self.try_rewrite_fold(e) {
            return rewritten;
        }
        if let SpecExprKind::Block(stmts, res) = &e.kind {
            return self.rewrite_block(e, stmts, res);
        }
        if let Some(rewritten) = self.try_rewrite_nested_pipeline(e) {
            return rewritten;
        }
        self.rewrite_children(e)
    }

    pub(super) fn rewrite_stmt(&mut self, stmt: &SpecStmt) -> SpecStmt {
        match stmt {
            SpecStmt::Let {
                pat,
                binder_reps,
                value,
            } => SpecStmt::Let {
                pat: pat.clone(),
                binder_reps: binder_reps.clone(),
                value: self.rewrite_expr(value),
            },
            SpecStmt::Var { name, rep, value } => SpecStmt::Var {
                name: name.clone(),
                rep: rep.clone(),
                value: self.rewrite_expr(value),
            },
            SpecStmt::Assign(lhs, rhs) => SpecStmt::Assign(lhs.clone(), self.rewrite_expr(rhs)),
            SpecStmt::Expr(e) => SpecStmt::Expr(self.rewrite_expr(e)),
            SpecStmt::Fun {
                name,
                rec,
                dicts,
                rep,
                boxed_fallback,
                value,
            } => SpecStmt::Fun {
                name: name.clone(),
                rec: *rec,
                dicts: dicts.clone(),
                rep: rep.clone(),
                boxed_fallback: *boxed_fallback,
                value: self.rewrite_expr(value),
            },
        }
    }
}

pub(super) fn freeze_spec_var(name: &str, active: &ActiveSpecMut, span: Span) -> SpecStmt {
    SpecStmt::Var {
        name: name.to_owned(),
        rep: active.var_rep.clone(),
        value: spec_marker_call(
            SessionMarker::freeze(active.collection),
            vec![spec_local(&active.sess_name, span, None, ValueRep::Boxed)],
            span,
            active.var_ty.as_ref(),
            &active.var_rep,
        ),
    }
}

pub(super) fn spec_marker_call(
    marker: SessionMarker,
    args: Vec<SpecExpr>,
    span: Span,
    ty: Option<&TypeRef>,
    rep: &ValueRep,
) -> SpecExpr {
    let sym = marker.symbol();
    let mut cur = SpecExpr::boxed(
        SpecExprKind::CallForeign {
            target: SymbolId(format!("{TRANSIENT_MODULE}.{sym}")),
            module: TRANSIENT_MODULE.to_owned(),
            name: sym.to_owned(),
            polymorphic: false,
            dicts: Vec::new(),
        },
        span,
        None,
    );
    let last = args.len().saturating_sub(1);
    for (idx, arg) in args.into_iter().enumerate() {
        let is_last = idx == last;
        cur = SpecExpr {
            kind: SpecExprKind::App {
                func: Box::new(cur),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
            ty: if is_last { ty.cloned() } else { None },
            rep: if is_last {
                rep.clone()
            } else {
                ValueRep::Boxed
            },
        };
    }
    cur
}

pub(super) fn spec_local(name: &str, span: Span, ty: Option<TypeRef>, rep: ValueRep) -> SpecExpr {
    SpecExpr {
        kind: SpecExprKind::Local(name.to_owned()),
        span,
        ty,
        rep,
    }
}

pub(super) fn spec_unit(span: Span) -> SpecExpr {
    SpecExpr::boxed(SpecExprKind::Lit(Lit::Unit), span, None)
}

pub(super) fn spec_let(name: &str, value: SpecExpr, rep: ValueRep) -> SpecStmt {
    SpecStmt::Let {
        pat: SpecPat::Bind(name.to_owned()),
        binder_reps: vec![(name.to_owned(), rep)],
        value,
    }
}
