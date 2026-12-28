//! Unboxed `(tag, live_captures...)` packing and compact tag-switch emission for [`super`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{BinOp, IrType, Lit, Span, TypeRef};

use super::analyze::{AnalyzedFamily, CaptureVar, FamilyMember, FamilyTree};
use super::emit_hoist::build_direct_call_expr;
use super::lift::LiftedMember;
use super::walk::{collect_pat_binders, unwrap_app, visit_children_mut_unshadowed};
use super::{LangTypes, strip_lift};
use crate::specialize::{SpecArm, SpecExpr, SpecExprKind, SpecPat, SpecStmt, ValueRep};

#[derive(Debug, Clone)]
pub(super) struct PackedSlot {
    pub(super) ty: TypeRef,
    pub(super) rep: ValueRep,
    pub(super) default_lit: Lit,
}

pub(super) fn collect_branch_local_slots(
    members: &[FamilyMember],
    lang: &LangTypes,
) -> Option<Vec<PackedSlot>> {
    let mut slots: Vec<PackedSlot> = Vec::new();
    for member in members {
        let mut used = vec![false; slots.len()];
        for cap in &member.captures {
            if !cap.branch_local {
                continue;
            }
            let default_lit = neutral_lit_for_type(&cap.ty, lang)?;
            if let Some(pos) = slots
                .iter()
                .enumerate()
                .position(|(i, s)| !used[i] && s.ty == cap.ty)
            {
                used[pos] = true;
            } else {
                slots.push(PackedSlot {
                    ty: cap.ty.clone(),
                    rep: cap.rep.clone(),
                    default_lit,
                });
                used.push(true);
            }
        }
    }
    Some(slots)
}

fn neutral_lit_for_type(ty: &TypeRef, lang: &LangTypes) -> Option<Lit> {
    if *ty == lang.int_ty {
        return Some(Lit::Int(0));
    }
    if *ty == lang.bool_ty {
        return Some(Lit::Bool(false));
    }
    if *ty == lang.string_ty {
        return Some(Lit::String(String::new()));
    }
    if *ty == lang.unit_ty {
        return Some(Lit::Unit);
    }
    if lang.int8_ty.as_ref() == Some(ty) {
        return Some(Lit::Int8(0));
    }
    if lang.int16_ty.as_ref() == Some(ty) {
        return Some(Lit::Int16(0));
    }
    if lang.int64_ty.as_ref() == Some(ty) {
        return Some(Lit::Int64(0));
    }
    if lang.uint8_ty.as_ref() == Some(ty) {
        return Some(Lit::UInt8(0));
    }
    if lang.uint16_ty.as_ref() == Some(ty) {
        return Some(Lit::UInt16(0));
    }
    if lang.uint32_ty.as_ref() == Some(ty) {
        return Some(Lit::UInt32(0));
    }
    if lang.uint64_ty.as_ref() == Some(ty) {
        return Some(Lit::UInt64(0));
    }
    if lang.float_ty.as_ref() == Some(ty) {
        return Some(Lit::Float(0.0));
    }
    if lang.float32_ty.as_ref() == Some(ty) {
        return Some(Lit::Float32(0.0));
    }
    None
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits unboxed (tag, caps...) packing and compact tag-switch call sites"
)]
pub(super) fn emit_tag_switch_block(
    name: &str,
    family: &AnalyzedFamily,
    site_id: usize,
    lifted: &[LiftedMember],
    outer_map: &BTreeMap<String, String>,
    slots: &[PackedSlot],
    rest_stmts: &[SpecStmt],
    tail: &SpecExpr,
    block_span: Span,
    block_ty: Option<TypeRef>,
    block_rep: ValueRep,
    lang: &LangTypes,
) -> SpecExpr {
    let tag_name = format!("__df_tag_{site_id}");
    let slot_names: Vec<String> = (0..slots.len())
        .map(|i| format!("__df_slot_{site_id}_{i}"))
        .collect();

    let mut member_slot_assigns: Vec<Vec<(usize, &CaptureVar)>> =
        Vec::with_capacity(family.members.len());
    for mem in &family.members {
        let mut used = vec![false; slots.len()];
        let mut assigns = Vec::new();
        for cap in &mem.captures {
            if !cap.branch_local {
                continue;
            }
            let pos = slots
                .iter()
                .enumerate()
                .position(|(i, s)| !used[i] && s.ty == cap.ty)
                .expect("slot validated by collect_branch_local_slots");
            used[pos] = true;
            assigns.push((pos, cap));
        }
        member_slot_assigns.push(assigns);
    }

    let pack_ty = if slots.is_empty() {
        lang.int_ty.clone()
    } else {
        let mut elems = Vec::with_capacity(1 + slots.len());
        elems.push(lang.int_ty.clone());
        elems.extend(slots.iter().map(|s| s.ty.clone()));
        TypeRef::new(IrType::Tuple(elems))
    };
    let pack_rep = ValueRep::Unboxed(pack_ty.clone());

    let packed_rhs = emit_pack_tree(
        &family.tree,
        lifted,
        slots,
        &member_slot_assigns,
        &pack_ty,
        &pack_rep,
        block_span,
        lang,
    );

    let (bind_pat, binder_reps) = if slots.is_empty() {
        (
            SpecPat::Bind(tag_name.clone()),
            vec![(tag_name.clone(), ValueRep::Unboxed(lang.int_ty.clone()))],
        )
    } else {
        let mut pats = Vec::with_capacity(1 + slots.len());
        let mut reps = Vec::with_capacity(1 + slots.len());
        pats.push(SpecPat::Bind(tag_name.clone()));
        reps.push((tag_name.clone(), ValueRep::Unboxed(lang.int_ty.clone())));
        for (sname, slot) in slot_names.iter().zip(slots) {
            pats.push(SpecPat::Bind(sname.clone()));
            reps.push((sname.clone(), slot.rep.clone()));
        }
        (SpecPat::Tuple(pats), reps)
    };

    let member_dispatch_caps: Vec<Vec<(String, TypeRef, ValueRep)>> = lifted
        .iter()
        .enumerate()
        .map(|(m_idx, mem)| {
            let assigns = &member_slot_assigns[m_idx];
            mem.captures
                .iter()
                .map(|cap| {
                    if cap.branch_local {
                        let slot_idx = assigns
                            .iter()
                            .find(|(_, c)| c.name == cap.name)
                            .expect("assigned slot")
                            .0;
                        (
                            slot_names[slot_idx].clone(),
                            cap.ty.clone(),
                            cap.rep.clone(),
                        )
                    } else {
                        let snap = outer_map
                            .get(&cap.name)
                            .cloned()
                            .unwrap_or_else(|| cap.name.clone());
                        (snap, cap.ty.clone(), cap.rep.clone())
                    }
                })
                .collect()
        })
        .collect();

    let mut out_stmts = vec![SpecStmt::Let {
        pat: bind_pat,
        binder_reps,
        value: packed_rhs,
    }];
    let mut cloned_rest: Vec<SpecStmt> = rest_stmts.to_vec();
    let mut cloned_tail = tail.clone();
    let mut arg_counter = 0usize;
    rewrite_tag_switch_in_block(
        &mut cloned_rest,
        &mut cloned_tail,
        name,
        family.arity,
        &tag_name,
        lifted,
        &member_dispatch_caps,
        lang,
        &mut arg_counter,
    );
    out_stmts.extend(cloned_rest);
    SpecExpr {
        kind: SpecExprKind::Block(out_stmts, Box::new(cloned_tail)),
        span: block_span,
        ty: block_ty,
        rep: block_rep,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits packed (tag, slot...) expression at every decision-tree leaf"
)]
fn emit_pack_tree(
    tree: &FamilyTree,
    lifted: &[LiftedMember],
    slots: &[PackedSlot],
    assigns: &[Vec<(usize, &CaptureVar)>],
    pack_ty: &TypeRef,
    pack_rep: &ValueRep,
    fallback_span: Span,
    lang: &LangTypes,
) -> SpecExpr {
    match tree {
        FamilyTree::BranchIf {
            cond,
            then_br,
            else_br,
            span,
        } => SpecExpr {
            kind: SpecExprKind::If(
                Box::new(cond.clone()),
                Box::new(emit_pack_tree(
                    then_br, lifted, slots, assigns, pack_ty, pack_rep, *span, lang,
                )),
                Box::new(emit_pack_tree(
                    else_br, lifted, slots, assigns, pack_ty, pack_rep, *span, lang,
                )),
            ),
            span: *span,
            ty: Some(pack_ty.clone()),
            rep: pack_rep.clone(),
        },
        FamilyTree::BranchMatch { scrut, arms, span } => {
            let out_arms = arms
                .iter()
                .map(|arm| SpecArm {
                    pat: arm.pat.clone(),
                    binder_reps: arm.binder_reps.clone(),
                    guard: arm.guard.clone(),
                    body: emit_pack_tree(
                        &arm.body, lifted, slots, assigns, pack_ty, pack_rep, *span, lang,
                    ),
                })
                .collect();
            SpecExpr {
                kind: SpecExprKind::Match(Box::new(scrut.clone()), out_arms),
                span: *span,
                ty: Some(pack_ty.clone()),
                rep: pack_rep.clone(),
            }
        }
        FamilyTree::SetupBlock { stmts, inner, span } => SpecExpr {
            kind: SpecExprKind::Block(
                stmts.clone(),
                Box::new(emit_pack_tree(
                    inner, lifted, slots, assigns, pack_ty, pack_rep, *span, lang,
                )),
            ),
            span: *span,
            ty: Some(pack_ty.clone()),
            rep: pack_rep.clone(),
        },
        FamilyTree::Leaf(m_idx) => {
            let tag_i32 = i32::try_from(*m_idx).unwrap_or(0);
            let span = fallback_span;
            let tag_expr = SpecExpr {
                kind: SpecExprKind::Lit(Lit::Int(tag_i32)),
                span,
                ty: Some(lang.int_ty.clone()),
                rep: ValueRep::Unboxed(lang.int_ty.clone()),
            };
            if slots.is_empty() {
                return tag_expr;
            }
            let mem = &lifted[*m_idx];
            let mut elems = Vec::with_capacity(1 + slots.len());
            elems.push(tag_expr);
            for (s_idx, slot) in slots.iter().enumerate() {
                if let Some((_, cap)) = assigns[*m_idx].iter().find(|(i, _)| *i == s_idx) {
                    if let Some((_, arg_expr, _, _)) =
                        mem.partial_binds.iter().find(|(n, _, _, _)| n == &cap.name)
                    {
                        elems.push(arg_expr.clone());
                    } else {
                        elems.push(SpecExpr {
                            kind: SpecExprKind::Local(cap.name.clone()),
                            span,
                            ty: Some(cap.ty.clone()),
                            rep: cap.rep.clone(),
                        });
                    }
                } else {
                    elems.push(SpecExpr {
                        kind: SpecExprKind::Lit(slot.default_lit.clone()),
                        span,
                        ty: Some(slot.ty.clone()),
                        rep: slot.rep.clone(),
                    });
                }
            }
            SpecExpr {
                kind: SpecExprKind::Tuple(elems),
                span,
                ty: Some(pack_ty.clone()),
                rep: pack_rep.clone(),
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "rewrites calls to `name` in block into compact tag-switch direct calls"
)]
fn rewrite_tag_switch_in_block(
    stmts: &mut [SpecStmt],
    tail: &mut SpecExpr,
    name: &str,
    arity: usize,
    tag_name: &str,
    lifted: &[LiftedMember],
    member_caps: &[Vec<(String, TypeRef, ValueRep)>],
    lang: &LangTypes,
    arg_counter: &mut usize,
) {
    for stmt in stmts.iter_mut() {
        match stmt {
            SpecStmt::Let { pat, value, .. } => {
                rewrite_tag_switch_in_expr(
                    value,
                    name,
                    arity,
                    tag_name,
                    lifted,
                    member_caps,
                    lang,
                    arg_counter,
                );
                let mut b = BTreeSet::new();
                collect_pat_binders(pat, &mut b);
                if b.contains(name) {
                    return;
                }
            }
            SpecStmt::Var {
                name: vn, value, ..
            } => {
                rewrite_tag_switch_in_expr(
                    value,
                    name,
                    arity,
                    tag_name,
                    lifted,
                    member_caps,
                    lang,
                    arg_counter,
                );
                if vn == name {
                    return;
                }
            }
            SpecStmt::Assign(_, v) | SpecStmt::Expr(v) => rewrite_tag_switch_in_expr(
                v,
                name,
                arity,
                tag_name,
                lifted,
                member_caps,
                lang,
                arg_counter,
            ),
            SpecStmt::Fun {
                name: fn_n,
                rec,
                value,
                ..
            } => {
                if *rec && fn_n == name {
                    return;
                }
                rewrite_tag_switch_in_expr(
                    value,
                    name,
                    arity,
                    tag_name,
                    lifted,
                    member_caps,
                    lang,
                    arg_counter,
                );
                if fn_n == name {
                    return;
                }
            }
        }
    }
    rewrite_tag_switch_in_expr(
        tail,
        name,
        arity,
        tag_name,
        lifted,
        member_caps,
        lang,
        arg_counter,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive call-site rewriter emitting compact if-tag dispatch chains"
)]
fn rewrite_tag_switch_in_expr(
    expr: &mut SpecExpr,
    name: &str,
    arity: usize,
    tag_name: &str,
    lifted: &[LiftedMember],
    member_caps: &[Vec<(String, TypeRef, ValueRep)>],
    lang: &LangTypes,
    arg_counter: &mut usize,
) {
    if let SpecExprKind::App { .. } = &expr.kind {
        let (head, args_ref) = unwrap_app(expr);
        if matches!(&strip_lift(head).kind, SpecExprKind::Local(n) if n == name)
            && args_ref.len() == arity
        {
            let mut eval_stmts = Vec::new();
            let mut simple_args = Vec::with_capacity(arity);
            for arg in args_ref {
                let mut cloned = arg.clone();
                rewrite_tag_switch_in_expr(
                    &mut cloned,
                    name,
                    arity,
                    tag_name,
                    lifted,
                    member_caps,
                    lang,
                    arg_counter,
                );
                if matches!(cloned.kind, SpecExprKind::Lit(_) | SpecExprKind::Local(_)) {
                    simple_args.push(cloned);
                } else {
                    let tmp = format!("__df_arg_{}", *arg_counter);
                    *arg_counter += 1;
                    let ty = cloned.ty.clone();
                    let rep = cloned.rep.clone();
                    eval_stmts.push(SpecStmt::Let {
                        pat: SpecPat::Bind(tmp.clone()),
                        binder_reps: vec![(tmp.clone(), rep.clone())],
                        value: cloned,
                    });
                    simple_args.push(SpecExpr {
                        kind: SpecExprKind::Local(tmp),
                        span: expr.span,
                        ty,
                        rep,
                    });
                }
            }
            let dispatch = build_tag_dispatch(
                tag_name,
                lifted,
                member_caps,
                &simple_args,
                expr.span,
                expr.ty.as_ref(),
                &expr.rep,
                lang,
            );
            *expr = if eval_stmts.is_empty() {
                dispatch
            } else {
                SpecExpr {
                    kind: SpecExprKind::Block(eval_stmts, Box::new(dispatch)),
                    span: expr.span,
                    ty: expr.ty.clone(),
                    rep: expr.rep.clone(),
                }
            };
            return;
        }
    }
    visit_children_mut_unshadowed(expr, Some(name), &mut |child| {
        rewrite_tag_switch_in_expr(
            child,
            name,
            arity,
            tag_name,
            lifted,
            member_caps,
            lang,
            arg_counter,
        );
    });
}

#[expect(
    clippy::too_many_arguments,
    reason = "constructs nested if-tag == i dispatch chain ending in last family member"
)]
fn build_tag_dispatch(
    tag_name: &str,
    lifted: &[LiftedMember],
    member_caps: &[Vec<(String, TypeRef, ValueRep)>],
    args: &[SpecExpr],
    span: Span,
    res_ty: Option<&TypeRef>,
    res_rep: &ValueRep,
    lang: &LangTypes,
) -> SpecExpr {
    let last = lifted.len() - 1;
    let mut acc = build_direct_call_expr(
        &lifted[last].target,
        &member_caps[last],
        args.to_vec(),
        span,
        res_ty.or(lifted[last].ret_ty.as_ref()),
        res_rep,
    );
    for idx in (0..last).rev() {
        let call_i = build_direct_call_expr(
            &lifted[idx].target,
            &member_caps[idx],
            args.to_vec(),
            span,
            res_ty.or(lifted[idx].ret_ty.as_ref()),
            res_rep,
        );
        let cond = SpecExpr {
            kind: SpecExprKind::Binary(
                BinOp::Eq,
                Box::new(SpecExpr {
                    kind: SpecExprKind::Local(tag_name.to_owned()),
                    span,
                    ty: Some(lang.int_ty.clone()),
                    rep: ValueRep::Unboxed(lang.int_ty.clone()),
                }),
                Box::new(SpecExpr {
                    kind: SpecExprKind::Lit(Lit::Int(i32::try_from(idx).unwrap_or(0))),
                    span,
                    ty: Some(lang.int_ty.clone()),
                    rep: ValueRep::Unboxed(lang.int_ty.clone()),
                }),
            ),
            span,
            ty: Some(lang.bool_ty.clone()),
            rep: ValueRep::Unboxed(lang.bool_ty.clone()),
        };
        acc = SpecExpr {
            kind: SpecExprKind::If(Box::new(cond), Box::new(call_i), Box::new(acc)),
            span,
            ty: res_ty.cloned(),
            rep: res_rep.clone(),
        };
    }
    acc
}
