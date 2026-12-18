//! Runtime ownership of generated Wasm locals. Expression results carry one
//! owning reference. Calls between Flick functions transfer their operands.
use std::collections::BTreeMap;

use flick_backend_support::layout::{Primitive, TypeLayout, TypeRepr};
use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind as E, SpecParam, SpecPat, ValueRep,
};
use flick_ir::{BinOp, Num, OwnershipSummary, TypeRef};
use wasm_encoder::{Instruction as I, ValType};

use super::body::Body;
use super::intrinsic::Intrinsic;
use super::module::Generator;
use super::ownership_plan::OwnershipPlan;
use super::{CodegenError, Result, aggregate};

/// Fails closed on malformed ownership claims or summaries before lowering (`#1678`).
pub(super) fn validate_program_ownership(program: &flick_ir::Program) -> Result<()> {
    for module in &program.modules {
        for claim in &module.exports.ownership_evidence {
            claim.validate_shape().map_err(|why| {
                CodegenError::program(format!("invalid ownership evidence: {why}"))
            })?;
        }
        for exported in &module.exports.values {
            if let Some(summary) = &exported.ownership {
                summary.validate_shape().map_err(|why| {
                    CodegenError::program(format!("invalid ownership summary: {why}"))
                })?;
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Kind {
    #[default]
    Immediate,
    Pointer,
    Closure,
}

impl Kind {
    pub fn of(layout: &TypeLayout) -> Self {
        match layout.repr {
            TypeRepr::Primitive(Primitive::Closure) => Self::Closure,
            TypeRepr::Primitive(
                Primitive::String | Primitive::Bytes | Primitive::Pointer | Primitive::BigInt,
            ) => Self::Pointer,
            TypeRepr::Primitive(_) => Self::Immediate,
            _ => Self::Pointer,
        }
    }

    pub fn address(self, body: &mut Body, value: u32) {
        body.op(I::LocalGet(value));
        if self == Self::Closure {
            body.ops([I::I64Const(32), I::I64ShrU]);
        }
        body.op(I::I32WrapI64);
    }
}

#[derive(Clone, Copy)]
enum Root {
    Allocation(u32),
    Region(u32),
    Value(u32, Kind),
}

impl Root {
    fn release(self, body: &mut Body, genr: &Generator<'_>) {
        match self {
            Self::Region(outermost) => {
                body.ops([
                    I::LocalGet(outermost),
                    I::If(wasm_encoder::BlockType::Empty),
                    I::Call(genr.close_region),
                    I::End,
                ]);
            }
            Self::Allocation(local) => {
                body.ops([
                    I::LocalGet(local),
                    I::Call(genr.release),
                    I::I32Const(0),
                    I::LocalSet(local),
                ]);
            }
            Self::Value(local, kind) => {
                kind.address(body, local);
                body.ops([I::Call(genr.release), I::I64Const(0), I::LocalSet(local)]);
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Ownership {
    roots: Vec<Root>,
    pub kinds: BTreeMap<u32, Kind>,
    pub plan: OwnershipPlan,
}

impl Generator<'_> {
    pub(super) fn layout_tag(&mut self, ty: &TypeRef) -> Result<i32> {
        let next = i32::try_from(self.layout_tags.len() + 1)
            .map_err(|_| super::CodegenError::program("too many Wasm object layouts"))?;
        Ok(*self.layout_tags.entry(ty.clone()).or_insert(next))
    }

    pub(super) fn kind(&mut self, ty: &TypeRef) -> Result<Kind> {
        self.layout(ty).map(|layout| Kind::of(&layout))
    }
}

impl Body {
    pub(super) fn value_kind(&self, genr: &mut Generator<'_>, expr: &SpecExpr) -> Result<Kind> {
        match &expr.kind {
            E::Lambda { .. } => Ok(Kind::Closure),
            E::Local(name) | E::Var(name)
                if self.names.contains_key(name)
                    && self.ownership.kinds.contains_key(&self.names[name]) =>
            {
                Ok(self.ownership.kinds[&self.names[name]])
            }
            E::Lit(flick_ir::Lit::String(_)) | E::List(_) | E::Record { .. } | E::Tuple(_) => {
                Ok(Kind::Pointer)
            }
            // The IR can omit the result type of a synthesized operator section.
            // These operators determine the result representation themselves.
            E::Binary(BinOp::Concat | BinOp::ListConcat | BinOp::Arith(_, Num::BigInt), ..)
            | E::Neg(Num::BigInt, _) => Ok(Kind::Pointer),
            E::Binary(..) | E::Neg(..) | E::Lit(_) | E::Ignore(_) | E::Loop { .. } | E::Not(_) => {
                Ok(Kind::Immediate)
            }
            _ => genr.kind(aggregate::typed(expr)?),
        }
    }

    pub(super) fn local_kind(&self, local: u32) -> Kind {
        self.ownership
            .kinds
            .get(&local)
            .copied()
            .unwrap_or_default()
    }

    pub(super) fn enter_region(&mut self) {
        use super::runtime::REGION;
        // A nested region may still write through a handle belonging to
        // its caller. Defer detachment until no local handles can be live.
        self.ops([I::GlobalGet(REGION), I::I32Eqz]);
        let outermost = self.save(ValType::I32);
        self.ops([
            I::LocalGet(outermost),
            I::If(wasm_encoder::BlockType::Empty),
            I::I32Const(1),
            I::GlobalSet(REGION),
            I::End,
        ]);
        self.ownership.roots.push(Root::Region(outermost));
    }

    pub(super) fn save_allocation(&mut self) -> u32 {
        let local = self.save(ValType::I32);
        self.ownership.roots.push(Root::Allocation(local));
        local
    }

    pub(super) fn own(&mut self, local: u32, kind: Kind) {
        self.ownership.kinds.insert(local, kind);
        if kind != Kind::Immediate {
            self.ownership.roots.push(Root::Value(local, kind));
        }
    }

    pub(super) fn owns(&self, local: u32) -> bool {
        self.ownership
            .roots
            .iter()
            .any(|root| matches!(root, Root::Value(slot, _) if *slot == local))
    }

    pub(super) fn drop_slot(&mut self, genr: &Generator<'_>, local: u32) {
        if self.owns(local) {
            Root::Value(local, self.local_kind(local)).release(self, genr);
        }
    }

    pub(super) fn enter_expression(&mut self, genr: &Generator<'_>, expr: &SpecExpr) {
        let locals: Vec<_> = self
            .ownership
            .plan
            .drops_on_entry(expr)
            .iter()
            .filter_map(|name| self.names.get(name).copied())
            .collect();
        for local in locals {
            self.drop_slot(genr, local);
        }
    }

    pub(super) fn checkpoint(&self) -> usize {
        self.ownership.roots.len()
    }

    pub(super) fn clean(&mut self, genr: &Generator<'_>, since: usize) {
        let roots = self.ownership.roots.split_off(since);
        for root in roots.into_iter().rev() {
            root.release(self, genr);
        }
    }

    pub(super) fn clean_tail(&mut self, genr: &Generator<'_>) {
        self.clean_branch(genr, 0);
    }

    // Keep roots in the compilation environment on the non-failing branch.
    pub(super) fn clean_branch(&mut self, genr: &Generator<'_>, since: usize) {
        for i in (since..self.checkpoint()).rev() {
            let root = self.ownership.roots[i];
            root.release(self, genr);
        }
    }

    // Argument evaluation succeeded. The call consumes all staged tokens.
    pub(super) fn transfer_since(&mut self, mark: usize) {
        self.ownership.roots.truncate(mark);
    }

    pub(super) fn retain_value(&mut self, genr: &Generator<'_>, local: u32, kind: Kind) {
        if kind != Kind::Immediate {
            kind.address(self, local);
            self.op(I::Call(genr.retain));
        }
    }

    pub(super) fn release_value(&mut self, genr: &Generator<'_>, local: u32, kind: Kind) {
        if kind != Kind::Immediate {
            kind.address(self, local);
            self.op(I::Call(genr.release));
        }
    }

    pub(super) fn own_kernel_result(
        &mut self,
        g: &mut Generator<'_>,
        intrinsic: Intrinsic,
        result: &TypeRef,
    ) -> Result<()> {
        // FromResult takes ownership inside the selected branch.
        if intrinsic != Intrinsic::FromResult {
            let kind = g.kind(result)?;
            self.retain_top(g, kind);
        }
        Ok(())
    }

    pub(super) fn retain_top(&mut self, genr: &Generator<'_>, kind: Kind) {
        if kind != Kind::Immediate {
            let value = self.save(ValType::I64);
            self.retain_value(genr, value, kind);
            self.op(I::LocalGet(value));
        }
    }

    pub(super) fn track_top(&mut self, kind: Kind) {
        if kind != Kind::Immediate {
            let value = self.save(ValType::I64);
            self.own(value, kind);
            self.op(I::LocalGet(value));
        }
    }

    pub(super) fn bind_lambda_params(
        &mut self,
        genr: &mut Generator<'_>,
        params: &[SpecParam],
        kinds: &[Kind],
        result: &SpecExpr,
        summary: Option<&OwnershipSummary>,
    ) -> Result<()> {
        for (i, p) in params.iter().enumerate() {
            let ty = match &p.rep {
                ValueRep::Unboxed(ty) => Some(ty),
                ValueRep::Boxed => None,
            };
            let local = u32::try_from(i).expect("wasm32 function arity");
            self.own(local, kinds[i]);
            self.bind(genr, &p.pat, local, ty, result.span)?;
        }
        self.prepare_plan_with_ownership(genr, result, params, summary)
    }

    pub(super) fn prepare_plan(&mut self, genr: &Generator<'_>, expr: &SpecExpr) -> Result<()> {
        self.prepare_plan_with_ownership(genr, expr, &[], None)
    }

    pub(super) fn prepare_plan_with_ownership(
        &mut self,
        genr: &Generator<'_>,
        expr: &SpecExpr,
        params: &[SpecParam],
        summary: Option<&OwnershipSummary>,
    ) -> Result<()> {
        let param_names: Vec<Option<&str>> = params
            .iter()
            .map(|p| match &p.pat {
                SpecPat::Bind(n) => Some(n.as_str()),
                _ => None,
            })
            .collect();
        self.ownership.plan = OwnershipPlan::for_body(expr, self.names.keys().map(String::as_str))?;
        self.ownership.plan.apply_summary(&param_names, summary);
        let unused: Vec<_> = self
            .names
            .iter()
            .filter(|(name, _)| self.ownership.plan.unused_param(name))
            .map(|(_, &local)| local)
            .collect();
        for local in unused {
            self.drop_slot(genr, local);
        }
        Ok(())
    }

    pub(super) fn link_value(&mut self, genr: &Generator<'_>, parent: u32, value: u32, kind: Kind) {
        if kind != Kind::Immediate {
            self.op(I::LocalGet(parent));
            kind.address(self, value);
            self.op(I::Call(genr.link));
        }
    }
}
