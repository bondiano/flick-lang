use std::collections::VecDeque;

use flick_backend_support::layout::{TypeRepr, memory::variant_cell_layout_of};
use flick_backend_support::specialize::{SpecExpr, SpecExprKind as E};
use flick_ir::{Constructor, Rep, Stage};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::{Result, aggregate::typed, body::Body, module::Generator};

pub(super) struct ConstructorCall<'a> {
    pub ctor: &'a Constructor,
    pub args: Vec<&'a SpecExpr>,
    pub order: VecDeque<usize>,
}

impl<'a> ConstructorCall<'a> {
    pub fn decode(mut expr: &'a SpecExpr) -> Option<Self> {
        let mut stages = Vec::new();
        while let E::App {
            func,
            arg,
            arg_first,
            stage,
        } = &expr.kind
        {
            if *stage == Stage::Runtime {
                return None;
            }
            stages.push((arg.as_ref(), *arg_first));
            expr = func;
        }
        let E::Construct { ctor, dicts, .. } = &expr.kind else {
            return None;
        };
        if ctor.rep != Rep::Tagged
            || ctor.dicts != 0
            || !dicts.is_empty()
            || stages.is_empty()
            || stages.len() != ctor.arity
        {
            return None;
        }
        let mut args = Vec::with_capacity(stages.len());
        let mut order = VecDeque::with_capacity(stages.len());
        for (i, (arg, first)) in stages.into_iter().rev().enumerate() {
            args.push(arg);
            if first {
                order.push_front(i);
            } else {
                order.push_back(i);
            }
        }
        Some(Self { ctor, args, order })
    }
}

impl Body {
    pub(super) fn saturated_constructor(
        &mut self,
        g: &mut Generator<'_>,
        expr: &SpecExpr,
    ) -> Result<bool> {
        let Some(call) = ConstructorCall::decode(expr) else {
            return Ok(false);
        };
        let ty = typed(expr)?;
        let layout = g.layout(ty)?;
        let TypeRepr::Data(data) = &layout.repr else {
            return Ok(false);
        };
        let mut args = vec![0; call.args.len()];
        for i in call.order {
            self.lower(g, call.args[i])?;
            args[i] = self.save(ValType::I64);
        }
        let tag = g.layout_tag(ty)?;
        let original = self
            .ownership
            .plan
            .constructor_source(expr)
            .and_then(|(base, old_name)| {
                let old = data.variants.iter().find(|v| v.name == old_name)?;
                let new = data.variants.iter().find(|v| v.name == call.ctor.name)?;
                (variant_cell_layout_of(&layout, old) == variant_cell_layout_of(&layout, new))
                    .then_some(base)
            });
        let (dest, chain) = self.rebuild_cell(g, original, &layout, tag, expr.span)?;
        self.write_variant(g, &layout, &call.ctor.name, &args, expr.span, dest)?;
        if let (Some(base), Some(chain)) = (original, chain) {
            self.ops([I::LocalGet(chain), I::Call(g.drop_edges)]);
            // Match owns its scrutinee. A reused cell needs a distinct result
            // reference before the match scope releases the scrutinee.
            self.ops([
                I::LocalGet(dest),
                I::LocalGet(base),
                I::I32WrapI64,
                I::I32Eq,
                I::If(BlockType::Empty),
                I::LocalGet(dest),
                I::Call(g.retain),
                I::End,
            ]);
        }
        Ok(true)
    }
}
