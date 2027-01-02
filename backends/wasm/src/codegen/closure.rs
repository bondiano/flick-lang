//! Curried closure entries take (closure, argument). The closure packs its
//! table slot in the low word and its captured environment pointer in the high.

use std::collections::VecDeque;

use flick_backend_support::specialize::{SpecExpr, SpecParam, SpecPat, SymbolId, ValueRep};
use flick_ir::{IrType, Span, Stage, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::body::{Body, mem};
use super::module::Generator;
use super::ownership::Kind;
use super::runtime::FAILURE;
use super::{CodegenError, Result};

impl Body {
    pub fn saturated(
        &mut self,
        g: &mut Generator<'_>,
        expression: &SpecExpr,
        tail: bool,
    ) -> Result<bool> {
        use flick_backend_support::specialize::SpecExprKind as E;
        if self.saturated_constructor(g, expression)? {
            return Ok(true);
        }
        let mut current = expression;
        let mut stages = Vec::new();
        // only the last argument may run effects: the direct body runs whole
        let mut runs = false;
        while let E::App {
            func,
            arg,
            arg_first,
            stage,
        } = &current.kind
        {
            if *stage == Stage::Runtime {
                if !stages.is_empty() {
                    return Ok(false);
                }
                runs = true;
            }
            stages.push((arg.as_ref(), *arg_first));
            current = func;
        }
        let (index, n) = match &current.kind {
            E::CallDirect { target, dicts } if dicts.is_empty() => {
                let Some(&direct) = g.direct.get(target) else {
                    return Ok(false);
                };
                direct
            }
            E::CallForeign { target, dicts, .. } if dicts.is_empty() && !runs => {
                let Some(op) = g.intrinsics.get(target).copied() else {
                    return Ok(false);
                };
                if op.arity() != stages.len() {
                    return Ok(false);
                }
                (
                    g.kernel_function(op, super::aggregate::typed(current)?, current.span)?,
                    op.arity(),
                )
            }
            _ => return Ok(false),
        };
        if n != stages.len() {
            return Ok(false);
        }
        let mark = self.checkpoint();
        let arguments = self.arguments(g, &stages)?;
        self.transfer_since(mark);
        if tail {
            self.clean_tail(g);
        }
        for arg in arguments {
            self.op(I::LocalGet(arg));
        }
        self.op(if tail {
            I::ReturnCall(index)
        } else {
            I::Call(index)
        });
        if runs && !tail {
            self.propagate_failure(g);
        }
        Ok(true)
    }

    /// Evaluates the arguments of a call, given from the last one to the first
    /// with whether each runs before its function, in the order of the program.
    /// The slots are in the order of the parameters and own their values.
    pub(super) fn arguments(
        &mut self,
        g: &mut Generator<'_>,
        stages: &[(&SpecExpr, bool)],
    ) -> Result<Vec<u32>> {
        let n = stages.len();
        let mut evaluation = VecDeque::new();
        for (i, (_, first)) in stages.iter().rev().enumerate() {
            if *first {
                evaluation.push_front(i);
            } else {
                evaluation.push_back(i);
            }
        }
        let mut arguments = vec![0; n];
        for i in evaluation {
            let arg = stages[n - 1 - i].0;
            self.expr(g, arg, false)?;
            arguments[i] = self.save(ValType::I64);
            self.own(arguments[i], self.value_kind(g, arg)?);
        }
        Ok(arguments)
    }

    /// Leaves with the failure of the call just made, if it failed.
    pub(super) fn propagate_failure(&mut self, g: &Generator<'_>) {
        self.ops([I::GlobalGet(FAILURE), I::If(BlockType::Empty)]);
        self.propagate(g);
        self.op(I::End);
    }

    pub fn apply(&mut self, closure: u32, arg: u32, tail: bool) {
        self.ops([
            I::LocalGet(closure),
            I::LocalGet(arg),
            I::LocalGet(closure),
            I::I32WrapI64,
        ]);
        self.op(if tail {
            I::ReturnCallIndirect {
                type_index: 0,
                table_index: 0,
            }
        } else {
            I::CallIndirect {
                type_index: 0,
                table_index: 0,
            }
        });
    }

    fn capture(&mut self, genr: &Generator<'_>, entry: u32, locals: &[(u32, Kind)]) -> Result<()> {
        let bytes = u32::try_from(locals.len())
            .ok()
            .and_then(|n| n.checked_mul(8))
            .ok_or_else(|| CodegenError::program("closure environment exceeds wasm32"))?;
        if bytes == 0 {
            self.op(I::I64Const(i64::from(entry) + 1));
            return Ok(());
        }
        let env = self.allocate(genr, bytes, 8);
        for (i, &(local, kind)) in locals.iter().enumerate() {
            self.link_value(genr, env, local, kind);
            self.ops([
                I::LocalGet(env),
                I::LocalGet(local),
                I::I64Store(mem(i as u64 * 8, 3)),
            ]);
        }
        self.ops([
            I::LocalGet(env),
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::I64Const(i64::from(entry) + 1),
            I::I64Or,
        ]);
        Ok(())
    }

    fn captured(&mut self, i: usize) -> u32 {
        self.ops([
            I::LocalGet(0),
            I::I64Const(32),
            I::I64ShrU,
            I::I32WrapI64,
            I::I64Load(mem(i as u64 * 8, 3)),
        ]);
        self.save(ValType::I64)
    }

    pub fn lambda(
        &mut self,
        genr: &mut Generator<'_>,
        params: &[SpecParam],
        body: &SpecExpr,
        signature: Option<&TypeRef>,
        recursive: Option<&String>,
    ) -> Result<()> {
        let Some((param, remaining)) = params.split_first() else {
            return self.lower(genr, body);
        };
        let mut entry = Body::new(2);
        entry.own(0, Kind::Closure);
        let mut captured = vec![];
        for (i, (name, &local)) in self.names.iter().enumerate() {
            let kind = self.local_kind(local);
            captured.push((local, kind));
            let restored = entry.captured(i);
            entry.ownership.kinds.insert(restored, kind);
            entry.names.insert(name.clone(), restored);
        }
        if let Some(name) = recursive {
            // The environment owns the restored captures for the whole call.
            // A recursive self-reference borrows it just like another capture.
            entry.op(I::LocalGet(0));
            let this = entry.save(ValType::I64);
            entry.ownership.kinds.insert(this, Kind::Closure);
            entry.names.insert(name.clone(), this);
        }
        let signature = signature.and_then(|ty| match &**ty {
            IrType::Fun { param, result, .. } => Some((param, result)),
            _ => None,
        });
        let ty = match &param.rep {
            ValueRep::Unboxed(ty) => Some(ty),
            ValueRep::Boxed => signature
                .map(|(argument, _)| argument)
                .or(param.boxed_ty.as_ref())
                .or_else(|| match (&param.pat, param.binder_reps.as_slice()) {
                    (SpecPat::Bind(arg), [(name, ValueRep::Unboxed(ty))]) if arg == name => {
                        Some(ty)
                    }
                    _ => None,
                }),
        }
        .ok_or_else(|| {
            CodegenError::at(body.span, "Wasm callback needs a concrete argument type")
        })?;
        entry.own(1, genr.kind(ty)?);
        entry.bind(genr, &param.pat, 1, Some(ty), body.span)?;
        if remaining.is_empty() {
            entry.prepare_plan(genr, body)?;
            entry.expr(genr, body, true)?;
        } else {
            entry.lambda(
                genr,
                remaining,
                body,
                signature.map(|(_, result)| result),
                None,
            )?;
            entry.retain_top(genr, Kind::Closure);
        }
        entry.clean(genr, 0);
        let idx = genr.reserve(vec![ValType::I64; 2], Some(ValType::I64));
        genr.set(idx, entry);
        self.capture(genr, idx, &captured)
    }

    /// Build a curried wrapper with an uncurried final machine-code body.
    /// Each partial application captures the arguments already supplied.
    pub fn curry(
        &mut self,
        genr: &mut Generator<'_>,
        params: &[Kind],
        result: Kind,
        build: &mut impl FnMut(&mut Body, &mut Generator<'_>, &[u32]) -> Result<bool>,
    ) -> Result<()> {
        if params.is_empty() {
            if build(self, genr, &[])? {
                self.track_top(result);
            }
            return Ok(());
        }
        let mut next = None;
        for n in (0..params.len()).rev() {
            let mut entry = Body::new(2);
            entry.own(0, Kind::Closure);
            entry.own(1, params[n]);
            let mut args = (0..n).map(|i| entry.captured(i)).collect::<Vec<_>>();
            args.push(1);
            if let Some(target) = next {
                let captures = args
                    .iter()
                    .copied()
                    .zip(params.iter().copied())
                    .collect::<Vec<_>>();
                entry.capture(genr, target, &captures)?;
                entry.retain_top(genr, Kind::Closure);
            } else if !build(&mut entry, genr, &args)? {
                entry.retain_top(genr, result);
            }
            entry.clean(genr, 0);
            let idx = genr.reserve(vec![ValType::I64; 2], Some(ValType::I64));
            genr.set(idx, entry);
            next = Some(idx);
        }
        self.capture(genr, next.expect("nonzero curry arity"), &[])
    }

    /// The caller of a curried wrapper already owns its incoming closure and argument.
    /// Forward fresh tokens for captured values before disposing the environment.
    pub fn forward(&mut self, genr: &Generator<'_>, target: u32, args: &[u32], kinds: &[Kind]) {
        for (&arg, &kind) in args.iter().zip(kinds) {
            self.retain_value(genr, arg, kind);
            self.op(I::LocalGet(arg));
        }
        self.op(I::Call(target));
    }

    pub fn foreign(
        &mut self,
        genr: &mut Generator<'_>,
        symbol: &SymbolId,
        ty: &TypeRef,
        span: Span,
    ) -> Result<()> {
        let import = genr
            .imports
            .get(symbol)
            .cloned()
            .ok_or_else(|| CodegenError::at(span, "missing Wasm foreign import"))?;
        let (params, result) = genr.signature_kinds(ty, import.params.len(), span)?;
        self.curry(genr, &params, result, &mut |body, _genr, args| {
            for (&arg, &ty) in args.iter().zip(&import.params) {
                body.op(I::LocalGet(arg));
                body.native(ty);
            }
            body.op(I::Call(import.index));
            body.carrier(import.result, import.signed);
            Ok(true)
        })
    }
}

impl Generator<'_> {
    pub fn signature_kinds(
        &mut self,
        mut ty: &TypeRef,
        arity: usize,
        span: Span,
    ) -> Result<(Vec<Kind>, Kind)> {
        let mut params = Vec::with_capacity(arity);
        for _ in 0..arity {
            let IrType::Fun { param, result, .. } = &**ty else {
                return Err(CodegenError::at(
                    span,
                    "Wasm function lacks its argument type",
                ));
            };
            params.push(self.kind(param)?);
            ty = result;
        }
        Ok((params, self.kind(ty)?))
    }
}
