//! Curried closure entries take (closure, argument). The closure packs its
//! table slot in the low word and its captured environment pointer in the high.

use flick_backend_support::specialize::{SpecExpr, SpecParam, SymbolId, ValueRep};
use flick_ir::Span;
use wasm_encoder::{Instruction as I, ValType};

use super::body::{Body, mem};
use super::module::Generator;
use super::{CodegenError, Result};

impl Body {
    pub fn saturated(
        &mut self,
        g: &mut Generator<'_>,
        expression: &SpecExpr,
        tail: bool,
    ) -> Result<bool> {
        use flick_backend_support::specialize::SpecExprKind as E;
        use std::collections::VecDeque;
        let mut current = expression;
        let mut stages = Vec::new();
        while let E::App {
            func,
            arg,
            arg_first,
            stage,
        } = &current.kind
        {
            if *stage == flick_ir::Stage::Runtime {
                return Ok(false);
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
            E::CallForeign { target, dicts, .. } if dicts.is_empty() => {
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
            self.lower(g, stages[n - 1 - i].0)?;
            arguments[i] = self.save(ValType::I64);
        }
        let mark = if !tail
            && expression
                .ty
                .as_ref()
                .is_some_and(|ty| matches!(g.escapes(ty), Ok(false)))
        {
            self.op(I::GlobalGet(0));
            Some(self.save(ValType::I32))
        } else {
            None
        };
        for arg in arguments {
            self.op(I::LocalGet(arg));
        }
        self.op(if tail {
            I::ReturnCall(index)
        } else {
            I::Call(index)
        });
        if let Some(mark) = mark {
            self.ops([I::LocalGet(mark), I::GlobalSet(0)]);
        }
        Ok(true)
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

    fn capture(&mut self, genr: &Generator<'_>, entry: u32, locals: &[u32]) -> Result<()> {
        let bytes = u32::try_from(locals.len())
            .ok()
            .and_then(|n| n.checked_mul(8))
            .ok_or_else(|| CodegenError::program("closure environment exceeds wasm32"))?;
        if bytes == 0 {
            self.op(I::I64Const(i64::from(entry) + 1));
            return Ok(());
        }
        let env = self.allocate(genr, bytes, 8);
        for (i, &local) in locals.iter().enumerate() {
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
        recursive: Option<&String>,
    ) -> Result<()> {
        let Some((param, remaining)) = params.split_first() else {
            return self.lower(genr, body);
        };
        let mut entry = Body::new(2);
        let mut captured = vec![];
        for (i, (name, &local)) in self.names.iter().enumerate() {
            captured.push(local);
            let restored = entry.captured(i);
            entry.names.insert(name.clone(), restored);
        }
        if let Some(name) = recursive {
            entry.names.insert(name.clone(), 0);
        }
        let ty = match &param.rep {
            ValueRep::Unboxed(ty) => Some(ty),
            ValueRep::Boxed => None,
        };
        entry.bind(genr, &param.pat, 1, ty, body.span)?;
        if remaining.is_empty() {
            entry.expr(genr, body, true)?;
        } else {
            entry.lambda(genr, remaining, body, None)?;
        }
        let idx = genr.reserve(vec![ValType::I64; 2], Some(ValType::I64));
        genr.set(idx, entry);
        self.capture(genr, idx, &captured)
    }

    /// Build a curried wrapper with an uncurried final machine-code body.
    /// Each partial application captures the arguments already supplied.
    pub fn curry(
        &mut self,
        genr: &mut Generator<'_>,
        arity: usize,
        build: &mut impl FnMut(&mut Body, &mut Generator<'_>, &[u32]) -> Result<()>,
    ) -> Result<()> {
        if arity == 0 {
            return build(self, genr, &[]);
        }
        let mut next = None;
        for n in (0..arity).rev() {
            let mut entry = Body::new(2);
            let mut args = (0..n).map(|i| entry.captured(i)).collect::<Vec<_>>();
            args.push(1);
            if let Some(target) = next {
                entry.capture(genr, target, &args)?;
            } else {
                build(&mut entry, genr, &args)?;
            }
            let idx = genr.reserve(vec![ValType::I64; 2], Some(ValType::I64));
            genr.set(idx, entry);
            next = Some(idx);
        }
        self.capture(genr, next.expect("nonzero curry arity"), &[])
    }

    pub fn foreign(
        &mut self,
        genr: &mut Generator<'_>,
        symbol: &SymbolId,
        span: Span,
    ) -> Result<()> {
        let import = genr
            .imports
            .get(symbol)
            .cloned()
            .ok_or_else(|| CodegenError::at(span, "missing Wasm foreign import"))?;
        self.curry(genr, import.params.len(), &mut |body, _genr, args| {
            for (&arg, &ty) in args.iter().zip(&import.params) {
                body.op(I::LocalGet(arg));
                body.native(ty);
            }
            body.op(I::Call(import.index));
            body.carrier(import.result, import.signed);
            Ok(())
        })
    }
}
