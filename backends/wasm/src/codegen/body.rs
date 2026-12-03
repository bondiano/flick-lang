//! Function-local code and temporaries. Every Flick expression leaves a single
//! i64 carrier on the operand stack; boundary and storage types are explicit.

use std::collections::BTreeMap;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind as E, SpecStmt};
use flick_ir::{Lit, Span, Stage};
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, ValType};

use super::module::Generator;
use super::{CodegenError, Result};

#[derive(Default)]
pub(super) struct Body {
    pub params: u32,
    locals: Vec<ValType>,
    instructions: Vec<I<'static>>,
    pub names: BTreeMap<String, u32>,
}

pub(super) fn mem(offset: u64, align: u32) -> MemArg {
    MemArg {
        offset,
        align,
        memory_index: 0,
    }
}

impl Body {
    pub fn new(params: u32) -> Self {
        Self {
            params,
            ..Self::default()
        }
    }

    pub fn op(&mut self, instr: I<'static>) {
        self.instructions.push(instr);
    }

    pub fn ops<const N: usize>(&mut self, instrs: [I<'static>; N]) {
        self.instructions.extend(instrs);
    }

    pub fn temp(&mut self, ty: ValType) -> u32 {
        let local =
            self.params + u32::try_from(self.locals.len()).expect("validated module fits wasm32");
        self.locals.push(ty);
        local
    }

    pub fn save(&mut self, ty: ValType) -> u32 {
        let local = self.temp(ty);
        self.op(I::LocalSet(local));
        local
    }

    pub fn finish(mut self) -> Function {
        self.op(I::End);
        let mut func = Function::new_with_locals_types(self.locals);
        for instruction in self.instructions {
            func.instruction(&instruction);
        }
        func
    }

    pub fn binding(&self, name: &str, span: Span) -> Result<u32> {
        self.names
            .get(name)
            .copied()
            .ok_or_else(|| CodegenError::at(span, format!("unknown local `{name}` in Wasm code")))
    }

    pub fn lower(&mut self, genr: &mut Generator<'_>, e: &SpecExpr) -> Result<()> {
        self.expr(genr, e, false)
    }

    pub fn expr(&mut self, genr: &mut Generator<'_>, e: &SpecExpr, tail: bool) -> Result<()> {
        self.expression(genr, e, tail).map_err(|mut error| {
            error.span.get_or_insert(e.span);
            error
        })
    }

    fn expression(&mut self, genr: &mut Generator<'_>, e: &SpecExpr, tail: bool) -> Result<()> {
        match &e.kind {
            E::Lit(lit) => self.literal(genr, lit, e.span)?,
            E::Local(name) | E::Var(name) => self.op(I::LocalGet(self.binding(name, e.span)?)),
            E::CallDirect { target, dicts } | E::CallFallback { target, dicts }
                if dicts.is_empty() =>
            {
                let index = genr.defined(target, e.span)?;
                self.op(I::Call(index));
            }
            E::Lambda { params, body } => self.lambda(genr, params, body, None)?,
            E::App {
                func,
                arg,
                stage,
                arg_first,
            } => {
                if self.saturated(genr, e, tail)? {
                    return Ok(());
                }
                if *stage == Stage::Runtime && !genr.synchronous_call(func) {
                    return Err(CodegenError::at(
                        e.span,
                        "unsupported effectful application in Wasm seed",
                    ));
                }
                let (closure, arg) = if *arg_first {
                    self.lower(genr, arg)?;
                    let value = self.save(ValType::I64);
                    self.lower(genr, func)?;
                    (self.save(ValType::I64), value)
                } else {
                    self.lower(genr, func)?;
                    let closure = self.save(ValType::I64);
                    self.lower(genr, arg)?;
                    (closure, self.save(ValType::I64))
                };
                self.apply(closure, arg, tail);
            }
            E::Block(statements, result) => {
                for statement in statements {
                    self.statement(genr, statement, e.span)?;
                }
                self.expr(genr, result, tail)?;
            }
            E::If(cond, yes, no) => {
                self.lower(genr, cond)?;
                self.ops([I::I32WrapI64, I::If(BlockType::Result(ValType::I64))]);
                self.expr(genr, yes, tail)?;
                self.op(I::Else);
                self.expr(genr, no, tail)?;
                self.op(I::End);
            }
            E::Match(value, arms) => self.match_expr(genr, value, arms, e.span, tail)?,
            E::Binary(op, left, right) => self.binary(genr, *op, left, right, e.span)?,
            E::Neg(num, value) => self.neg(genr, *num, value)?,
            E::Not(value) => {
                self.lower(genr, value)?;
                self.ops([I::I64Eqz, I::I64ExtendI32U]);
            }
            E::Ignore(value) => {
                self.lower(genr, value)?;
                self.ops([I::Drop, I::I64Const(0)]);
            }
            E::Tuple(_)
            | E::List(_)
            | E::Record { .. }
            | E::RecordOverlay(..)
            | E::FieldByLabel { .. }
            | E::UpdateByLabel { .. }
            | E::FieldOffset { .. }
            | E::UpdateOffset { .. }
            | E::Construct { .. } => self.aggregate(genr, e)?,
            E::CallForeign { target, dicts, .. } if dicts.is_empty() => {
                if let Some(intrinsic) = genr.intrinsics.get(target).copied() {
                    self.intrinsic(genr, intrinsic, super::aggregate::typed(e)?, e.span)?;
                } else {
                    self.foreign(genr, target, e.span)?;
                }
            }
            E::Loop { condition, body } => {
                self.ops([I::Block(BlockType::Empty), I::Loop(BlockType::Empty)]);
                self.lower(genr, condition)?;
                self.ops([I::I64Eqz, I::BrIf(1)]);
                self.lower(genr, body)?;
                self.ops([I::Drop, I::Br(0), I::End, I::End, I::I64Const(0)]);
            }
            E::Box { expr, .. } | E::Unbox { expr, .. } => self.expr(genr, expr, tail)?,
            _ => {
                return Err(CodegenError::at(
                    e.span,
                    format!("unsupported Wasm seed expression: {}", kind_name(&e.kind)),
                ));
            }
        }
        Ok(())
    }

    pub(super) fn literal(
        &mut self,
        genr: &mut Generator<'_>,
        lit: &Lit,
        span: Span,
    ) -> Result<()> {
        let bits = match lit {
            Lit::Int(n) => i64::from(*n),
            Lit::Int8(n) => i64::from(*n),
            Lit::Int16(n) => i64::from(*n),
            Lit::Int64(n) => *n,
            Lit::UInt8(n) => i64::from(*n),
            Lit::UInt16(n) => i64::from(*n),
            Lit::UInt32(n) => i64::from(*n),
            Lit::UInt64(n) => n.cast_signed(),
            Lit::Float(n) => n.to_bits().cast_signed(),
            Lit::Float32(n) => i64::from(n.to_bits()),
            Lit::Bool(b) => i64::from(*b),
            Lit::Unit => 0,
            Lit::String(s) => i64::from(genr.string(s)?),
            Lit::BigInt(_) => {
                return Err(CodegenError::at(
                    span,
                    "arbitrary-precision integers are outside the Wasm seed profile",
                ));
            }
        };
        self.op(I::I64Const(bits));
        Ok(())
    }

    fn statement(&mut self, genr: &mut Generator<'_>, stmt: &SpecStmt, span: Span) -> Result<()> {
        match stmt {
            SpecStmt::Let { pat, value, .. } => {
                self.lower(genr, value)?;
                let saved = self.save(ValType::I64);
                self.bind(genr, pat, saved, value.ty.as_ref(), span)?;
            }
            SpecStmt::Var { name, value, .. } => {
                self.lower(genr, value)?;
                let saved = self.save(ValType::I64);
                self.names.insert(name.clone(), saved);
            }
            SpecStmt::Assign(name, value) => {
                self.lower(genr, value)?;
                self.op(I::LocalSet(self.binding(name, span)?));
            }
            SpecStmt::Fun {
                name,
                rec,
                value,
                dicts,
                ..
            } if dicts.is_empty() => {
                if *rec && let E::Lambda { params, body } = &value.kind {
                    self.lambda(genr, params, body, Some(name))?;
                } else {
                    self.lower(genr, value)?;
                }
                let saved = self.save(ValType::I64);
                self.names.insert(name.clone(), saved);
            }
            SpecStmt::Expr(e) => {
                self.lower(genr, e)?;
                self.op(I::Drop);
            }
            SpecStmt::Fun { .. } => {
                return Err(CodegenError::at(
                    span,
                    "local function requires runtime dictionaries",
                ));
            }
        }
        Ok(())
    }
}

fn kind_name(kind: &E) -> &'static str {
    match kind {
        E::Await(_) => "await",
        E::Task(_) => "task",
        E::Storage(_, _) => "storage",
        E::Handle(_) => "handler",
        E::Perform { .. } => "perform",
        E::Generate { .. } => "generator",
        E::Each { .. } => "each",
        E::Yield(_) => "yield",
        E::MethodCall { .. } | E::Dicts(..) | E::Dictionary(_) | E::Abstract(..) => {
            "runtime dictionary"
        }
        E::FieldByLabel { .. } | E::UpdateByLabel { .. } | E::RecordOverlay(..) => "dynamic record",
        E::LoopExit { .. } | E::ControlLoop { .. } => "source control loop",
        E::Unwrap(_) => "unwrap",
        E::Lift(..) => "lift",
        E::Within(..) | E::WithOwnerEvidence(..) | E::ReadOwnerEvidence => "owner evidence",
        _ => "unsupported call or value",
    }
}
