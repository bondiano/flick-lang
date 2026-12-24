//! Function-local code and temporaries. Every Flick expression leaves a single
//! i64 carrier on the operand stack; boundary and storage types are explicit.

use std::collections::BTreeMap;
use std::mem;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind as E, SpecPat, SpecStmt};
use flick_ir::{Lit, Span, Stage};
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, ValType};

use super::module::Generator;
use super::no_alloc::Step;
use super::ownership::{Kind, Ownership};
use super::{CodegenError, Result};

#[derive(Default)]
pub(super) struct Body {
    pub params: u32,
    locals: Vec<ValType>,
    instructions: Vec<I<'static>>,
    pub names: BTreeMap<String, u32>,
    pub ownership: Ownership,
    pub(super) depth: u32,
    pub(super) handler: Option<(u32, usize)>,
    /// The expression being emitted, and what its code can do about memory.
    at: Option<Span>,
    steps: Vec<(Step, Option<Span>)>,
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
        match instr {
            I::If(_) | I::Block(_) | I::Loop(_) => self.depth += 1,
            I::End => self.depth -= 1,
            _ => {}
        }
        self.steps
            .extend(Step::of(&instr).map(|step| (step, self.at)));
        self.instructions.push(instr);
    }

    pub fn ops<const N: usize>(&mut self, instrs: [I<'static>; N]) {
        for instr in instrs {
            self.op(instr);
        }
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

    pub fn take_steps(&mut self) -> Vec<(Step, Option<Span>)> {
        mem::take(&mut self.steps)
    }

    pub fn finish(mut self) -> Function {
        debug_assert_eq!(self.depth, 0);
        self.instructions.push(I::End);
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
        self.expr(genr, e, false)?;
        let kind = self.value_kind(genr, e)?;
        self.track_top(kind);
        Ok(())
    }

    pub fn expr(&mut self, genr: &mut Generator<'_>, e: &SpecExpr, tail: bool) -> Result<()> {
        let outer = self.at.replace(e.span);
        self.enter_expression(genr, e);
        let mark = self.checkpoint();
        let owned = self.expression(genr, e, tail).map_err(|mut error| {
            error.span.get_or_insert(e.span);
            error
        })?;
        if !owned {
            let kind = self.value_kind(genr, e)?;
            self.own_borrowed(genr, kind, e.ty.as_ref(), e.span)?;
        }
        self.clean(genr, mark);
        self.at = outer;
        Ok(())
    }

    fn expression(&mut self, genr: &mut Generator<'_>, e: &SpecExpr, tail: bool) -> Result<bool> {
        match &e.kind {
            E::Lit(lit) => self.literal(genr, lit, e.span)?,
            E::Local(name) | E::Var(name) => {
                let local = self.binding(name, e.span)?;
                self.op(I::LocalGet(local));
                if self.ownership.plan.takes(e) && self.owns(local) {
                    self.ops([I::I64Const(0), I::LocalSet(local)]);
                    return Ok(true);
                }
            }
            E::CallDirect { target, dicts } | E::CallFallback { target, dicts }
                if dicts.is_empty() =>
            {
                let index = genr.defined(target, e.span)?;
                self.op(I::Call(index));
                return Ok(true);
            }
            E::Lambda { params, body } => self.lambda(genr, params, body, e.ty.as_ref(), None)?,
            E::App { .. } => {
                self.application(genr, e, tail)?;
                return Ok(true);
            }
            E::Storage(op, args, _) => return self.storage(genr, e, op, args, tail),
            E::Handle(h) => {
                self.handle_failure(genr, h, e.span, tail)?;
                return Ok(true);
            }
            E::Block(statements, result) => {
                let outer = self.names.clone();
                for statement in statements {
                    self.statement(genr, statement, e.span)?;
                }
                self.expr(genr, result, tail)?;
                self.names = outer;
                return Ok(true);
            }
            E::If(cond, yes, no) => {
                self.lower(genr, cond)?;
                self.ops([I::I32WrapI64, I::If(BlockType::Result(ValType::I64))]);
                self.expr(genr, yes, tail)?;
                self.op(I::Else);
                self.expr(genr, no, tail)?;
                self.op(I::End);
                return Ok(true);
            }
            E::Match(value, arms) => {
                self.match_expr(genr, value, arms, e.span, tail)?;
                return Ok(true);
            }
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
            | E::Construct { .. } => {
                self.aggregate(genr, e)?;
                // A rebuild transfers the old unique token or returns the fresh allocation.
                return Ok(matches!(
                    e.kind,
                    E::RecordOverlay(..) | E::UpdateByLabel { .. } | E::UpdateOffset { .. }
                ));
            }
            E::CallForeign { target, dicts, .. } if dicts.is_empty() => {
                if let Some(intrinsic) = genr.intrinsics.get(target).copied() {
                    self.intrinsic(genr, intrinsic, super::aggregate::typed(e)?, e.span)?;
                } else {
                    self.foreign(genr, target, super::aggregate::typed(e)?, e.span)?;
                }
            }
            E::Loop { condition, body } => self.emit_loop(genr, condition, body)?,
            E::Box { expr, .. } | E::Unbox { expr, .. } | E::Lift(expr, _) => {
                self.expr(genr, expr, tail)?;
                return Ok(true);
            }
            _ => {
                return Err(CodegenError::at(
                    e.span,
                    format!("unsupported Wasm seed expression: {}", kind_name(&e.kind)),
                ));
            }
        }
        Ok(false)
    }

    fn emit_loop(
        &mut self,
        genr: &mut Generator<'_>,
        condition: &SpecExpr,
        body: &SpecExpr,
    ) -> Result<()> {
        self.ops([I::Block(BlockType::Empty), I::Loop(BlockType::Empty)]);
        self.lower(genr, condition)?;
        self.ops([I::I64Eqz, I::BrIf(1)]);
        let iteration = self.checkpoint();
        self.lower(genr, body)?;
        self.clean(genr, iteration);
        self.ops([I::Drop, I::Br(0), I::End, I::End, I::I64Const(0)]);
        Ok(())
    }

    fn application(
        &mut self,
        genr: &mut Generator<'_>,
        expression: &SpecExpr,
        tail: bool,
    ) -> Result<()> {
        let E::App {
            func: function,
            arg: argument,
            stage,
            arg_first,
            ..
        } = &expression.kind
        else {
            unreachable!("application expression")
        };
        if self.saturated(genr, expression, tail)? {
            return Ok(());
        }
        if *stage == Stage::Runtime && !genr.synchronous_call(function) {
            return Err(CodegenError::at(
                expression.span,
                "unsupported effectful application in Wasm seed",
            ));
        }
        let (first, second) = if *arg_first {
            (argument, function)
        } else {
            (function, argument)
        };
        let mark = self.checkpoint();
        let first_kind = self.value_kind(genr, first)?;
        self.expr(genr, first, false)?;
        let first = self.save(ValType::I64);
        self.own(first, first_kind);
        self.expr(genr, second, false)?;
        let second = self.save(ValType::I64);
        self.transfer_since(mark);
        let (closure, arg) = if *arg_first {
            (second, first)
        } else {
            (first, second)
        };
        if tail {
            self.clean_tail(genr);
        }
        self.apply(closure, arg, tail);
        if !tail && *stage == Stage::Runtime {
            self.propagate_failure(genr);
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
        let inserted = match stmt {
            SpecStmt::Let { pat, value, .. } => {
                self.expr(genr, value, false)?;
                let saved = self.save(ValType::I64);
                let kind = self.value_kind(genr, value)?;
                self.own(saved, kind);
                if let SpecPat::Bind(name) = pat {
                    self.names.insert(name.clone(), saved);
                    Some((name, saved))
                } else {
                    self.bind(genr, pat, saved, value.ty.as_ref(), span)?;
                    None
                }
            }
            SpecStmt::Var { name, value, .. } => {
                self.expr(genr, value, false)?;
                let saved = self.save(ValType::I64);
                let kind = self.value_kind(genr, value)?;
                self.own(saved, kind);
                self.names.insert(name.clone(), saved);
                Some((name, saved))
            }
            SpecStmt::Assign(name, value) => {
                self.expr(genr, value, false)?;
                let local = self.binding(name, span)?;
                self.release_value(genr, local, self.local_kind(local));
                self.op(I::LocalSet(local));
                None
            }
            SpecStmt::Fun {
                name,
                rec,
                value,
                dicts,
                ..
            } if dicts.is_empty() => {
                if *rec && let E::Lambda { params, body } = &value.kind {
                    let mark = self.checkpoint();
                    self.lambda(genr, params, body, value.ty.as_ref(), Some(name))?;
                    self.retain_top(genr, Kind::Closure);
                    self.clean(genr, mark);
                } else {
                    self.expr(genr, value, false)?;
                }
                let saved = self.save(ValType::I64);
                self.own(saved, Kind::Closure);
                self.names.insert(name.clone(), saved);
                Some((name, saved))
            }
            SpecStmt::Expr(e) => {
                let mark = self.checkpoint();
                self.lower(genr, e)?;
                self.op(I::Drop);
                self.clean(genr, mark);
                None
            }
            SpecStmt::Fun { .. } => {
                return Err(CodegenError::at(
                    span,
                    "local function requires runtime dictionaries",
                ));
            }
        };
        if let Some((name, local)) = inserted
            && self.ownership.plan.unused_binding(stmt, name)
        {
            self.drop_slot(genr, local);
        }
        Ok(())
    }
}

fn kind_name(kind: &E) -> &'static str {
    match kind {
        E::Await(_) => "await",
        E::Task(_) => "task",
        E::Storage(_, _, _) => "storage",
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
