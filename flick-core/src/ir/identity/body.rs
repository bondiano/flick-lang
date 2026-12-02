use std::collections::{BTreeMap, BTreeSet};
use std::iter;

use super::ValueId;

use ciborium::Value;
use flick_ir::{Arm, BinOp, Expr, ExprKind, IrType, Lit, Pat, Stage, Stmt, TypeRef};

/// Arrays have a fixed variant tag and positional fields. No maps, Rust enum
/// discriminants, native-width integers, or interner indices enter the wire.
fn node<const N: usize>(tag: u8, fields: [Value; N]) -> Value {
    Value::Array(iter::once(tag.into()).chain(fields).collect())
}

fn list<T>(items: &[T], f: impl FnMut(&T) -> Option<Value>) -> Option<Value> {
    items.iter().map(f).collect::<Option<_>>().map(Value::Array)
}

fn stage(stage: Stage) -> Value {
    match stage {
        Stage::Pure => 0.into(),
        Stage::Sync => 1.into(),
        Stage::Runtime => 2.into(),
    }
}

fn position(names: &[String], name: &str) -> Option<Value> {
    let index = names.iter().rev().position(|bound| bound == name)?;
    Some(u64::try_from(index).ok()?.into())
}

pub(super) struct Encoder<'a> {
    origins: &'a BTreeMap<String, String>,
    params: &'a [String],
    locals: Vec<String>,
    pub(super) references: BTreeSet<ValueId>,
}

impl<'a> Encoder<'a> {
    pub(super) fn new(origins: &'a BTreeMap<String, String>, params: &'a [String]) -> Self {
        Self {
            origins,
            params,
            locals: vec![],
            references: BTreeSet::new(),
        }
    }

    fn symbol(&self, module: &str, name: &str) -> Option<Value> {
        let origin = self.origins.get(module)?;
        Some(Value::Array(vec![
            origin.as_str().into(),
            module.into(),
            name.into(),
        ]))
    }

    fn ty(&self, ty: &TypeRef) -> Option<Value> {
        Some(match &**ty {
            IrType::Named { module, name, args } => {
                node(0, [self.symbol(module, name)?, list(args, |t| self.ty(t))?])
            }
            IrType::Var(name) => node(1, [position(self.params, name)?]),
            IrType::App { head, args } => node(2, [self.ty(head)?, list(args, |t| self.ty(t))?]),
            IrType::Fun {
                param,
                stage: s,
                result,
            } => node(3, [self.ty(param)?, stage(*s), self.ty(result)?]),
            IrType::Tuple(fields) => node(4, [list(fields, |t| self.ty(t))?]),
            IrType::Record { fields, tail: None } => node(
                5,
                [list(fields, |(label, t)| {
                    Some(Value::Array(vec![label.as_str().into(), self.ty(t)?]))
                })?],
            ),
            IrType::Record { tail: Some(_), .. }
            | IrType::Forall { .. }
            | IrType::Exists { .. } => return None,
        })
    }

    pub(super) fn optional_type(&self, ty: Option<&TypeRef>) -> Option<Value> {
        ty.map_or(Some(Value::Null), |t| self.ty(t))
    }

    fn pattern(&mut self, pat: &Pat) -> Option<Value> {
        Some(match pat {
            Pat::Wild => node(0, []),
            Pat::Bind(name) => {
                self.locals.push(name.clone());
                node(1, [])
            }
            Pat::Lit(lit) => node(2, [literal(lit)?]),
            Pat::Tuple(parts) => node(3, [list(parts, |p| self.pattern(p))?]),
            Pat::List(parts, rest) => node(
                4,
                [
                    list(parts, |p| self.pattern(p))?,
                    rest.as_deref()
                        .map_or(Some(Value::Null), |p| self.pattern(p))?,
                ],
            ),
            Pat::Record(fields) => node(
                5,
                [list(fields, |(name, p)| {
                    Some(Value::Array(vec![name.as_str().into(), self.pattern(p)?]))
                })?],
            ),
            Pat::Con(..) | Pat::Or(_) => return None,
        })
    }

    fn bindings(&self, entries: &[(String, TypeRef)]) -> Option<Value> {
        list(entries, |(name, ty)| {
            Some(Value::Array(vec![
                position(&self.locals, name)?,
                self.ty(ty)?,
            ]))
        })
    }

    fn arm(&mut self, arm: &Arm) -> Option<Value> {
        let depth = self.locals.len();
        let fields = Value::Array(vec![
            self.pattern(&arm.pat)?,
            self.bindings(&arm.binder_types)?,
            arm.guard
                .as_ref()
                .map_or(Some(Value::Null), |g| self.expr(g))?,
            self.expr(&arm.body)?,
        ]);
        self.locals.truncate(depth);
        Some(fields)
    }

    fn statement(&mut self, stmt: &Stmt) -> Option<Value> {
        Some(match stmt {
            Stmt::Let {
                pat,
                binder_types,
                value,
            } => {
                let rhs = self.expr(value)?;
                node(0, [self.pattern(pat)?, self.bindings(binder_types)?, rhs])
            }
            Stmt::Var { name, ty, value } => {
                let rhs = self.expr(value)?;
                self.locals.push(name.clone());
                node(1, [self.optional_type(ty.as_ref())?, rhs])
            }
            Stmt::Assign(name, rhs) => node(2, [position(&self.locals, name)?, self.expr(rhs)?]),
            Stmt::Expr(e) => node(3, [self.expr(e)?]),
            Stmt::Fun { .. } => return None,
        })
    }

    pub(super) fn expr(&mut self, expr: &Expr) -> Option<Value> {
        let depth = self.locals.len();
        let ty = self.optional_type(expr.ty.as_ref())?;
        let kind = self.kind(&expr.kind)?;
        self.locals.truncate(depth);
        Some(Value::Array(vec![ty, kind]))
    }

    fn kind(&mut self, kind: &ExprKind) -> Option<Value> {
        use ExprKind as E;
        Some(match kind {
            E::Lit(lit) => node(0, [literal(lit)?]),
            E::Local(name) => node(1, [position(&self.locals, name)?]),
            E::Var(name) => node(2, [position(&self.locals, name)?]),
            E::Global {
                module,
                name,
                type_args,
            } => {
                let id = ValueId::new(self.origins, module, name)?;
                let symbol = id.wire();
                self.references.insert(id);
                node(3, [symbol, list(type_args, |t| self.ty(t))?])
            }
            E::App {
                func,
                arg,
                stage: s,
                arg_first,
            } => node(
                4,
                [
                    self.expr(func)?,
                    self.expr(arg)?,
                    stage(*s),
                    (*arg_first).into(),
                ],
            ),
            E::Lambda { params, body } => {
                let args = list(params, |p| {
                    Some(Value::Array(vec![
                        self.pattern(&p.pat)?,
                        stage(p.stage),
                        self.optional_type(p.ty.as_ref())?,
                        self.bindings(&p.binder_types)?,
                    ]))
                })?;
                node(5, [args, self.expr(body)?])
            }
            E::Block(stmts, tail) => {
                node(6, [list(stmts, |s| self.statement(s))?, self.expr(tail)?])
            }
            E::If(p, a, b) => node(7, [self.expr(p)?, self.expr(a)?, self.expr(b)?]),
            E::Match(e, arms) => node(8, [self.expr(e)?, list(arms, |a| self.arm(a))?]),
            E::Tuple(es) => node(9, [list(es, |e| self.expr(e))?]),
            E::List(es) => node(10, [list(es, |e| self.expr(e))?]),
            E::Record(fields) => node(
                11,
                [list(fields, |(label, e)| {
                    Some(Value::Array(vec![label.as_str().into(), self.expr(e)?]))
                })?],
            ),
            E::Binary(op, a, b) => node(12, [operator(*op), self.expr(a)?, self.expr(b)?]),
            E::Not(e) => node(13, [self.expr(e)?]),
            E::Task(e) => node(14, [self.expr(e)?]),
            E::Await(e) => node(15, [self.expr(e)?]),
            E::Ignore(e) => node(16, [self.expr(e)?]),
            E::Field(e, f) if f.slot.is_none() => {
                node(17, [self.expr(e)?, f.label.as_str().into()])
            }
            E::Generate {
                body,
                strict,
                sync,
                limit,
            } => node(
                18,
                [
                    self.expr(body)?,
                    (*strict).into(),
                    (*sync).into(),
                    limit
                        .as_deref()
                        .map_or(Some(Value::Null), |e| self.expr(e))?,
                ],
            ),
            E::Yield(e) => node(19, [self.expr(e)?]),
            _ => return None,
        })
    }
}

fn operator(op: BinOp) -> Value {
    if let BinOp::Arith(_, num) = op {
        Value::Array(vec![op.symbol().into(), num.lang().name().into()])
    } else {
        op.symbol().into()
    }
}

fn literal(lit: &Lit) -> Option<Value> {
    Some(match lit {
        Lit::Int(n) => node(0, [(*n).into()]),
        Lit::Int8(n) => node(1, [(*n).into()]),
        Lit::Int16(n) => node(2, [(*n).into()]),
        Lit::Int64(n) => node(3, [(*n).into()]),
        Lit::UInt8(n) => node(4, [(*n).into()]),
        Lit::UInt16(n) => node(5, [(*n).into()]),
        Lit::UInt32(n) => node(6, [(*n).into()]),
        Lit::UInt64(n) => node(7, [(*n).into()]),
        Lit::Float(n) => node(
            8,
            [Value::Bytes(
                if n.is_nan() { f64::NAN } else { *n }.to_be_bytes().into(),
            )],
        ),
        Lit::Float32(n) => node(
            9,
            [Value::Bytes(
                if n.is_nan() { f32::NAN } else { *n }.to_be_bytes().into(),
            )],
        ),
        Lit::String(s) => node(10, [s.as_str().into()]),
        Lit::Bool(b) => node(11, [(*b).into()]),
        Lit::Unit => node(12, []),
        Lit::BigInt(_) => return None,
    })
}
