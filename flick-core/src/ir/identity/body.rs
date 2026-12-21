mod pat;
mod storage;
mod types;

pub(in crate::ir::identity) use pat::collect_pat_binders;

use std::collections::{BTreeMap, BTreeSet};
use std::iter;

use flick_ir::{BinOp, Dict, Expr, ExprKind, Lit, Param, Pat, RecordField, Stage, TypeRef};
use fln_literals::bigint_to_decimal;

use super::cbor::CborValue;
use super::{BodyHash, CanonicalBody, ValueId, frame};

/// Arrays have a fixed variant tag and positional fields. No maps, Rust enum
/// discriminants, native-width integers, or interner indices enter the wire.
fn node<const N: usize>(tag: u8, fields: [CborValue; N]) -> CborValue {
    CborValue::Array(iter::once(CborValue::from(tag)).chain(fields).collect())
}

fn list<T>(items: &[T], f: impl FnMut(&T) -> Option<CborValue>) -> Option<CborValue> {
    items
        .iter()
        .map(f)
        .collect::<Option<_>>()
        .map(CborValue::Array)
}

fn count(len: usize) -> Option<CborValue> {
    Some(CborValue::Unsigned(u64::try_from(len).ok()?))
}

fn stage(stage: Stage) -> CborValue {
    match stage {
        Stage::Pure => CborValue::Unsigned(0),
        Stage::Sync => CborValue::Unsigned(1),
        Stage::Runtime => CborValue::Unsigned(2),
    }
}

fn position(names: &[String], name: &str) -> Option<CborValue> {
    let index = names.iter().rev().position(|bound| bound == name)?;
    count(index)
}

fn position_scoped(names: &[(String, u64)], name: &str) -> Option<(u64, u64)> {
    let (index, (_, seq)) = names
        .iter()
        .rev()
        .enumerate()
        .find(|(_, (bound, _))| bound == name)?;
    Some((u64::try_from(index).ok()?, *seq))
}

pub(super) struct Encoder<'a> {
    origins: &'a BTreeMap<String, String>,
    /// Value local binders (`0` = innermost).
    locals: Vec<String>,
    /// Type variable binders (`0` = innermost), paired with lexical binding sequence.
    type_vars: Vec<(String, u64)>,
    /// Given class-dictionary binders (`0` = innermost) from `Abstract` and `Stmt::Fun`.
    givens: Vec<String>,
    /// Lexical control-loop labels (`0` = innermost) from `ControlLoop`.
    loop_labels: Vec<String>,
    /// Local storage region binders (`0` = innermost) from `Region`, `RegionParam`, and `Borrow`.
    regions: Vec<(String, u64)>,
    /// Existential module binders (`0` = innermost) from `IrType::Exists`.
    existentials: Vec<String>,
    /// Monotonic local sequence to disambiguate shadowing between `type_vars` and `regions`.
    next_seq: u64,
    pub(super) references: BTreeSet<ValueId>,
    pub(super) instance_references: BTreeSet<ValueId>,
}

impl<'a> Encoder<'a> {
    pub(super) fn new(origins: &'a BTreeMap<String, String>, params: &'a [String]) -> Self {
        let mut encoder = Self {
            origins,
            locals: Vec::new(),
            type_vars: Vec::with_capacity(params.len()),
            givens: Vec::new(),
            loop_labels: Vec::new(),
            regions: Vec::new(),
            existentials: Vec::new(),
            next_seq: 0,
            references: BTreeSet::new(),
            instance_references: BTreeSet::new(),
        };
        for param in params {
            let seq = encoder.fresh_seq();
            encoder.type_vars.push((param.clone(), seq));
        }
        encoder
    }

    fn fresh_seq(&mut self) -> u64 {
        let seq = self.next_seq;
        self.next_seq += 1;
        seq
    }

    fn with_locals<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let depth = self.locals.len();
        let out = f(self);
        self.locals.truncate(depth);
        out
    }

    fn with_type_vars<T>(
        &mut self,
        vars: &[String],
        f: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        let depth = self.type_vars.len();
        for var in vars {
            let seq = self.fresh_seq();
            self.type_vars.push((var.clone(), seq));
        }
        let out = f(self);
        self.type_vars.truncate(depth);
        out
    }

    fn with_givens<T>(
        &mut self,
        dicts: &[String],
        f: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        let depth = self.givens.len();
        self.givens.extend(dicts.iter().cloned());
        let out = f(self);
        self.givens.truncate(depth);
        out
    }

    fn with_loop_label<T>(
        &mut self,
        label: &str,
        f: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        let depth = self.loop_labels.len();
        self.loop_labels.push(label.to_owned());
        let out = f(self);
        self.loop_labels.truncate(depth);
        out
    }

    fn with_region<T>(
        &mut self,
        region: &str,
        seq: u64,
        f: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        let depth = self.regions.len();
        self.regions.push((region.to_owned(), seq));
        let out = f(self);
        self.regions.truncate(depth);
        out
    }

    fn with_existential<T>(
        &mut self,
        binder: &str,
        f: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        let depth = self.existentials.len();
        self.existentials.push(binder.to_owned());
        let out = f(self);
        self.existentials.truncate(depth);
        out
    }

    fn symbol(&self, module: &str, name: &str) -> Option<CborValue> {
        let origin = self.origins.get(module)?;
        Some(CborValue::Array(vec![
            origin.as_str().into(),
            module.into(),
            name.into(),
        ]))
    }

    fn service_symbol(&self, key: &str) -> Option<CborValue> {
        let (module, name) = key.rsplit_once('.')?;
        self.symbol(module, name)
    }

    fn named_exprs(&mut self, fields: &[(String, Expr)]) -> Option<CborValue> {
        list(fields, |(label, e)| {
            Some(CborValue::Array(vec![label.as_str().into(), self.expr(e)?]))
        })
    }

    pub(super) fn expr(&mut self, expr: &Expr) -> Option<CborValue> {
        self.with_locals(|this| {
            let ty = this.optional_type(expr.ty.as_ref())?;
            let kind = this.kind(&expr.kind)?;
            Some(CborValue::Array(vec![ty, kind]))
        })
    }

    fn field_expr(&mut self, receiver: &Expr, field: &RecordField) -> Option<CborValue> {
        let receiver = self.expr(receiver)?;
        match field.slot {
            None => Some(node(17, [receiver, field.label.as_str().into()])),
            Some(slot) => Some(node(
                34,
                [receiver, field.label.as_str().into(), count(slot)?],
            )),
        }
    }

    fn each_expr(
        &mut self,
        stop: Option<&Expr>,
        pat: &Pat,
        binder_types: &[(String, TypeRef)],
        source: &Expr,
        body: &Expr,
    ) -> Option<CborValue> {
        let stop = stop.map_or(Some(CborValue::Null), |e| self.expr(e))?;
        let source = self.expr(source)?;
        let pat = self.pattern(pat)?;
        let bindings = self.bindings(binder_types)?;
        let body = self.expr(body)?;
        Some(node(25, [stop, source, pat, bindings, body]))
    }

    fn control_loop_expr(
        &mut self,
        id: &str,
        condition: Option<&Expr>,
        body: &Expr,
        iterable: bool,
    ) -> Option<CborValue> {
        self.with_loop_label(id, |this| {
            let cond = condition.map_or(Some(CborValue::Null), |e| this.expr(e))?;
            let body = this.expr(body)?;
            Some(node(27, [cond, body, iterable.into()]))
        })
    }

    fn lambda_expr(&mut self, params: &[Param], body: &Expr) -> Option<CborValue> {
        let args = list(params, |p| {
            Some(CborValue::Array(vec![
                self.pattern(&p.pat)?,
                stage(p.stage),
                self.optional_type(p.ty.as_ref())?,
                self.bindings(&p.binder_types)?,
            ]))
        })?;
        Some(node(5, [args, self.expr(body)?]))
    }

    fn global_expr(
        &mut self,
        module: &str,
        name: &str,
        type_args: &[TypeRef],
    ) -> Option<CborValue> {
        let id = ValueId::new(self.origins, module, name)?;
        let symbol = id.wire();
        self.references.insert(id);
        Some(node(3, [symbol, list(type_args, |t| self.ty(t))?]))
    }

    fn app_expr(
        &mut self,
        func: &Expr,
        arg: &Expr,
        s: Stage,
        arg_first: bool,
    ) -> Option<CborValue> {
        Some(node(
            4,
            [
                self.expr(func)?,
                self.expr(arg)?,
                stage(s),
                arg_first.into(),
            ],
        ))
    }

    fn generate_expr(
        &mut self,
        body: &Expr,
        strict: bool,
        sync: bool,
        limit: Option<&Expr>,
    ) -> Option<CborValue> {
        let limit = limit.map_or(Some(CborValue::Null), |e| self.expr(e))?;
        Some(node(
            18,
            [self.expr(body)?, strict.into(), sync.into(), limit],
        ))
    }

    fn method_expr(&mut self, dict: &Dict, name: &str, type_args: &[TypeRef]) -> Option<CborValue> {
        Some(node(
            20,
            [
                self.dict(dict)?,
                name.into(),
                list(type_args, |t| self.ty(t))?,
            ],
        ))
    }

    fn perform_expr(&self, effect: &str, op: &str, stages: &[Stage]) -> Option<CborValue> {
        Some(node(
            22,
            [
                self.service_symbol(effect)?,
                op.into(),
                list(stages, |s| Some(stage(*s)))?,
            ],
        ))
    }

    fn loop_exit_expr(&mut self, id: &str, value: Option<&Expr>) -> Option<CborValue> {
        let target = position(&self.loop_labels, id)?;
        let value = value.map_or(Some(CborValue::Null), |e| self.expr(e))?;
        Some(node(28, [target, value]))
    }

    fn kind(&mut self, kind: &ExprKind) -> Option<CborValue> {
        use ExprKind as E;
        Some(match kind {
            E::Lit(lit) => node(0, [literal(lit)?]),
            E::Local(name) => node(1, [position(&self.locals, name)?]),
            E::Var(name) => node(2, [position(&self.locals, name)?]),
            E::Global {
                module,
                name,
                type_args,
            } => self.global_expr(module, name, type_args)?,
            E::App {
                func,
                arg,
                stage: s,
                arg_first,
            } => self.app_expr(func, arg, *s, *arg_first)?,
            E::Lambda { params, body } => self.lambda_expr(params, body)?,
            E::Block(stmts, tail) => {
                node(6, [list(stmts, |s| self.statement(s))?, self.expr(tail)?])
            }
            E::If(p, a, b) => node(7, [self.expr(p)?, self.expr(a)?, self.expr(b)?]),
            E::Match(e, arms) => node(8, [self.expr(e)?, list(arms, |a| self.arm(a))?]),
            E::Tuple(es) => node(9, [list(es, |e| self.expr(e))?]),
            E::List(es) => node(10, [list(es, |e| self.expr(e))?]),
            E::Record(fields) => node(11, [self.named_exprs(fields)?]),
            E::Binary(op, a, b) => node(12, [operator(*op), self.expr(a)?, self.expr(b)?]),
            E::Not(e) => node(13, [self.expr(e)?]),
            E::Task(e) => node(14, [self.expr(e)?]),
            E::Await(e) => node(15, [self.expr(e)?]),
            E::Ignore(e) => node(16, [self.expr(e)?]),
            E::Field(e, f) => self.field_expr(e, f)?,
            E::Generate {
                body,
                strict,
                sync,
                limit,
            } => self.generate_expr(body, *strict, *sync, limit.as_deref())?,
            E::Yield(e) => node(19, [self.expr(e)?]),
            E::Method {
                dict,
                name,
                type_args,
            } => self.method_expr(dict, name, type_args)?,
            E::Con(ctor) => node(21, [self.constructor(ctor)?]),
            E::Perform { effect, op, stages } => self.perform_expr(effect, op, stages)?,
            E::ServiceTag(key) => node(23, [self.service_symbol(key)?]),
            E::Label(label) => node(24, [label.as_str().into()]),
            E::Each {
                stop,
                pat,
                binder_types,
                source,
                body,
            } => self.each_expr(stop.as_deref(), pat, binder_types, source, body)?,
            E::Loop { condition, body } => node(26, [self.expr(condition)?, self.expr(body)?]),
            E::ControlLoop {
                id,
                condition,
                body,
                iterable,
            } => self.control_loop_expr(id, condition.as_deref(), body, *iterable)?,
            E::LoopExit { id, value } => self.loop_exit_expr(id, value.as_deref())?,
            E::Dicts(inner, dicts) => node(29, [self.expr(inner)?, list(dicts, |d| self.dict(d))?]),
            E::Abstract(dicts, inner) => {
                let body = self.with_givens(dicts, |this| this.expr(inner))?;
                node(30, [count(dicts.len())?, body])
            }
            E::Dictionary(fields) => node(31, [self.named_exprs(fields)?]),
            E::Update(base, fields) => node(32, [self.expr(base)?, self.named_exprs(fields)?]),
            E::RecordOverlay(left, right) => node(33, [self.expr(left)?, self.expr(right)?]),
            E::Unwrap(e) => node(35, [self.expr(e)?]),
            E::Neg(num, e) => node(36, [num.lang().name().into(), self.expr(e)?]),
            E::Within(owner, inner) => {
                node(37, [position(&self.locals, owner)?, self.expr(inner)?])
            }
            E::ReadOwnerEvidence => node(38, []),
            E::WithOwnerEvidence(owner, invocation) => {
                node(39, [self.expr(owner)?, self.expr(invocation)?])
            }
            E::Handle(handler) => self.handler(handler)?,
            E::Lift(inner, value) => node(41, [self.expr(inner)?, types::lift(value)]),
            E::Storage(storage) => self.storage(storage)?,
        })
    }
}

/// Canonicalizes a scoped expression body (a top-level value, instance method,
/// or explicit dictionary slot) under `type_params` and enclosing dictionary
/// parameters `givens`.
///
/// Any unbound `IrType::Var` introduced without an explicit IR binder (GADT
/// existentials, rank-2 callback skolems, polymorphic constructor/global type
/// metadata, or compiler-synthesized `$default_` class methods) is appended in
/// canonical first-appearance order, keeping alpha-invariance without changing
/// hashes of bodies that bind no extra type parameters.
pub(in crate::ir::identity) fn canonical_scoped_body(
    type_params: &[String],
    givens: &[String],
    ty: Option<&TypeRef>,
    body: &Expr,
    origins: &BTreeMap<String, String>,
) -> Option<CanonicalBody> {
    let extra = super::closed::collect_free_type_vars_for_value(ty, body);
    let combined;
    let params = if extra
        .iter()
        .all(|var| type_params.iter().any(|param| param == var))
    {
        type_params
    } else {
        combined = type_params
            .iter()
            .cloned()
            .chain(
                extra
                    .into_iter()
                    .filter(|var| !type_params.iter().any(|param| param == var)),
            )
            .collect::<Vec<_>>();
        &combined
    };
    let mut encoder = Encoder::new(origins, params);
    let scheme = encoder.optional_type(ty)?;
    let expression = if givens.is_empty() {
        encoder.expr(body)?
    } else {
        let inner = encoder.with_givens(givens, |this| this.expr(body))?;
        CborValue::Array(vec![
            CborValue::Null,
            node(30, [count(givens.len())?, inner]),
        ])
    };
    let bytes = frame(
        BodyHash::DOMAIN,
        BodyHash::SCHEMA,
        &CborValue::Array(vec![count(params.len())?, scheme, expression]),
    )?;
    let hash = BodyHash::from_frame(&bytes);
    Some(CanonicalBody {
        bytes,
        hash,
        references: encoder.references,
        instance_references: encoder.instance_references,
    })
}

/// Canonicalizes a declared instance method body under the instance's own
/// `instance_type_params`, appending any method-polymorphic free `IrType::Var`s
/// in canonical first-appearance order.
pub(in crate::ir::identity) fn canonical_instance_method_body(
    instance_type_params: &[String],
    context: &[String],
    body: &Expr,
    origins: &BTreeMap<String, String>,
) -> Option<CanonicalBody> {
    canonical_scoped_body(
        instance_type_params,
        context,
        body.ty.as_ref(),
        body,
        origins,
    )
}

fn operator(op: BinOp) -> CborValue {
    if let BinOp::Arith(_, num) = op {
        CborValue::Array(vec![op.symbol().into(), num.lang().name().into()])
    } else {
        op.symbol().into()
    }
}

fn bigint_literal(raw: &str) -> Option<CborValue> {
    let (negative, unsigned) = match raw.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, raw),
    };
    let decimal = bigint_to_decimal(unsigned)?;
    if negative {
        CborValue::bigint_from_decimal(&format!("-{decimal}")).ok()
    } else {
        CborValue::bigint_from_decimal(&decimal).ok()
    }
}

fn literal(lit: &Lit) -> Option<CborValue> {
    Some(match lit {
        Lit::Int(n) => node(0, [(*n).into()]),
        Lit::Int8(n) => node(1, [(*n).into()]),
        Lit::Int16(n) => node(2, [(*n).into()]),
        Lit::Int64(n) => node(3, [(*n).into()]),
        Lit::UInt8(n) => node(4, [(*n).into()]),
        Lit::UInt16(n) => node(5, [(*n).into()]),
        Lit::UInt32(n) => node(6, [(*n).into()]),
        Lit::UInt64(n) => node(7, [(*n).into()]),
        Lit::Float(n) => CborValue::float64(*n),
        Lit::Float32(n) => CborValue::float32(*n),
        Lit::String(s) => node(10, [s.as_str().into()]),
        Lit::Bool(b) => node(11, [(*b).into()]),
        Lit::Unit => node(12, []),
        Lit::BigInt(raw) => bigint_literal(raw)?,
    })
}
