//! Built-in scalar `Eq`/`Ord`/`Hash`/`Show`/`Display` instance method and `Ord`
//! operator lowering directly to typed Go operations.

use flick_ir::{Arith, BinOp, Dict, Expr, ExprKind, Lang, Lit, Num, Stage};
use flick_pretty::docvec;

use super::Gen;
use super::arith::{Native, arith_name, is_ascii_string_lit};
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, call};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ScalarMethod {
    Eq(Native),
    Compare(Native),
    OrdCmp(Native, &'static str),
    Hash(Native),
    Show(Native),
    Display(Native),
}

impl ScalarMethod {
    pub(super) fn arity(self) -> usize {
        match self {
            ScalarMethod::Eq(_) | ScalarMethod::Compare(_) | ScalarMethod::OrdCmp(_, _) => 2,
            ScalarMethod::Hash(_) | ScalarMethod::Show(_) | ScalarMethod::Display(_) => 1,
        }
    }

    pub(super) fn result(self) -> GoType {
        match self {
            ScalarMethod::Eq(_) | ScalarMethod::OrdCmp(_, _) => GoType::Scalar(Native::Bool),
            ScalarMethod::Compare(_) => GoType::Ordering,
            ScalarMethod::Hash(_) => GoType::Scalar(Native::Int),
            ScalarMethod::Show(_) | ScalarMethod::Display(_) => GoType::Scalar(Native::String),
        }
    }

    pub(super) fn scalar(self) -> Native {
        match self {
            ScalarMethod::Eq(n)
            | ScalarMethod::Compare(n)
            | ScalarMethod::OrdCmp(n, _)
            | ScalarMethod::Hash(n)
            | ScalarMethod::Show(n)
            | ScalarMethod::Display(n) => n,
        }
    }
}

pub(super) fn scalar_instance_head<'d>(
    dict: &'d Dict,
    lang: &flick_backend_support::Known<'_>,
) -> Option<(&'d str, Native)> {
    let instances_mod = lang.get(Lang::Instances)?.0;
    let (class, suffix) = match dict {
        Dict::Instance { module, name, args } if module == instances_mod && args.is_empty() => {
            name.split_once(' ')?
        }
        Dict::Super { dict: inner, class } => {
            let (_, scalar) = scalar_instance_head(inner, lang)?;
            let short = class.rsplit('.').next().unwrap_or(class);
            return Some((short, scalar));
        }
        _ => return None,
    };
    let scalar = [
        (Native::Int, Lang::Int),
        (Native::Float, Lang::Float),
        (Native::Bool, Lang::Bool),
        (Native::String, Lang::String),
        (Native::Int8, Lang::Int8),
        (Native::Int16, Lang::Int16),
        (Native::Int64, Lang::Int64),
        (Native::UInt8, Lang::UInt8),
        (Native::UInt16, Lang::UInt16),
        (Native::UInt32, Lang::UInt32),
        (Native::UInt64, Lang::UInt64),
        (Native::Float32, Lang::Float32),
        (Native::BigInt, Lang::BigInt),
    ]
    .into_iter()
    .find(|(_, role)| lang.get(*role).is_some_and(|(_, n)| n == suffix))?
    .0;
    Some((class, scalar))
}

pub(crate) fn is_scalar_method_head(head: &Expr, lang: &flick_backend_support::Known<'_>) -> bool {
    resolve_scalar_method_head(head, lang).is_some()
}

pub(super) fn resolve_scalar_method_head(
    head: &Expr,
    lang: &flick_backend_support::Known<'_>,
) -> Option<ScalarMethod> {
    match &head.kind {
        ExprKind::Method { dict, name, .. } => {
            let (class, scalar) = scalar_instance_head(dict, lang)?;
            if lang.get(Lang::Eq).is_some_and(|(_, c)| c == class) && name == "eq" {
                Some(ScalarMethod::Eq(scalar))
            } else if lang.get(Lang::Ord).is_some_and(|(_, c)| c == class) && name == "compare" {
                Some(ScalarMethod::Compare(scalar))
            } else if lang.get(Lang::Hash).is_some_and(|(_, c)| c == class) && name == "hash" {
                Some(ScalarMethod::Hash(scalar))
            } else if lang.get(Lang::Show).is_some_and(|(_, c)| c == class)
                && lang.get(Lang::ShowMethod).is_some_and(|(_, m)| m == name)
            {
                Some(ScalarMethod::Show(scalar))
            } else if class == "Display"
                && lang
                    .get(Lang::DisplayMethod)
                    .is_some_and(|(_, m)| m == name)
            {
                Some(ScalarMethod::Display(scalar))
            } else {
                None
            }
        }
        ExprKind::Dicts(inner, dicts) if dicts.len() == 1 => {
            let ExprKind::Global { module, name, .. } = &inner.kind else {
                return None;
            };
            let op = if lang.is(Lang::OrdLt, module, name) {
                "<"
            } else if lang.is(Lang::OrdLe, module, name) {
                "<="
            } else if lang.is(Lang::OrdGt, module, name) {
                ">"
            } else if lang.is(Lang::OrdGe, module, name) {
                ">="
            } else {
                return None;
            };
            let (class, scalar) = scalar_instance_head(&dicts[0], lang)?;
            lang.get(Lang::Ord)
                .is_some_and(|(_, c)| c == class)
                .then_some(ScalarMethod::OrdCmp(scalar, op))
        }
        _ => None,
    }
}

impl<'a> Gen<'a> {
    pub(super) fn scalar_method_head(&self, head: &Expr) -> Option<ScalarMethod> {
        resolve_scalar_method_head(head, self.input.lang)
    }

    pub(super) fn dispatch_scalar_method(
        &self,
        method: ScalarMethod,
        all: &[Code<'a>],
        exprs: &[&Expr],
        result_expr: Option<&Expr>,
    ) -> Typed<'a> {
        if let ScalarMethod::OrdCmp(Native::String, op) = method {
            let piped_arg = result_expr.and_then(|e| match &e.kind {
                ExprKind::App {
                    arg,
                    arg_first: true,
                    ..
                } => Some(arg.as_ref()),
                _ => None,
            });
            if exprs
                .iter()
                .copied()
                .chain(piped_arg)
                .take(2)
                .any(is_ascii_string_lit)
            {
                let a = self.a;
                return Typed {
                    code: docvec![a, "(", all[0].doc, " ", op, " ", all[1].doc, ")"].into(),
                    ty: Some(method.result()),
                };
            }
        }
        self.scalar_method_call(method, all)
    }

    pub(super) fn scalar_method_call(&self, method: ScalarMethod, all: &[Code<'a>]) -> Typed<'a> {
        let a = self.a;
        let code = match method {
            ScalarMethod::Eq(Native::Float) => {
                Code::call(call(a, "flickrt.EqFloat", [all[0].doc, all[1].doc]))
            }
            ScalarMethod::Eq(Native::Float32) => {
                Code::call(call(a, "flickrt.EqFloat32", [all[0].doc, all[1].doc]))
            }
            ScalarMethod::Eq(Native::BigInt) => {
                Code::call(call(a, "flickrt.EqBigInt", [all[0].doc, all[1].doc]))
            }
            ScalarMethod::Eq(_) => docvec![a, "(", all[0].doc, " == ", all[1].doc, ")"].into(),
            ScalarMethod::Compare(n) => Code::call(call(
                a,
                docvec![a, "flickrt.Ord", n.name()],
                [all[0].doc, all[1].doc],
            )),
            ScalarMethod::OrdCmp(
                n @ (Native::Float
                | Native::Float32
                | Native::String
                | Native::Bool
                | Native::BigInt),
                op,
            ) => {
                let c = call(
                    a,
                    docvec![a, "flickrt.Ord", n.name()],
                    [all[0].doc, all[1].doc],
                );
                docvec![a, "(", c, " ", op, " 0)"].into()
            }
            ScalarMethod::OrdCmp(_, op) => {
                docvec![a, "(", all[0].doc, " ", op, " ", all[1].doc, ")"].into()
            }
            ScalarMethod::Hash(n) => {
                Code::call(call(a, docvec![a, "flickrt.Hash", n.name()], [all[0].doc]))
            }
            ScalarMethod::Display(Native::String) => all[0],
            ScalarMethod::Show(n) | ScalarMethod::Display(n) => {
                Code::call(call(a, docvec![a, "flickrt.Show", n.name()], [all[0].doc]))
            }
        };
        Typed {
            code,
            ty: Some(method.result()),
        }
    }

    pub(super) fn arith_binary(
        &mut self,
        arith: Arith,
        num: Num,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Typed<'a> {
        if num == Num::BigInt {
            return self.bigint_binary(arith, lhs, rhs);
        }
        // single-use lets inlined into one expression nest operators on the
        // left as deep as the chain is long: they compile innermost first with
        // a stack of their own, in the order and under the spans recursion would
        let mut spine = vec![(self.conv.span, arith, lhs, rhs)];
        let mut first = lhs;
        while let ExprKind::Binary(BinOp::Arith(inner, m), l, r) = &first.kind
            && *m == num
        {
            spine.push((Some(first.span), *inner, l.as_ref(), r.as_ref()));
            first = l;
        }
        let gt = GoType::Scalar(Native::of_num(num));
        let mut l = self.eval(first, Want::Exact(&gt));
        while let Some((span, arith, lhs, rhs)) = spine.pop() {
            self.conv.span = span;
            l = self.arith_operator(arith, num, lhs, rhs, l);
        }
        l
    }

    /// The operator `lhs arith rhs`, with `lhs` compiled to `l`.
    fn arith_operator(
        &mut self,
        arith: Arith,
        num: Num,
        lhs: &Expr,
        rhs: &Expr,
        l: Typed<'a>,
    ) -> Typed<'a> {
        let a = self.a;
        let n = Native::of_num(num);
        if matches!(arith, Arith::Div | Arith::Rem)
            && let Some(divisor) = const_safe_int_divisor(num, rhs)
        {
            let go_op = if arith == Arith::Div { " / " } else { " % " };
            return Typed {
                code: docvec![
                    a,
                    "(",
                    l.code.doc,
                    go_op,
                    a.text(a.alloc_str(&divisor)),
                    ")"
                ]
                .into(),
                ty: Some(GoType::Scalar(n)),
            };
        }
        // through the runtime's functions, so that operands Go knows
        // are constants are not folded with Go's rules
        let gt = Some(GoType::Scalar(n));
        let go = self.ordered_typed(Some(l), &[lhs, rhs], &[gt.clone(), gt]);
        let f = docvec![a, "flickrt.", arith_name(arith), n.name()];
        Typed {
            code: call(a, f, [go[0].code.doc, go[1].code.doc]).into(),
            ty: Some(GoType::Scalar(n)),
        }
    }

    /// Returns the `Int` argument when `e` is a pure `show x` or `Int.to_string x`
    /// call on an unboxed `Int`, enabling single-allocation `ConcatStringInt`.
    pub(super) fn show_int_arg<'e>(&self, e: &'e Expr) -> Option<&'e Expr> {
        let ExprKind::App {
            func,
            arg,
            stage: Stage::Pure,
            arg_first: false,
        } = &e.kind
        else {
            return None;
        };
        if self.predict_go_type(arg, &[]) != Some(GoType::Scalar(Native::Int)) {
            return None;
        }
        if resolve_scalar_method_head(func, self.input.lang)
            == Some(ScalarMethod::Show(Native::Int))
        {
            return Some(arg.as_ref());
        }
        if let ExprKind::Global { module, name, .. } = &func.kind
            && module == "Int"
            && name == "to_string"
            && self.input.own_module("Int").is_none()
        {
            return Some(arg.as_ref());
        }
        None
    }
}

/// Returns the typed Go divisor literal (`int32(c)`, `uint64(c)`, etc.) when
/// `rhs` is a constant integer literal safe for native Go `/` and `%`: non-zero
/// for all integer widths, and not `-1` for signed integer widths (preserving
/// `MinInt / -1` wrapping semantics and avoiding Go constant-overflow errors).
fn const_safe_int_divisor(num: Num, rhs: &Expr) -> Option<String> {
    let (neg, lit) = match &rhs.kind {
        ExprKind::Lit(l) => (false, l),
        ExprKind::Neg(n, inner) if *n == num => match &inner.kind {
            ExprKind::Lit(l) => (true, l),
            _ => return None,
        },
        _ => return None,
    };
    match (num, lit) {
        (Num::Int, Lit::Int(v)) => {
            let c = if neg { v.wrapping_neg() } else { *v };
            (c != 0 && c != -1).then(|| format!("int32({c})"))
        }
        (Num::Int8, Lit::Int8(v)) => {
            let c = if neg { v.wrapping_neg() } else { *v };
            (c != 0 && c != -1).then(|| format!("int8({c})"))
        }
        (Num::Int16, Lit::Int16(v)) => {
            let c = if neg { v.wrapping_neg() } else { *v };
            (c != 0 && c != -1).then(|| format!("int16({c})"))
        }
        (Num::Int64, Lit::Int64(v)) => {
            let c = if neg { v.wrapping_neg() } else { *v };
            (c != 0 && c != -1).then(|| format!("int64({c})"))
        }
        (Num::UInt8, Lit::UInt8(v)) if !neg => (*v != 0).then(|| format!("uint8({v})")),
        (Num::UInt16, Lit::UInt16(v)) if !neg => (*v != 0).then(|| format!("uint16({v})")),
        (Num::UInt32, Lit::UInt32(v)) if !neg => (*v != 0).then(|| format!("uint32({v})")),
        (Num::UInt64, Lit::UInt64(v)) if !neg => (*v != 0).then(|| format!("uint64({v})")),
        _ => None,
    }
}
