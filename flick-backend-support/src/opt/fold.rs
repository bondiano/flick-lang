//! Literal expressions evaluated when the program compiles, with the JS
//! semantics of [`consteval`](crate::consteval) bit for bit, branches of
//! constant conditions chosen, and a strict `for` over `[]` made the empty
//! list. A result that is not certain to match JS, or that JS would throw,
//! stays a run-time computation.

use std::fmt::Write as _;

use crate::Known;
use crate::consteval::Op as K;
use crate::consteval::{self, Const};
use crate::ir::{BinOp, Expr, ExprKind, Lit};
use crate::numeric as literal;
use crate::numeric::{self, Arith, Num};
use flick_ir::Dict;
use flick_ir::Lang;

/// Folds `e` itself, its operands already folded; whether it changed.
pub fn fold(e: &mut Expr, lang: &Known<'_>, preserve_types: bool) -> bool {
    let folded = match &e.kind {
        ExprKind::Binary(BinOp::Arith(op, Num::Int), l, r) => int(l, lang)
            .zip(int(r, lang))
            .map(|(l, r)| Const::Number(numeric::int_arith(*op, l, r).into())),
        ExprKind::Binary(op, l, r) => token(*op)
            .zip(constant(l, lang).zip(constant(r, lang)))
            .and_then(|(op, (l, r))| consteval::binary(op, l, r)),
        ExprKind::Neg(Num::Int, inner) => {
            int(inner, lang).map(|x| Const::Number(x.wrapping_neg().into()))
        }
        ExprKind::Neg(
            Num::Int8
            | Num::Int16
            | Num::Int64
            | Num::UInt8
            | Num::UInt16
            | Num::UInt32
            | Num::UInt64
            | Num::Float32,
            inner,
        ) => constant(inner, lang).and_then(|c| consteval::prefix(K::Minus, c)),
        ExprKind::Not(inner) => constant(inner, lang).and_then(|c| consteval::prefix(K::NotKw, c)),
        ExprKind::App { func, arg, .. } => match &func.kind {
            ExprKind::Method {
                dict: Dict::Instance { module, name, args },
                name: method,
                ..
            } if lang.get(Lang::Instances).is_some_and(|(m, _)| m == module)
                && args.is_empty()
                && lang.get(Lang::ShowMethod).is_some_and(|(_, n)| n == method) =>
            {
                constant(arg, lang)
                    .and_then(|c| show(name, c))
                    .map(Const::String)
            }
            ExprKind::Method {
                dict: Dict::Instance { module, name, args },
                name: method,
                ..
            } if lang.get(Lang::Instances).is_some_and(|(m, _)| m == module)
                && args.is_empty()
                && lang
                    .get(Lang::DisplayMethod)
                    .is_some_and(|(_, n)| n == method) =>
            {
                constant(arg, lang)
                    .and_then(|c| display(name, c))
                    .map(Const::String)
            }
            _ => None,
        },
        ExprKind::If(c, t, f) => {
            if let Some(replacement) = fold_if(e, c, t, f, lang, preserve_types) {
                *e = replacement;
                return true;
            }
            None
        }
        // a strict `for` over an empty list literal runs nothing: it is the
        // empty list, which keeps the element type a loop would lose
        ExprKind::Generate {
            strict: true,
            limit: None,
            body,
            ..
        } if matches!(&body.kind, ExprKind::Each { stop: None, source, .. }
            if matches!(&source.kind, ExprKind::List(items) if items.is_empty())) =>
        {
            e.kind = ExprKind::List(Vec::new());
            return true;
        }
        _ => None,
    };
    let num = match &e.kind {
        ExprKind::Binary(BinOp::Arith(_, num), ..) | ExprKind::Neg(num, _) => *num,
        _ => Num::Float,
    };
    match folded.map(|c| expr(&c, num, e, preserve_types)) {
        Some(value) => {
            *e = value;
            true
        }
        None => false,
    }
}

fn fold_if(
    e: &Expr,
    c: &Expr,
    t: &Expr,
    f: &Expr,
    lang: &Known<'_>,
    preserve_types: bool,
) -> Option<Expr> {
    let pick = |src: &Expr| {
        let mut out = src.clone();
        if preserve_types && out.ty.is_none() {
            out.ty.clone_from(&e.ty);
        }
        out
    };
    match constant(c, lang) {
        Some(Const::Bool(true)) => Some(pick(t)),
        Some(Const::Bool(false)) => Some(pick(f)),
        _ => match (&t.kind, &f.kind) {
            (ExprKind::Lit(Lit::Bool(true)), ExprKind::Lit(Lit::Bool(false))) => Some(pick(c)),
            (ExprKind::Lit(Lit::Bool(false)), ExprKind::Lit(Lit::Bool(true))) => Some(
                Expr::with_ty(ExprKind::Not(Box::new(c.clone())), e.span, e.ty.clone()),
            ),
            _ => None,
        },
    }
}

/// `show` of a built-in instance as the runtime `show` spells it.
pub(super) fn show(instance: &str, c: Const) -> Option<String> {
    Some(match (instance, c) {
        ("Show Float", Const::Number(x)) => js_number(x),
        ("Show Float32", Const::Float32(x)) => js_number(f64::from(x)),
        ("Show Int", Const::Number(x)) => format!("{x}"),
        ("Show Int8", Const::Int8(x)) => x.to_string(),
        ("Show Int16", Const::Int16(x)) => x.to_string(),
        ("Show Int64", Const::Int64(x)) => x.to_string(),
        ("Show UInt8", Const::UInt8(x)) => x.to_string(),
        ("Show UInt16", Const::UInt16(x)) => x.to_string(),
        ("Show UInt32", Const::UInt32(x)) => x.to_string(),
        ("Show UInt64", Const::UInt64(x)) => x.to_string(),
        ("Show BigInt", Const::BigInt(x)) => format!("{x}n"),
        ("Show Bool", Const::Bool(b)) => b.to_string(),
        ("Show String", Const::String(s)) => json_string(&s),
        _ => return None,
    })
}

/// `display` of a built-in instance as its runtime method spells it.
pub(super) fn display(instance: &str, c: Const) -> Option<String> {
    match (instance, c) {
        ("Display String", Const::String(s)) => Some(s),
        ("Display Float", c) => show("Show Float", c),
        ("Display Float32", c) => show("Show Float32", c),
        ("Display Int", c) => show("Show Int", c),
        ("Display Int8", c) => show("Show Int8", c),
        ("Display Int16", c) => show("Show Int16", c),
        ("Display Int64", c) => show("Show Int64", c),
        ("Display UInt8", c) => show("Show UInt8", c),
        ("Display UInt16", c) => show("Show UInt16", c),
        ("Display UInt32", c) => show("Show UInt32", c),
        ("Display UInt64", c) => show("Show UInt64", c),
        ("Display Bool", c) => show("Show Bool", c),
        _ => None,
    }
}

/// JS `String(x)`, but `-0` for negative zero like the runtime `show`.
/// Rust's `{:e}` gives the same shortest digits; only the layout differs.
#[allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "at most 17 digits, and each cast follows its range check"
)]
pub fn js_number(x: f64) -> String {
    if x.is_nan() {
        return "NaN".to_owned();
    }
    let sign = if x.is_sign_negative() { "-" } else { "" };
    if x.is_infinite() {
        return format!("{sign}Infinity");
    }
    if x == 0.0 {
        return format!("{sign}0");
    }
    let sci = format!("{:e}", x.abs());
    let (mantissa, exp) = sci.split_once('e').unwrap_or((&sci, "0"));
    let digits = even_tie(x.abs(), mantissa.replace('.', ""), exp);
    let k = digits.len() as i32;
    // the decimal point sits after `n` digits
    let n = exp.parse::<i32>().unwrap_or(0) + 1;
    let body = if k <= n && n <= 21 {
        format!("{digits}{}", "0".repeat((n - k) as usize))
    } else if 0 < n && n <= 21 {
        let (int, frac) = digits.split_at(n as usize);
        format!("{int}.{frac}")
    } else if -6 < n && n <= 0 {
        format!("0.{}{digits}", "0".repeat((-n) as usize))
    } else {
        let (first, rest) = digits.split_at(1);
        let dot = if rest.is_empty() { "" } else { "." };
        let e = n - 1;
        format!(
            "{first}{dot}{rest}e{}{}",
            if e < 0 { "-" } else { "+" },
            e.abs()
        )
    };
    format!("{sign}{body}")
}

/// Rust breaks an exact tie between two shortest spellings upwards, JS
/// towards the even one: `…562.25` is `…562.3` in Rust, `…562.2` in JS.
fn even_tie(x: f64, digits: String, exp: &str) -> String {
    let Some(last) = digits.bytes().last().filter(|d| d % 2 == 1) else {
        return digits;
    };
    let mut lower = digits[..digits.len() - 1].to_owned();
    lower.push(char::from(last - 1));
    // 800 places hold every digit of any f64 exactly
    let exact = format!("{x:.800e}");
    let (exact, exact_exp) = exact.split_once('e').unwrap_or((&exact, ""));
    let exact = exact.replace('.', "");
    let tie = exact_exp == exp && exact.trim_end_matches('0') == format!("{lower}5");
    let reads_back = format!("{}.{}e{exp}", &lower[..1], &lower[1..]).parse() == Ok(x);
    if tie && reads_back { lower } else { digits }
}

/// `JSON.stringify` of a string.
pub fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c < ' ' => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub(super) fn token(op: BinOp) -> Option<K> {
    Some(match op {
        BinOp::Or => K::OrOr,
        BinOp::And => K::AndAnd,
        BinOp::Eq | BinOp::Same => K::EqEq,
        BinOp::NotEq | BinOp::NotSame => K::NotEq,
        BinOp::Lt => K::Lt,
        BinOp::Le => K::Le,
        BinOp::Gt => K::Gt,
        BinOp::Ge => K::Ge,
        BinOp::Concat => K::PlusPlus,
        BinOp::Arith(Arith::Add, _) => K::Plus,
        BinOp::Arith(Arith::Sub, _) => K::Minus,
        BinOp::Arith(Arith::Mul, _) => K::Star,
        BinOp::Arith(Arith::Div, _) => K::Slash,
        BinOp::Arith(Arith::Rem, _) => K::Percent,
        BinOp::Arith(Arith::Pow, _) => K::StarStar,
        BinOp::ListConcat => return None,
    })
}

/// The value of an `Int` constant.
fn int(e: &Expr, lang: &Known<'_>) -> Option<i32> {
    match constant(e, lang)? {
        #[allow(
            clippy::cast_possible_truncation,
            reason = "the value is checked to be an i32"
        )]
        #[allow(clippy::float_cmp, reason = "an i32 is exact in f64")]
        Const::Number(x) if f64::from(x as i32) == x => Some(x as i32),
        _ => None,
    }
}

/// The value of a literal, a negated number literal, or `Float.infinity`
/// and `Float.nan`.
pub fn constant(e: &Expr, lang: &Known<'_>) -> Option<Const> {
    match &e.kind {
        ExprKind::Lit(Lit::Int(n)) => Some(Const::Number((*n).into())),
        ExprKind::Lit(Lit::Int8(n)) => Some(Const::Int8(*n)),
        ExprKind::Lit(Lit::Int16(n)) => Some(Const::Int16(*n)),
        ExprKind::Lit(Lit::Int64(n)) => Some(Const::Int64(*n)),
        ExprKind::Lit(Lit::UInt8(n)) => Some(Const::UInt8(*n)),
        ExprKind::Lit(Lit::UInt16(n)) => Some(Const::UInt16(*n)),
        ExprKind::Lit(Lit::UInt32(n)) => Some(Const::UInt32(*n)),
        ExprKind::Lit(Lit::UInt64(n)) => Some(Const::UInt64(*n)),
        ExprKind::Lit(Lit::Float(x)) => Some(Const::Number(*x)),
        ExprKind::Lit(Lit::Float32(x)) => Some(Const::Float32(*x)),
        ExprKind::Lit(Lit::BigInt(n)) => literal::bigint_digits_value(n).map(Const::BigInt),
        ExprKind::Lit(Lit::String(s)) => Some(Const::String(s.clone())),
        ExprKind::Lit(Lit::Bool(b)) => Some(Const::Bool(*b)),
        ExprKind::Neg(Num::Int, inner) => {
            int(inner, lang).map(|x| Const::Number(x.wrapping_neg().into()))
        }
        ExprKind::Neg(_, inner) => consteval::prefix(K::Minus, constant(inner, lang)?),
        ExprKind::Global { module, name, .. } if lang.is(Lang::FloatInfinity, module, name) => {
            Some(Const::Number(f64::INFINITY))
        }
        ExprKind::Global { module, name, .. } if lang.is(Lang::FloatNan, module, name) => {
            Some(Const::Number(f64::NAN))
        }
        _ => None,
    }
}

/// `c` as a literal at the place of `at`; a number is of type `num`.
fn expr(c: &Const, num: Num, at: &Expr, preserve_types: bool) -> Expr {
    let lit = match c {
        #[allow(
            clippy::cast_possible_truncation,
            reason = "an `Int` result is folded in 32 bits"
        )]
        Const::Number(x) if num == Num::Int => Lit::Int(*x as i32),
        Const::Number(x) => Lit::Float(*x),
        Const::Float32(x) => Lit::Float32(*x),
        Const::Int8(x) => Lit::Int8(*x),
        Const::Int16(x) => Lit::Int16(*x),
        Const::Int64(x) => Lit::Int64(*x),
        Const::UInt8(x) => Lit::UInt8(*x),
        Const::UInt16(x) => Lit::UInt16(*x),
        Const::UInt32(x) => Lit::UInt32(*x),
        Const::UInt64(x) => Lit::UInt64(*x),
        Const::BigInt(x) => Lit::BigInt(x.to_string()),
        Const::String(s) => Lit::String(s.clone()),
        Const::Bool(b) => Lit::Bool(*b),
    };
    let ty = preserve_types.then(|| at.ty.clone()).flatten();
    Expr::with_ty(ExprKind::Lit(lit), at.span, ty)
}
