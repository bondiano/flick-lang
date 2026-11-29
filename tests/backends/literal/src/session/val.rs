//! Runtime values, pattern matching, equality, and wire-value encoding for the
//! `test/literal` REPL session evaluator.

use std::collections::BTreeMap;

use flick_backend::session::protocol::{TypeDescriptor, WireValue};
use flick_ir::{Expr, Lit, Pat};

/// Runtime value in the literal session interpreter.
#[derive(Debug, Clone)]
pub enum Val {
    Unit,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Tuple(Vec<Val>),
    List(Vec<Val>),
    Record(Vec<(String, Val)>),
    Con {
        name: String,
        fields: Vec<Val>,
    },
    ConBuilder {
        name: String,
        arity: usize,
        collected: Vec<Val>,
    },
    Closure {
        module: String,
        params: Vec<Pat>,
        body: Box<Expr>,
        env: BTreeMap<String, Val>,
    },
    Task {
        module: String,
        body: Box<Expr>,
        env: BTreeMap<String, Val>,
    },
    Builtin(BuiltinFn),
    UnhandledEffect {
        effect: String,
        op: String,
    },
}

#[derive(Debug, Clone, Copy)]
pub enum BuiltinFn {
    Fail,
    StdoutLine,
    ScopeRun,
    ScopeAddFinalizer,
    ScopeDefer,
}

impl Val {
    pub fn to_wire(&self, expected: Option<&TypeDescriptor>) -> WireValue {
        if let Some(desc) = expected
            && let Some(opaque) = &desc.opaque_name
        {
            return WireValue::Opaque {
                type_name: opaque.clone(),
            };
        }
        match self {
            Self::Unit => WireValue::Unit,
            Self::Bool(b) => WireValue::Bool { value: *b },
            Self::Int(n) => WireValue::Number {
                text: n.to_string(),
            },
            Self::Float(f) => WireValue::Number {
                text: f.to_string(),
            },
            Self::Str(s) => WireValue::String { value: s.clone() },
            Self::Tuple(items) => WireValue::Tuple {
                items: items.iter().map(|v| v.to_wire(None)).collect(),
            },
            Self::List(items) => WireValue::List {
                items: items.iter().map(|v| v.to_wire(None)).collect(),
                truncated: 0,
            },
            Self::Record(fields) => WireValue::Record {
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), v.to_wire(None)))
                    .collect(),
                truncated: 0,
            },
            Self::Con { name, fields } => WireValue::Constructor {
                name: name.clone(),
                fields: fields.iter().map(|v| v.to_wire(None)).collect(),
            },
            Self::ConBuilder { .. }
            | Self::Closure { .. }
            | Self::Builtin(_)
            | Self::UnhandledEffect { .. } => WireValue::Function,
            Self::Task { .. } => WireValue::Task,
        }
    }

    pub fn render_error(&self) -> String {
        match self {
            Self::Unit => "()".to_owned(),
            Self::Bool(b) => b.to_string(),
            Self::Int(n) => n.to_string(),
            Self::Float(f) => f.to_string(),
            Self::Str(s) => format!("{s:?}"),
            Self::Con { name, fields } if fields.is_empty() => name.clone(),
            Self::Con { name, fields } => {
                let args: Vec<String> = fields.iter().map(Self::render_error).collect();
                format!("{name} {}", args.join(" "))
            }
            other => format!("{other:?}"),
        }
    }
}

pub fn eval_lit(lit: &Lit) -> Val {
    match lit {
        Lit::Unit => Val::Unit,
        Lit::Bool(b) => Val::Bool(*b),
        Lit::Int(n) => Val::Int(i64::from(*n)),
        Lit::Int8(n) => Val::Int(i64::from(*n)),
        Lit::Int16(n) => Val::Int(i64::from(*n)),
        Lit::Int64(n) => Val::Int(*n),
        Lit::UInt8(n) => Val::Int(i64::from(*n)),
        Lit::UInt16(n) => Val::Int(i64::from(*n)),
        Lit::UInt32(n) => Val::Int(i64::from(*n)),
        Lit::UInt64(n) => Val::Int(i64::try_from(*n).unwrap_or(i64::MAX)),
        Lit::Float(f) => Val::Float(*f),
        Lit::Float32(f) => Val::Float(f64::from(*f)),
        Lit::BigInt(s) => Val::Int(s.parse().unwrap_or(0)),
        Lit::String(s) => Val::Str(s.clone()),
    }
}

pub fn match_pat(pat: &Pat, val: &Val, env: &mut BTreeMap<String, Val>) -> bool {
    match (pat, val) {
        (Pat::Wild, _) => true,
        (Pat::Bind(name), v) => {
            env.insert(name.clone(), v.clone());
            true
        }
        (Pat::Lit(lit), v) => vals_equal(&eval_lit(lit), v),
        (Pat::Tuple(ps), Val::Tuple(vs)) if ps.len() == vs.len() => {
            ps.iter().zip(vs).all(|(p, v)| match_pat(p, v, env))
        }
        (Pat::Record(pfields), Val::Record(vfields)) => pfields.iter().all(|(k, p)| {
            vfields
                .iter()
                .find(|(vk, _)| vk == k)
                .is_some_and(|(_, v)| match_pat(p, v, env))
        }),
        (Pat::Con(con, ps), Val::Con { name, fields })
            if con.name == *name && ps.len() == fields.len() =>
        {
            ps.iter().zip(fields).all(|(p, v)| match_pat(p, v, env))
        }
        (Pat::Or(alts), v) => alts.iter().any(|p| match_pat(p, v, env)),
        _ => false,
    }
}

pub fn vals_equal(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::Unit, Val::Unit) => true,
        (Val::Bool(x), Val::Bool(y)) => x == y,
        (Val::Int(x), Val::Int(y)) => x == y,
        (Val::Float(x), Val::Float(y)) => x.to_bits() == y.to_bits() || (x.is_nan() && y.is_nan()),
        (Val::Str(x), Val::Str(y)) => x == y,
        (Val::Tuple(xs), Val::Tuple(ys)) | (Val::List(xs), Val::List(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| vals_equal(x, y))
        }
        (
            Val::Con {
                name: nx,
                fields: fx,
            },
            Val::Con {
                name: ny,
                fields: fy,
            },
        ) => nx == ny && fx.len() == fy.len() && fx.iter().zip(fy).all(|(x, y)| vals_equal(x, y)),
        _ => false,
    }
}
