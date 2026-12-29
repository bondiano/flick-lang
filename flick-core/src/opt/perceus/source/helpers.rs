use flick_ir::memory::ArenaIntrinsic as Arena;
use flick_ir::{Adapter, Dict, Foreign, ForeignMode, Rep, Retention};
use fln_literals::bigint_to_decimal;

use super::{
    Env, Expr, ExprKind, HostPrimitive, Intrinsic, Lit, Local, LowerError, Module, Param, Pat,
    Span, Stage, given, unsupported,
};

/// The constructors with fields that are the only one of their type, in the
/// modules that have a reached item.
pub(super) fn sole_tags(modules: &[&Module], reached: &[Vec<bool>]) -> Vec<String> {
    let mut tags = Vec::new();
    for (module, _) in (modules.iter().zip(reached)).filter(|(_, items)| items.contains(&true)) {
        for decl in &module.types {
            if let [only] = decl.constructors.as_slice()
                && only.rep == Rep::Tagged
                && !(only.fields.is_empty() && only.constraints.is_empty())
            {
                tags.push(format!("{}.{}.{}", module.name, decl.name, only.name));
            }
        }
    }
    tags.sort_unstable();
    tags
}

pub(super) fn foreign_intrinsic(value: &Foreign) -> Option<Intrinsic> {
    use Intrinsic::Host;
    let (from, name) = value.binding.module_export()?;
    match (from, name, value.mode) {
        ("flick:rt", "stdoutLine", ForeignMode::Sync) => Some(Intrinsic::PrintLine),
        ("flick:rt", "stderrLine", ForeignMode::Sync) => Some(Host(HostPrimitive::StderrLine)),
        ("flick:rt", "stdoutWrite", ForeignMode::Sync) => Some(Host(HostPrimitive::StdoutWrite)),
        ("flick:rt", "platformEnv", ForeignMode::Sync) => Some(Host(HostPrimitive::Env)),
        ("flick:rt", "platformVars", ForeignMode::Sync) => Some(Host(HostPrimitive::Vars)),
        ("flick:rt", "platformArgs", ForeignMode::Sync) => Some(Host(HostPrimitive::Args)),
        ("flick:Clock", "flickCurrentTimeMillis", ForeignMode::Effect) => {
            Some(Host(HostPrimitive::CurrentTimeMillis))
        }
        ("flick:Clock", "flickCurrentTimeNanos", ForeignMode::Effect) => {
            Some(Host(HostPrimitive::CurrentTimeNanos))
        }
        ("flick:Clock", "flickMonotonicTimeNanos", ForeignMode::Effect) => {
            Some(Host(HostPrimitive::MonotonicTimeNanos))
        }
        ("flick:Random", "flickNext", ForeignMode::Effect) => Some(Host(HostPrimitive::RandomNext)),
        ("flick:rt", "processSpawn", ForeignMode::Effect) => {
            Some(Host(HostPrimitive::ProcessSpawn))
        }
        ("flick:rt", "show", ForeignMode::Pure) => Some(Intrinsic::Show),
        ("flick:rt", "refMake", ForeignMode::Sync) => Some(Intrinsic::RefMake),
        ("flick:rt", "refGet", ForeignMode::Sync) => Some(Intrinsic::RefGet),
        ("flick:rt", "refSet", ForeignMode::Sync) => Some(Intrinsic::RefSet),
        ("flick:rt", "refModify", ForeignMode::Sync) => Some(Intrinsic::RefModify),
        ("flick:rt", "refSame", ForeignMode::Pure) => Some(Intrinsic::RefSame),
        ("flick:rt", "scopeRun", ForeignMode::Effect) => Some(Intrinsic::ScopeRun),
        ("flick:rt", "scopeCurrent", ForeignMode::Effect) => Some(Intrinsic::ScopeCurrent),
        ("flick:rt", "arenaMake", ForeignMode::Effect) => Some(Intrinsic::ArenaMake),
        ("flick:rt", "arenaAlloc", ForeignMode::Sync) => Some(Intrinsic::ArenaAlloc),
        ("flick:rt", "arenaGet", ForeignMode::Sync) => Some(Intrinsic::ArenaGet),
        ("flick:rt", "arenaMakeIn", ForeignMode::Effect) => Some(Intrinsic::Arena(Arena::MakeIn)),
        ("flick:rt", "bufferPoolAcquireZeroed", ForeignMode::Effect) => {
            Some(Intrinsic::Arena(Arena::PoolAcquireZeroed))
        }
        ("flick:rt", "bufferPoolAcquire", ForeignMode::Effect) => {
            Some(Intrinsic::Arena(Arena::PoolAcquire))
        }
        ("flick:rt", "staticArea", ForeignMode::Pure) => Some(Intrinsic::Arena(Arena::StaticArea)),
        // the support answer, a capacity and an alignment are fixed, so pure
        (
            "flick:rt",
            name @ ("arenaSupport" | "arenaCapacity" | "arenaAlignment"),
            ForeignMode::Pure,
        )
        | ("flick:rt", name, ForeignMode::Sync) => arena_intrinsic(name).map(Intrinsic::Arena),
        _ => None,
    }
}

fn arena_intrinsic(name: &str) -> Option<Arena> {
    Some(match name {
        "arenaSupport" => Arena::Support,
        "arenaRemaining" => Arena::Remaining,
        "arenaOffset" => Arena::Offset,
        "arenaPlace" => Arena::Place,
        "arenaBufferIn" => Arena::BufferIn,
        "arenaCapacity" => Arena::Capacity,
        "arenaRead" => Arena::Read,
        "arenaWrite" => Arena::Write,
        "arenaElements" => Arena::Elements,
        "arenaAlignment" => Arena::Alignment,
        "bufferPoolMake" => Arena::PoolMake,
        "bufferPoolFree" => Arena::PoolFree,
        "bufferPoolRelease" => Arena::PoolRelease,
        _ => return None,
    })
}

pub(super) fn lookup(env: &Env, name: &str, span: Span) -> Result<Local, LowerError> {
    env.get(name)
        .copied()
        .ok_or_else(|| LowerError::UnboundLocal {
            name: name.into(),
            span,
        })
}

pub(super) fn abstract_params(names: &[String]) -> Vec<Param> {
    names
        .iter()
        .map(|name| Param {
            pat: Pat::Bind(given(name)),
            stage: Stage::Pure,
            ty: None,
            binder_types: Vec::new(),
        })
        .collect()
}

pub(super) fn dictionary(value: &Dict, span: Span) -> Result<Expr, LowerError> {
    let kind = match value {
        Dict::Given(name) => ExprKind::Local(given(name)),
        Dict::Field(name) => ExprKind::Local(name.clone()),
        Dict::Opened { binder, field } => ExprKind::Field(
            Box::new(Expr::new(ExprKind::Local(binder.clone()), span)),
            field.clone().into(),
        ),
        Dict::Value { module, name } => ExprKind::Global {
            module: module.clone(),
            name: name.clone(),
            type_args: Vec::new(),
        },
        Dict::Instance { module, name, args } => {
            let instance = Expr::new(
                ExprKind::Global {
                    module: module.clone(),
                    name: format!("instance {name}"),
                    type_args: Vec::new(),
                },
                span,
            );
            ExprKind::Dicts(Box::new(instance), args.clone())
        }
        Dict::Super { dict, class } => ExprKind::Method {
            dict: (**dict).clone(),
            name: format!("${class}"),
            type_args: Vec::new(),
        },
        Dict::Lambda { params, body } => {
            ExprKind::Abstract(params.clone(), Box::new(dictionary(body, span)?))
        }
        Dict::Apply { func, args } => {
            ExprKind::Dicts(Box::new(dictionary(func, span)?), args.clone())
        }
        Dict::Site { place, definition } => ExprKind::Dictionary(vec![
            (
                "definition".into(),
                Expr::new(ExprKind::Lit(Lit::String(definition.clone())), span),
            ),
            (
                "place".into(),
                Expr::new(ExprKind::Lit(Lit::String(place.clone())), span),
            ),
        ]),
        Dict::Primitive { labels, .. } => ExprKind::List(
            labels
                .iter()
                .map(|label| Expr::new(ExprKind::Lit(Lit::String(label.clone())), span))
                .collect(),
        ),
        Dict::Structural { .. } => {
            let name = "$memory$dictionary";
            let identity = Expr::new(
                ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Bind(name.into()),
                        stage: Stage::Pure,
                        ty: None,
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(Expr::new(ExprKind::Local(name.into()), span)),
                },
                span,
            );
            ExprKind::Dicts(Box::new(identity), vec![value.clone()])
        }
        Dict::Error => {
            return Err(unsupported("error dictionary", span));
        }
    };
    Ok(Expr::new(kind, span))
}

/// `adapter` as the contracts of known runtime bindings compare it:
/// `retention call` keeps nothing past the call, as a bare callback without
/// the line does, so a binding means the same with it or without.
pub(super) fn kept_for_call(adapter: &Adapter) -> Adapter {
    let mut adapter = adapter.clone();
    if adapter.retention == Some(Retention::Call) {
        adapter.retention = None;
    }
    adapter
}

/// A literal as arithmetic writes its value: a `BigInt` in decimal digits,
/// whatever base the source has.
pub(super) fn plain(literal: &Lit) -> Lit {
    let Lit::BigInt(text) = literal else {
        return literal.clone();
    };
    let digits = text.strip_prefix('-').unwrap_or(text);
    let sign = if digits.len() < text.len() { "-" } else { "" };
    match bigint_to_decimal(digits).as_deref() {
        Some("0") => Lit::BigInt("0".to_owned()),
        Some(digits) => Lit::BigInt(format!("{sign}{digits}")),
        None => literal.clone(),
    }
}

#[test]
fn a_big_literal_keeps_its_value_in_decimal_digits() {
    for (text, value) in [("0xFF", "255"), ("-0b100", "-4"), ("-0", "0"), ("7", "7")] {
        assert_eq!(
            plain(&Lit::BigInt(text.to_owned())),
            Lit::BigInt(value.to_owned())
        );
    }
}
