//! Typed Go signature parsing and build-time validation for `packages/*/src/go/*.txt`
//! runtime binding tables.

use flick_backend_support::Known;
use flick_backend_support::opt::eval::NativePrimitive;
use flick_ir::{Foreign, IrType, ItemKind, Lang, Module};

use super::Unsupported;
use super::arith::Native;
use super::bindings::{Binding, Bindings};
use super::go_type::{GoType, OptPayload, OptRepr, TypeDecls, type_decls, unfold_head};
use super::input::Input;
use super::shape::Types;

/// One parameter or result slot in a typed Go binding entry `Name(T1, ...) R`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum SigSlot {
    /// A scalar or allocation-free `Option` Go layout (`int32`, `flickrt.Opt[int32]`, `flickrt.OptRef`, `flickrt.OptBool`, ...).
    Go(GoType),
    /// `flickrt.Unit`: requires Flick `Unit`, carried as zero-alloc `flickrt.Unit` (`flickrt.Value`).
    Unit,
    /// `flickrt.Value`: erased slot for non-scalar / non-`Opt` / non-`Unit` values.
    Value,
}

impl SigSlot {
    pub(super) fn go_type(&self) -> Option<GoType> {
        match self {
            SigSlot::Go(gt) => Some(gt.clone()),
            SigSlot::Unit | SigSlot::Value => None,
        }
    }
}

/// Parsed explicit signature of a typed Go binding table entry `Name(params) result`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ParsedSig {
    pub(super) params: Vec<SigSlot>,
    pub(super) result: SigSlot,
}

impl ParsedSig {
    pub(super) fn to_types(&self) -> Types {
        let params: Vec<Option<GoType>> = self.params.iter().map(SigSlot::go_type).collect();
        Types::of(self.result.go_type(), &params)
    }
}

fn parse_opt_payload(ty: &str) -> Option<OptPayload> {
    match ty.trim() {
        "int32" => Some(OptPayload::Int),
        "float64" => Some(OptPayload::Float),
        "string" => Some(OptPayload::String),
        "*big.Int" => Some(OptPayload::BigInt),
        "flickrt.Ord" => Some(OptPayload::Ordering),
        "flickrt.Value" => Some(OptPayload::Value),
        other => match parse_slot(other)? {
            SigSlot::Go(GoType::Opt(inner)) => Some(OptPayload::Nested(Box::new(inner))),
            _ => None,
        },
    }
}

fn parse_slot(ty: &str) -> Option<SigSlot> {
    let ty = ty.trim();
    match ty {
        "flickrt.Unit" => return Some(SigSlot::Unit),
        "flickrt.Value" => return Some(SigSlot::Value),
        "flickrt.Ord" => return Some(SigSlot::Go(GoType::Ordering)),
        "flickrt.OptBool" => return Some(SigSlot::Go(GoType::Opt(OptRepr::BoolSentinel))),
        "flickrt.OptRef" => return Some(SigSlot::Go(GoType::Opt(OptRepr::RefSentinel))),
        _ => {}
    }
    if let Some(inner) = ty
        .strip_prefix("flickrt.Opt[")
        .and_then(|s| s.strip_suffix(']'))
    {
        return parse_opt_payload(inner).map(|p| SigSlot::Go(GoType::Opt(OptRepr::Flag(p))));
    }
    if let Some(elem) = ty.strip_prefix("[]") {
        return Native::named(elem).map(|n| SigSlot::Go(GoType::List(Box::new(GoType::Scalar(n)))));
    }
    Native::named(ty).map(|n| SigSlot::Go(GoType::Scalar(n)))
}

/// Splits a Go table target `Name` or `Name(T1, T2) R` into `(name, parsed_sig, types)`.
pub(super) fn parse_typed_sig(go: &str) -> (&str, Option<ParsedSig>, Types) {
    let Some((name, rest)) = go.split_once('(') else {
        return (go, None, Types::default());
    };
    let (params_str, result_str) = rest
        .split_once(')')
        .expect("the result after the parameters");
    let params: Vec<SigSlot> = if params_str.trim().is_empty() {
        Vec::new()
    } else {
        params_str
            .split(',')
            .map(|p| {
                parse_slot(p).unwrap_or_else(|| {
                    panic!("invalid Go binding parameter type `{}` in `{go}`", p.trim())
                })
            })
            .collect()
    };
    let result = parse_slot(result_str).unwrap_or_else(|| {
        panic!(
            "invalid Go binding result type `{}` in `{go}`",
            result_str.trim()
        )
    });
    let sig = ParsedSig { params, result };
    let types = sig.to_types();
    (name, Some(sig), types)
}

/// Decomposes a foreign `IrType` across `params` stages, stripping outer `Forall`
/// quantifiers and unfolding head `opaque type alias` declarations.
pub(super) fn decompose_foreign_sig<'t>(
    decls: &'t TypeDecls<'t>,
    ty: &'t IrType,
    params: usize,
) -> Option<(Vec<IrType>, IrType)> {
    let mut cur: IrType = ty.clone();
    loop {
        match cur {
            IrType::Forall { body, .. } => cur = (*body).clone(),
            other => {
                cur = unfold_head(decls, &other).ok()?.into_owned();
                if !matches!(cur, IrType::Forall { .. }) {
                    break;
                }
            }
        }
    }
    let mut out = Vec::with_capacity(params);
    for _ in 0..params {
        let unfolded = unfold_head(decls, &cur).ok()?.into_owned();
        match unfolded {
            IrType::Fun { param, result, .. } => {
                out.push((*param).clone());
                cur = (*result).clone();
            }
            _ => return None,
        }
    }
    Some((out, cur))
}

/// Whether `ty` unfolds at the head to `Prelude.Unit` (`Lang::Unit`).
pub(super) fn is_unit_type(lang: &Known, decls: &TypeDecls, ty: &IrType) -> bool {
    let Ok(unfolded) = unfold_head(decls, ty) else {
        return false;
    };
    matches!(
        &*unfolded,
        IrType::Named { module, name, args } if args.is_empty() && lang.is(Lang::Unit, module, name)
    )
}

fn opt_has_non_flickrt_payload(opt: &OptRepr) -> bool {
    match opt {
        OptRepr::Flag(
            OptPayload::Adt(_) | OptPayload::Record(_) | OptPayload::Tuple(_) | OptPayload::List(_),
        ) => true,
        OptRepr::Flag(OptPayload::Nested(inner)) => opt_has_non_flickrt_payload(inner),
        OptRepr::BoolSentinel | OptRepr::RefSentinel | OptRepr::Flag(_) => false,
    }
}

/// Canonical `SigSlot` expected by `flickrt` for a Flick parameter or result `IrType`:
/// scalars, `Ordering`, and `flickrt`-resident `Option` layouts use their Go types,
/// `Unit` uses `flickrt.Unit`, and `package main` generated or erased types use `flickrt.Value`.
pub(super) fn expected_flickrt_slot(lang: &Known, decls: &TypeDecls, ty: &IrType) -> SigSlot {
    if is_unit_type(lang, decls, ty) {
        return SigSlot::Unit;
    }
    match GoType::of(lang, decls, Some(ty)) {
        Some(gt @ (GoType::Scalar(_) | GoType::Ordering)) => SigSlot::Go(gt),
        Some(GoType::Opt(opt)) if !opt_has_non_flickrt_payload(&opt) => {
            SigSlot::Go(GoType::Opt(opt))
        }
        Some(
            GoType::Opt(_)
            | GoType::Record(_)
            | GoType::Adt(_)
            | GoType::Tuple(_)
            | GoType::List(_)
            | GoType::Fun(_),
        )
        | None => SigSlot::Value,
    }
}

fn slot_matches_type(lang: &Known, decls: &TypeDecls, slot: &SigSlot, ty: &IrType) -> bool {
    if let SigSlot::Go(GoType::List(elem)) = slot
        && matches!(**elem, GoType::Scalar(_))
    {
        return GoType::of(lang, decls, Some(ty)).as_ref() == Some(&GoType::List(elem.clone()));
    }
    *slot == expected_flickrt_slot(lang, decls, ty)
}

/// Validates one `Foreign` item against an explicit `ParsedSig` from `Bindings`.
pub(super) fn check_foreign_sig(
    lang: &Known,
    decls: &TypeDecls,
    bindings: &Bindings,
    module: &str,
    f: &Foreign,
    bound: &Binding,
) -> Result<(), String> {
    let sig = bound.sig.as_ref().expect("caller checked sig is Some");
    let entry = &bound.entry;
    let raw_sig = &bound.raw_sig;
    let src_name = f.source_name.as_deref().unwrap_or(&f.name);
    let taken = bindings.parameters(module, f);
    let Some(ty) = f.ty.as_deref() else {
        return Err(format!(
            "typed Go binding `{entry}` (`{raw_sig}`) requires IR type information on `{module}.{src_name}`"
        ));
    };
    let Some((param_tys, result_ty)) = decompose_foreign_sig(decls, ty, taken) else {
        return Err(format!(
            "typed Go binding `{entry}` (`{raw_sig}`) arity disagrees with Flick type of `{module}.{src_name}`"
        ));
    };
    let params_ok = if sig.params.is_empty() && f.arity == 0 && taken == 1 {
        expected_flickrt_slot(lang, decls, &param_tys[0]) == SigSlot::Unit
    } else {
        sig.params.len() == taken
            && sig
                .params
                .iter()
                .zip(&param_tys)
                .all(|(slot, p_ty)| slot_matches_type(lang, decls, slot, p_ty))
    };
    let result_ok = slot_matches_type(lang, decls, &sig.result, &result_ty);
    if !params_ok || !result_ok {
        return Err(format!(
            "typed Go binding `{entry}` (`{raw_sig}`) disagrees with Flick type of `{module}.{src_name}`"
        ));
    }
    Ok(())
}

/// Checks every `Foreign` item across `modules` that resolves to a typed entry
/// in `input.bindings`, reporting any mismatch against its Flick `IrType`.
pub(super) fn validate_typed_bindings(
    input: &Input,
    modules: &[&Module],
    decls: &TypeDecls,
    diagnostics: &mut Vec<Unsupported>,
) {
    for (m, module) in modules.iter().enumerate() {
        for item in &module.items {
            let ItemKind::Foreign(f) = &item.kind else {
                continue;
            };
            if let Some(err) = input
                .bindings
                .validate_foreign(input.lang, decls, &module.name, f)
            {
                diagnostics.push(Unsupported {
                    message: err,
                    span: (m < input.own.len()).then_some(item.span),
                });
            }
        }
    }
}

/// Expected `(target, Types)` for compile-time reviewed native primitives on Go.
pub(super) fn expected_primitive_binding(prim: NativePrimitive) -> (&'static str, Types) {
    let s = |n: Native| Some(GoType::Scalar(n));
    match prim {
        NativePrimitive::IntParse => (
            "flickrt.IntParse",
            Types::of(
                Some(GoType::Opt(OptRepr::Flag(OptPayload::Int))),
                &[s(Native::String)],
            ),
        ),
        NativePrimitive::StringLength => (
            "*flickrt.Length",
            Types::of(s(Native::Int), &[s(Native::String)]),
        ),
        NativePrimitive::StringSlice => (
            "*flickrt.Slice",
            Types::of(
                s(Native::String),
                &[s(Native::Int), s(Native::Int), s(Native::String)],
            ),
        ),
        NativePrimitive::StringStartsWith => (
            "flickrt.StartsWith",
            Types::of(s(Native::Bool), &[s(Native::String), s(Native::String)]),
        ),
        NativePrimitive::StringContains => (
            "flickrt.Includes",
            Types::of(s(Native::Bool), &[s(Native::String), s(Native::String)]),
        ),
        NativePrimitive::StringEndsWith => (
            "flickrt.EndsWith",
            Types::of(s(Native::Bool), &[s(Native::String), s(Native::String)]),
        ),
        NativePrimitive::ListLength => ("flickrt.ListLength", Types::of(s(Native::Int), &[None])),
        NativePrimitive::ListGet => ("flickrt.ListGet", Types::of(None, &[s(Native::Int), None])),
        NativePrimitive::ListMap => ("*flickrt.ListMap", Types::default()),
        NativePrimitive::ListMapIndexed => ("*flickrt.ListMapIndexed", Types::default()),
        NativePrimitive::ListFilter => ("*flickrt.ListFilter", Types::default()),
        NativePrimitive::ListFilterMap => ("*flickrt.ListFilterMap", Types::default()),
        NativePrimitive::ListFlatMap => ("*flickrt.ListFlatMap", Types::default()),
        NativePrimitive::ListFoldLeft => ("*flickrt.ListFold", Types::default()),
        NativePrimitive::ListFoldRight => ("*flickrt.ListFoldRight", Types::default()),
        NativePrimitive::ListAny => (
            "*flickrt.ListAny",
            Types::of(s(Native::Bool), &[None, None]),
        ),
        NativePrimitive::ListAll => (
            "*flickrt.ListAll",
            Types::of(s(Native::Bool), &[None, None]),
        ),
    }
}

fn is_scalar_opt(opt: &OptRepr) -> bool {
    match opt {
        OptRepr::BoolSentinel
        | OptRepr::Flag(
            OptPayload::Int
            | OptPayload::Float
            | OptPayload::String
            | OptPayload::BigInt
            | OptPayload::Ordering,
        ) => true,
        OptRepr::RefSentinel
        | OptRepr::Flag(
            OptPayload::Value
            | OptPayload::Adt(_)
            | OptPayload::Record(_)
            | OptPayload::Tuple(_)
            | OptPayload::List(_),
        ) => false,
        OptRepr::Flag(OptPayload::Nested(inner)) => is_scalar_opt(inner),
    }
}

fn slot_is_scalar_opt_or_unit(slot: &SigSlot) -> bool {
    match slot {
        SigSlot::Unit | SigSlot::Go(GoType::Scalar(_) | GoType::Ordering) => true,
        SigSlot::Go(GoType::Opt(opt)) => is_scalar_opt(opt),
        SigSlot::Go(
            GoType::Record(_)
            | GoType::Adt(_)
            | GoType::Tuple(_)
            | GoType::List(_)
            | GoType::Fun(_),
        )
        | SigSlot::Value => false,
    }
}

impl Bindings {
    /// Lists every Go-supported `Foreign` in `modules` (with `dicts == 0` and at least one
    /// parameter stage) whose entire Flick signature is made of scalars, concrete `Option`s
    /// of scalars, and `Unit`, and that still has no typed Go signature.
    pub fn untyped_admitting_go_types(&self, lang: &Known, modules: &[&Module]) -> Vec<String> {
        let decls = type_decls(&[], modules);
        let mut out = Vec::new();
        for module in modules {
            for item in &module.items {
                let ItemKind::Foreign(f) = &item.kind else {
                    continue;
                };
                let src_name = f.source_name.as_deref().unwrap_or(&f.name);
                if f.dicts > 0
                    || self
                        .binding_of(&module.name, src_name, &f.binding)
                        .is_none()
                    || self.has_typed_sig(&module.name, f)
                {
                    continue;
                }
                let taken = self.parameters(&module.name, f);
                if taken == 0 {
                    continue;
                }
                let Some(ty) = f.ty.as_deref() else {
                    continue;
                };
                let Some((params, result)) = decompose_foreign_sig(&decls, ty, taken) else {
                    continue;
                };
                let all_slots_typed = params
                    .iter()
                    .chain([&result])
                    .all(|t| slot_is_scalar_opt_or_unit(&expected_flickrt_slot(lang, &decls, t)));
                if all_slots_typed {
                    out.push(format!("{}.{src_name}", module.name));
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }
}
