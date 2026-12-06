//! Lowering checked native `foreign` call signatures on `flick/vm` to [`CCallAbi`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::memory::{CCallAbi, CCallingConvention, CType};
use flick_ir::{Binding, Foreign, ForeignMode, IrType};

use super::c_abi::{CAbiResolver, CDir, CTypeCatalog};
use super::scalar_context::ScalarContext;
use super::{LowerError, Span, unsupported};

#[expect(
    clippy::too_many_lines,
    reason = "complete C foreign signature validation and parameter/return resolution"
)]
pub(super) fn build_c_call_abi<'a>(
    value: &Foreign,
    catalog: &'a CTypeCatalog<'a>,
    declarations: Option<&ScalarContext<'a>>,
    module_dirs: &BTreeMap<String, String>,
    span: Span,
) -> Result<CCallAbi, LowerError> {
    let Binding::Module { from, name: symbol } = &value.binding else {
        return Err(unsupported(
            format!("non-library foreign binding {:?}", value.binding),
            span,
        ));
    };
    if from.is_empty() || symbol.is_empty() {
        return Err(unsupported("empty C library or symbol name", span));
    }
    if value.mode == ForeignMode::Effect {
        return Err(unsupported("`foreign effect` on native C binding", span));
    }
    if value.catch.is_some() {
        return Err(unsupported("`catch` on native C binding", span));
    }
    if value.dicts > 0 || !value.type_params.is_empty() {
        return Err(unsupported("polymorphic native C foreign binding", span));
    }
    let taken = value.taken();
    if value.stages.len() > taken {
        return Err(unsupported(
            "curried native C foreign binding returning a function",
            span,
        ));
    }
    let Some(mut cur_ty) = value.ty.as_deref() else {
        return Err(unsupported(
            format!("untyped foreign binding `{}`", value.name),
            span,
        ));
    };
    if let IrType::Forall {
        vars,
        constraints,
        body,
    } = cur_ty
    {
        if !vars.is_empty() || !constraints.is_empty() {
            return Err(unsupported("polymorphic native C foreign binding", span));
        }
        cur_ty = body;
    }

    let mut resolver = CAbiResolver {
        catalog,
        declarations,
        module_dirs,
        visited: BTreeSet::new(),
    };
    let mut params = Vec::with_capacity(value.arity);
    if value.arity == 0 {
        if taken == 1 {
            let IrType::Fun { param, result, .. } = cur_ty else {
                return Err(unsupported("malformed arity-0 C foreign type", span));
            };
            let first = resolver
                .resolve_type(param, CDir::In, 0)
                .map_err(|why| unsupported(why, span))?;
            if first != CType::Void {
                return Err(unsupported(
                    "`arity 0` requires first parameter `Unit`",
                    span,
                ));
            }
            cur_ty = result;
        }
    } else {
        for idx in 0..value.arity {
            let IrType::Fun { param, result, .. } = cur_ty else {
                return Err(unsupported(
                    format!(
                        "foreign `{}` has fewer arrows than arity {}",
                        value.name, value.arity
                    ),
                    span,
                ));
            };
            let c_param = if value.adapter.optional.contains(&idx) {
                resolver
                    .resolve_nullable(param, CDir::In, 0)
                    .map_err(|why| unsupported(why, span))?
            } else {
                let param_ty = resolver
                    .resolve_type(param, CDir::In, 0)
                    .map_err(|why| unsupported(why, span))?;
                if param_ty == CType::Void && value.arity > 1 {
                    return Err(unsupported(
                        "C foreign binding cannot mix `Unit` (`void`) with other parameters",
                        span,
                    ));
                }
                param_ty
            };
            params.push(c_param);
            cur_ty = result;
        }
    }
    let ret = if value.adapter.result.nullable {
        resolver
            .resolve_nullable(cur_ty, CDir::Out, 0)
            .map_err(|why| unsupported(why, span))?
    } else {
        resolver
            .resolve_type(cur_ty, CDir::Out, 0)
            .map_err(|why| unsupported(why, span))?
    };

    Ok(CCallAbi {
        flick_name: value
            .source_name
            .as_deref()
            .unwrap_or(&value.name)
            .to_owned(),
        library: from.clone(),
        symbol: symbol.clone(),
        convention: CCallingConvention::DefaultC,
        params,
        ret,
    })
}
