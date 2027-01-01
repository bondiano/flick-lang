//! Reviewed native primitive evaluation boundary for portable release IR (#805, #808).
//!
//! Resolves only audited pure built-in `ItemKind::Foreign` declarations by
//! declared built-in module identity, existing `@lang` roles, exact `Foreign`
//! stage/arity/adapter semantics, and target ABI approval. Unknown bindings,
//! user homonyms, alternate adapters, dynamic dictionaries, unreviewed foreign
//! functions, and target-divergent edge cases decline cleanly without executing
//! host JS/Go or loading native libraries.

mod classify;
mod ops;

use std::rc::Rc;

use flick_ir::{Constructor, Foreign, ItemKind, Lang, Module};
use serde::{Deserialize, Serialize};

use super::value::Value;
use super::{DictValue, EvalBudget, PrimitiveEval, PrimitiveOutcome, StopReason};
use crate::{EffectBridge, Known, effects};
use classify::{
    BIT_INT_PARSE, BIT_LIST_GET, classify_builtin_foreign, has_required_roles, module_name_count,
    resolve_option_constructors, slot_of,
};
use ops::{StringPred, eval_int_parse, eval_string_length, eval_string_pred, eval_string_slice};

/// Higher-order pure `List` combinators audited for bounded callback evaluation (#808).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ListCombinator {
    Map,
    MapIndexed,
    Filter,
    FilterMap,
    FlatMap,
    FoldLeft,
    FoldRight,
    Any,
    All,
}

/// Reviewed pure native primitives audited for portable release folding.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NativePrimitive {
    /// `Int.parse : String -> Option Int` (`flick:rt` `"intParse"`).
    IntParse,
    /// `String.length : String -> Int` (`flick:String` `"length"`).
    StringLength,
    /// `String.slice : Int -> Int -> String -> String` (`flick:String` `"slice"`, `arity 2`).
    StringSlice,
    /// `String.starts_with` / `Instances.text_starts_with` (`flick:String` `"startsWith"`, `arity 1`).
    StringStartsWith,
    /// `String.contains` / `Instances.text_contains` (`flick:String` `"includes"`, `arity 1`).
    StringContains,
    /// `String.ends_with` (`flick:String` `"endsWith"`, `arity 1`).
    StringEndsWith,
    /// `List.length : List a -> Int` (`flick:rt` `"listLength"`).
    ListLength,
    /// `List.get : Int -> List a -> Option a` (`flick:rt` `"listGet"`).
    ListGet,
    /// `List.map : (a -> b) -> List a -> List b` (`flick:rt` `"listMap"`).
    ListMap,
    /// `List.map_indexed : (Int -> a -> b) -> List a -> List b` (`flick:rt` `"listMapIndexed"`).
    ListMapIndexed,
    /// `List.filter : (a -> Bool) -> List a -> List a` (`flick:rt` `"listFilter"`).
    ListFilter,
    /// `List.filter_map : (a -> Option b) -> List a -> List b` (`flick:rt` `"listFilterMap"`).
    ListFilterMap,
    /// `List.flat_map : (a -> List b) -> List a -> List b` (`flick:rt` `"listFlatMap"`).
    ListFlatMap,
    /// `List.fold_left : (b -> a -> b) -> b -> List a -> b` (`flick:rt` `"listFold"`).
    ListFoldLeft,
    /// `List.fold_right : (a -> b -> b) -> b -> List a -> b` (`flick:rt` `"listFoldRight"`).
    ListFoldRight,
    /// `List.any : (a -> Bool) -> List a -> Bool` (`flick:rt` `"listAny"`).
    ListAny,
    /// `List.all : (a -> Bool) -> List a -> Bool` (`flick:rt` `"listAll"`).
    ListAll,
}

impl NativePrimitive {
    /// Pure Flick call arity (number of curried arguments).
    pub const fn arity(self) -> usize {
        match self {
            NativePrimitive::IntParse
            | NativePrimitive::StringLength
            | NativePrimitive::ListLength => 1,
            NativePrimitive::StringStartsWith
            | NativePrimitive::StringContains
            | NativePrimitive::StringEndsWith
            | NativePrimitive::ListGet
            | NativePrimitive::ListMap
            | NativePrimitive::ListMapIndexed
            | NativePrimitive::ListFilter
            | NativePrimitive::ListFilterMap
            | NativePrimitive::ListFlatMap
            | NativePrimitive::ListAny
            | NativePrimitive::ListAll => 2,
            NativePrimitive::StringSlice
            | NativePrimitive::ListFoldLeft
            | NativePrimitive::ListFoldRight => 3,
        }
    }

    /// Canonical foreign binding `(from, export)`.
    pub const fn binding(self) -> (&'static str, &'static str) {
        match self {
            NativePrimitive::IntParse => ("flick:rt", "intParse"),
            NativePrimitive::StringLength => ("flick:String", "length"),
            NativePrimitive::StringSlice => ("flick:String", "flickSlice"),
            NativePrimitive::StringStartsWith => ("flick:String", "flickStartsWith"),
            NativePrimitive::StringContains => ("flick:String", "flickIncludes"),
            NativePrimitive::StringEndsWith => ("flick:String", "flickEndsWith"),
            NativePrimitive::ListLength => ("flick:rt", "listLength"),
            NativePrimitive::ListGet => ("flick:rt", "listGet"),
            NativePrimitive::ListMap => ("flick:rt", "listMap"),
            NativePrimitive::ListMapIndexed => ("flick:rt", "listMapIndexed"),
            NativePrimitive::ListFilter => ("flick:rt", "listFilter"),
            NativePrimitive::ListFilterMap => ("flick:rt", "listFilterMap"),
            NativePrimitive::ListFlatMap => ("flick:rt", "listFlatMap"),
            NativePrimitive::ListFoldLeft => ("flick:rt", "listFold"),
            NativePrimitive::ListFoldRight => ("flick:rt", "listFoldRight"),
            NativePrimitive::ListAny => ("flick:rt", "listAny"),
            NativePrimitive::ListAll => ("flick:rt", "listAll"),
        }
    }

    pub(super) const fn foreign_arity(self) -> usize {
        self.arity()
    }

    pub(super) const fn of_list(self) -> bool {
        matches!(self, NativePrimitive::ListLength | NativePrimitive::ListGet)
    }

    pub(super) const fn optional(self) -> bool {
        matches!(self, NativePrimitive::IntParse | NativePrimitive::ListGet)
    }

    /// Higher-order list combinator kind if this primitive invokes a callback over a list.
    pub const fn list_combinator(self) -> Option<ListCombinator> {
        match self {
            NativePrimitive::ListMap => Some(ListCombinator::Map),
            NativePrimitive::ListMapIndexed => Some(ListCombinator::MapIndexed),
            NativePrimitive::ListFilter => Some(ListCombinator::Filter),
            NativePrimitive::ListFilterMap => Some(ListCombinator::FilterMap),
            NativePrimitive::ListFlatMap => Some(ListCombinator::FlatMap),
            NativePrimitive::ListFoldLeft => Some(ListCombinator::FoldLeft),
            NativePrimitive::ListFoldRight => Some(ListCombinator::FoldRight),
            NativePrimitive::ListAny => Some(ListCombinator::Any),
            NativePrimitive::ListAll => Some(ListCombinator::All),
            _ => None,
        }
    }
}

/// Target-validated table of reviewed native primitives built from a program's
/// declared built-in IR modules.
///
/// Stored as a compact bitmask over audited built-in declarations so the
/// browser WASM compiler incurs no entry-vector or string-table overhead.
#[derive(Clone, Default, Serialize, Deserialize)]
pub struct ReviewedPrimitives {
    bits: u32,
    instances_module: Option<Rc<str>>,
    option: Option<(Rc<Constructor>, Rc<Constructor>)>,
}

impl ReviewedPrimitives {
    /// Whether [`Self::build`] looks at a built-in module of this name.
    pub fn looks_at(module: &str, lang: &Known<'_>) -> bool {
        matches!(module, "Int" | "String" | "List" | "List.Core")
            || [Lang::Instances, Lang::Option]
                .iter()
                .any(|&role| lang.get(role).is_some_and(|(owner, _)| owner == module))
    }

    /// Resolves reviewed native primitives from `modules`, accepting ONLY
    /// declarations in modules where `is_builtin(module.name)` holds, whose
    /// `ItemKind::Foreign` matches the exact reviewed built-in identity, stage,
    /// arity, and adapter semantics, whose required `@lang` roles are present in
    /// `lang`, and whose target ABI binding is approved by `target_allows`.
    pub fn build(
        modules: &[Module],
        is_builtin: &dyn Fn(&str) -> bool,
        lang: &Known<'_>,
        target_allows: &dyn Fn(&str, &Foreign, NativePrimitive) -> bool,
    ) -> Self {
        let option = resolve_option_constructors(modules, is_builtin, lang);
        let instances_mod = lang.get(Lang::Instances).map(|(m, _)| m);
        let mut bits = 0_u32;
        let mut instances_module: Option<Rc<str>> = None;

        for module in modules {
            if !is_builtin(&module.name) {
                continue;
            }
            let is_instances = instances_mod == Some(module.name.as_str());
            if !is_instances
                && !matches!(
                    module.name.as_str(),
                    "Int" | "String" | "List" | "List.Core"
                )
            {
                continue;
            }
            for item in &module.items {
                let ItemKind::Foreign(foreign) = &item.kind else {
                    continue;
                };
                let Some((bit, prim)) =
                    classify_builtin_foreign(&module.name, is_instances, foreign, lang)
                else {
                    continue;
                };
                if module_name_count(module, &foreign.name) != 1
                    || (prim.optional() && option.is_none())
                    || !target_allows(&module.name, foreign, prim)
                {
                    continue;
                }
                bits |= bit;
                if is_instances && instances_module.is_none() {
                    instances_module = Some(Rc::from(module.name.as_str()));
                }
            }
        }

        let option = ((bits & (BIT_INT_PARSE | BIT_LIST_GET)) != 0)
            .then_some(option)
            .flatten();
        ReviewedPrimitives {
            bits,
            instances_module,
            option,
        }
    }

    /// Convenience constructor validating against the official JS target ABI
    /// (both Flick's own runtime and the Effect adapter).
    pub fn for_js<'r>(
        modules: &[Module],
        is_builtin: &dyn Fn(&str) -> bool,
        lang: &Known<'_>,
        rt: bool,
        bridge: EffectBridge,
        resolved_spec: &dyn Fn(&str, &str) -> Option<&'r str>,
    ) -> Self {
        Self::build(modules, is_builtin, lang, &|module, foreign, prim| {
            let override_spec = foreign
                .binding
                .from()
                .and_then(|spec| resolved_spec(module, spec));
            js_target_allows(foreign, prim, rt, bridge, override_spec)
        })
    }

    /// Returns whether no reviewed primitives were resolved.
    pub fn is_empty(&self) -> bool {
        self.bits == 0
    }

    /// Looks up a resolved primitive by declaring module and value name.
    pub fn lookup(&self, module: &str, name: &str) -> Option<NativePrimitive> {
        let is_instances = self.instances_module.as_deref() == Some(module);
        let (bit, prim) = slot_of(module, name, is_instances)?;
        ((self.bits & bit) != 0).then_some(prim)
    }
}

/// Validates that `foreign` resolves to the canonical JS runtime/adapter target
/// for `prim` (declining alternate or overridden adapters and unavailable stubs).
pub fn js_target_allows(
    foreign: &Foreign,
    prim: NativePrimitive,
    rt: bool,
    bridge: EffectBridge,
    override_spec: Option<&str>,
) -> bool {
    let Some((from, export)) = foreign.binding.module_export() else {
        return false;
    };
    let (expected_from, expected_export) = prim.binding();
    if from != expected_from || export != expected_export {
        return false;
    }
    if rt {
        let Some(expected_rt) = effects::rt_specifier(from) else {
            return false;
        };
        let actual = override_spec.unwrap_or(expected_rt.as_str());
        actual == expected_rt
            && !effects::unavailable_on_kernel(actual, expected_export)
            && effects::selected_on_kernel(actual, expected_export, bridge)
    } else {
        let expected_effect = effects::effect_specifier(from);
        override_spec.unwrap_or(expected_effect.as_str()) == expected_effect
    }
}

impl PrimitiveEval for ReviewedPrimitives {
    fn arity(&self, module: &str, name: &str, lang: &Known<'_>) -> Option<usize> {
        let prim = self.lookup(module, name)?;
        // `ListLength` and `ListGet` fold over list literals via `shape.rs`.
        if prim.of_list()
            || !has_required_roles(prim, module, lang)
            || (prim == NativePrimitive::IntParse && self.option.is_none())
        {
            return None;
        }
        Some(prim.arity())
    }

    fn eval<'a>(
        &self,
        module: &str,
        name: &str,
        dicts: &[DictValue<'a>],
        args: &[Value<'a>],
        lang: &Known<'_>,
        budget: &mut EvalBudget,
    ) -> PrimitiveOutcome<'a> {
        if !dicts.is_empty() {
            return PrimitiveOutcome::Stop(StopReason::UnknownOp);
        }
        let Some(prim) = self.lookup(module, name) else {
            return PrimitiveOutcome::Stop(StopReason::UnknownOp);
        };
        if args.len() != prim.arity() || !has_required_roles(prim, module, lang) {
            return PrimitiveOutcome::Stop(StopReason::UnknownOp);
        }
        if let Err(reason) = budget.charge_steps(1) {
            return PrimitiveOutcome::Stop(reason);
        }
        match prim {
            NativePrimitive::IntParse => {
                let Some((some_ctor, none_ctor)) = self.option.as_ref() else {
                    return PrimitiveOutcome::Stop(StopReason::UnknownOp);
                };
                eval_int_parse(&args[0], some_ctor, none_ctor, budget)
            }
            NativePrimitive::StringLength => eval_string_length(&args[0], budget),
            NativePrimitive::StringSlice => eval_string_slice(&args[0], &args[1], &args[2], budget),
            NativePrimitive::StringStartsWith => {
                eval_string_pred(StringPred::StartsWith, &args[0], &args[1], budget)
            }
            NativePrimitive::StringContains => {
                eval_string_pred(StringPred::Contains, &args[0], &args[1], budget)
            }
            NativePrimitive::StringEndsWith => {
                eval_string_pred(StringPred::EndsWith, &args[0], &args[1], budget)
            }
            NativePrimitive::ListLength
            | NativePrimitive::ListGet
            | NativePrimitive::ListMap
            | NativePrimitive::ListMapIndexed
            | NativePrimitive::ListFilter
            | NativePrimitive::ListFilterMap
            | NativePrimitive::ListFlatMap
            | NativePrimitive::ListFoldLeft
            | NativePrimitive::ListFoldRight
            | NativePrimitive::ListAny
            | NativePrimitive::ListAll => PrimitiveOutcome::Stop(StopReason::UnknownOp),
        }
    }

    fn list_primitive(&self, module: &str, name: &str) -> Option<NativePrimitive> {
        self.lookup(module, name)
            .filter(|&p| p.of_list() || p == NativePrimitive::ListMap)
    }

    fn list_combinator(
        &self,
        module: &str,
        name: &str,
        lang: &Known<'_>,
    ) -> Option<ListCombinator> {
        let prim = self.lookup(module, name)?;
        if !has_required_roles(prim, module, lang) {
            return None;
        }
        prim.list_combinator()
    }

    fn option_constructors(&self) -> Option<(&Constructor, &Constructor)> {
        self.option.as_ref().map(|(some, none)| (&**some, &**none))
    }
}
