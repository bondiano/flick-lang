//! Built-in foreign classification and adapter validation for reviewed primitives.

use std::rc::Rc;

use flick_ir::{
    Adapter, Constructor, Foreign, ForeignMode, ItemKind, Lang, Module, Rep, Retention, Shape,
};

use super::{ListCombinator, NativePrimitive};
use crate::Known;

pub(super) const BIT_INT_PARSE: u32 = 1 << 0;
pub(super) const BIT_STR_LEN: u32 = 1 << 1;
pub(super) const BIT_STR_SLICE: u32 = 1 << 2;
pub(super) const BIT_STR_STARTS: u32 = 1 << 3;
pub(super) const BIT_STR_CONTAINS: u32 = 1 << 4;
pub(super) const BIT_STR_ENDS: u32 = 1 << 5;
pub(super) const BIT_INST_STARTS: u32 = 1 << 6;
pub(super) const BIT_INST_CONTAINS: u32 = 1 << 7;
pub(super) const BIT_LIST_LEN: u32 = 1 << 8;
pub(super) const BIT_LIST_GET: u32 = 1 << 9;
pub(super) const BIT_LIST_MAP: u32 = 1 << 10;
pub(super) const BIT_LIST_MAP_INDEXED: u32 = 1 << 11;
pub(super) const BIT_LIST_FILTER: u32 = 1 << 12;
pub(super) const BIT_LIST_FILTER_MAP: u32 = 1 << 13;
pub(super) const BIT_LIST_FLAT_MAP: u32 = 1 << 14;
pub(super) const BIT_LIST_FOLD_LEFT: u32 = 1 << 15;
pub(super) const BIT_LIST_FOLD_RIGHT: u32 = 1 << 16;
pub(super) const BIT_LIST_ANY: u32 = 1 << 17;
pub(super) const BIT_LIST_ALL: u32 = 1 << 18;

pub(super) fn slot_of(
    module: &str,
    name: &str,
    is_instances: bool,
) -> Option<(u32, NativePrimitive)> {
    match (module, name) {
        ("Int", "parse") => Some((BIT_INT_PARSE, NativePrimitive::IntParse)),
        ("String", "length") => Some((BIT_STR_LEN, NativePrimitive::StringLength)),
        ("String", "slice") => Some((BIT_STR_SLICE, NativePrimitive::StringSlice)),
        ("String", "starts_with") => Some((BIT_STR_STARTS, NativePrimitive::StringStartsWith)),
        ("String", "contains") => Some((BIT_STR_CONTAINS, NativePrimitive::StringContains)),
        ("String", "ends_with") => Some((BIT_STR_ENDS, NativePrimitive::StringEndsWith)),
        ("List", "map_pure") => Some((BIT_LIST_MAP, NativePrimitive::ListMap)),
        ("List.Core", "length") => Some((BIT_LIST_LEN, NativePrimitive::ListLength)),
        ("List.Core", "get") => Some((BIT_LIST_GET, NativePrimitive::ListGet)),
        ("List.Core", "map_indexed") => {
            Some((BIT_LIST_MAP_INDEXED, NativePrimitive::ListMapIndexed))
        }
        ("List.Core", "filter_pure") => Some((BIT_LIST_FILTER, NativePrimitive::ListFilter)),
        ("List.Core", "filter_map_pure") => {
            Some((BIT_LIST_FILTER_MAP, NativePrimitive::ListFilterMap))
        }
        ("List.Core", "flat_map_pure") => Some((BIT_LIST_FLAT_MAP, NativePrimitive::ListFlatMap)),
        ("List.Core", "fold_left_pure") => {
            Some((BIT_LIST_FOLD_LEFT, NativePrimitive::ListFoldLeft))
        }
        ("List.Core", "fold_right") => Some((BIT_LIST_FOLD_RIGHT, NativePrimitive::ListFoldRight)),
        ("List.Core", "any") => Some((BIT_LIST_ANY, NativePrimitive::ListAny)),
        ("List.Core", "all") => Some((BIT_LIST_ALL, NativePrimitive::ListAll)),
        (_, "text_starts_with") if is_instances => {
            Some((BIT_INST_STARTS, NativePrimitive::StringStartsWith))
        }
        (_, "text_contains") if is_instances => {
            Some((BIT_INST_CONTAINS, NativePrimitive::StringContains))
        }
        _ => None,
    }
}

pub(super) fn module_name_count(module: &Module, name: &str) -> usize {
    let mut count = 0_usize;
    for item in &module.items {
        if match &item.kind {
            ItemKind::Foreign(f) => f.name == name,
            ItemKind::Value { name: n, .. } => n == name,
            _ => false,
        } {
            count += 1;
        }
    }
    count
}

pub(super) fn has_required_roles(prim: NativePrimitive, module: &str, lang: &Known<'_>) -> bool {
    if lang.get(Lang::String).is_none() {
        return false;
    }
    let extra_ok = match prim {
        NativePrimitive::IntParse
        | NativePrimitive::StringLength
        | NativePrimitive::StringSlice => lang.get(Lang::Int).is_some(),
        NativePrimitive::StringStartsWith
        | NativePrimitive::StringContains
        | NativePrimitive::StringEndsWith => lang.get(Lang::Bool).is_some(),
        NativePrimitive::ListLength
        | NativePrimitive::ListGet
        | NativePrimitive::ListMapIndexed => {
            lang.get(Lang::Int).is_some() && lang.get(Lang::List).is_some()
        }
        NativePrimitive::ListMap
        | NativePrimitive::ListFlatMap
        | NativePrimitive::ListFoldLeft
        | NativePrimitive::ListFoldRight => lang.get(Lang::List).is_some(),
        NativePrimitive::ListFilter | NativePrimitive::ListAny | NativePrimitive::ListAll => {
            lang.get(Lang::List).is_some() && lang.get(Lang::Bool).is_some()
        }
        NativePrimitive::ListFilterMap => {
            lang.get(Lang::List).is_some()
                && lang.get(Lang::Option).is_some()
                && lang.get(Lang::Some).is_some()
                && lang.get(Lang::None).is_some()
        }
    };
    let options_ok = !prim.optional()
        || (lang.get(Lang::Option).is_some()
            && lang.get(Lang::Some).is_some()
            && lang.get(Lang::None).is_some());
    extra_ok
        && options_ok
        && (matches!(module, "Int" | "String" | "List" | "List.Core")
            || lang.get(Lang::Instances).is_some_and(|(m, _)| m == module))
}

fn expected_combinator_adapter(a: &Adapter, foreign_arity: usize, comb: ListCombinator) -> bool {
    let cb_arity: usize = match comb {
        ListCombinator::MapIndexed | ListCombinator::FoldLeft | ListCombinator::FoldRight => 2,
        ListCombinator::Map
        | ListCombinator::Filter
        | ListCombinator::FilterMap
        | ListCombinator::FlatMap
        | ListCombinator::Any
        | ListCombinator::All => 1,
    };
    let callbacks_ok = a.callbacks.len() == foreign_arity
        && a.callbacks[0] == Some(cb_arity)
        && a.callbacks[1..].iter().all(Option::is_none);
    let expected_args: &[bool] = match comb {
        ListCombinator::FoldLeft | ListCombinator::FoldRight => &[false, true, true],
        _ => &[false, true],
    };
    let expected_result_copy = !matches!(comb, ListCombinator::Any | ListCombinator::All);
    let expected_cb_copy: (&[bool], bool) = match comb {
        ListCombinator::Map | ListCombinator::FilterMap | ListCombinator::FlatMap => {
            (&[true], true)
        }
        ListCombinator::MapIndexed => (&[false, true], true),
        ListCombinator::Filter | ListCombinator::Any | ListCombinator::All => (&[true], false),
        ListCombinator::FoldLeft | ListCombinator::FoldRight => (&[true, true], true),
    };
    let cb_copies_ok = a.copies.callbacks.len() == foreign_arity
        && a.copies.callbacks[0].as_ref().is_some_and(|(args, res)| {
            args.as_slice() == expected_cb_copy.0 && *res == expected_cb_copy.1
        })
        && a.copies.callbacks[1..].iter().all(Option::is_none);
    let shapes_ok = a.shapes.len() == foreign_arity
        && a.shapes[1..].iter().all(|s| matches!(s, Shape::Data))
        && match comb {
            ListCombinator::FilterMap => matches!(
                &a.shapes[0],
                Shape::Fun {
                    args,
                    result,
                    runtime: false,
                    sync: false,
                } if args.len() == 1
                    && matches!(args[0], Shape::Data)
                    && matches!(&**result, Shape::Option(inner) if matches!(**inner, Shape::Data))
            ),
            _ => matches!(a.shapes[0], Shape::Data),
        };
    a.words.is_empty()
        && a.retention == Some(Retention::Call)
        && a.optional.is_empty()
        && a.owned.is_empty()
        && !a.result.nullable
        && !a.result.unit
        && callbacks_ok
        && a.copies.args.as_slice() == expected_args
        && a.copies.result == expected_result_copy
        && cb_copies_ok
        && shapes_ok
        && matches!(a.result_shape, Shape::Data)
}

fn has_expected_adapter(a: &Adapter, foreign_arity: usize, prim: NativePrimitive) -> bool {
    if let Some(comb) = prim.list_combinator() {
        return expected_combinator_adapter(a, foreign_arity, comb);
    }
    let optional = prim.optional();
    let result_shape_ok = if optional {
        matches!(&a.result_shape, Shape::Option(inner) if matches!(**inner, Shape::Data))
    } else {
        matches!(a.result_shape, Shape::Data)
    };
    let retention_ok = match prim {
        NativePrimitive::ListLength => matches!(a.retention, None | Some(Retention::Call)),
        _ => a.retention.is_none(),
    };
    a.words.is_empty()
        && retention_ok
        && a.optional.is_empty()
        && a.owned.is_empty()
        && !a.result.nullable
        && !a.result.unit
        && a.callbacks.len() == foreign_arity
        && a.callbacks.iter().all(Option::is_none)
        && a.copies.args.len() == foreign_arity
        // the list argument, the last, is copied in
        && (a.copies.args.iter().enumerate())
            .all(|(i, &c)| c == (prim.of_list() && i + 1 == foreign_arity))
        && a.copies.result == optional
        && a.copies.callbacks.len() == foreign_arity
        && a.copies.callbacks.iter().all(Option::is_none)
        && a.shapes.len() == foreign_arity
        && a.shapes.iter().all(|s| matches!(s, Shape::Data))
        && result_shape_ok
}

pub(super) fn classify_builtin_foreign(
    module: &str,
    is_instances: bool,
    foreign: &Foreign,
    lang: &Known<'_>,
) -> Option<(u32, NativePrimitive)> {
    if foreign.source_name.is_some()
        || foreign.mode != ForeignMode::Pure
        || foreign.dicts != 0
        || foreign.catch.is_some()
    {
        return None;
    }
    let (bit, prim) = slot_of(module, &foreign.name, is_instances)?;
    let (expected_from, expected_export) = prim.binding();
    if foreign.binding.module_export() != Some((expected_from, expected_export))
        || !has_required_roles(prim, module, lang)
    {
        return None;
    }
    let foreign_arity = prim.foreign_arity();
    if foreign.arity != foreign_arity
        || foreign.stages.len() != prim.arity()
        || foreign.stages.iter().any(|&runtime| runtime)
    {
        return None;
    }
    has_expected_adapter(&foreign.adapter, foreign_arity, prim).then_some((bit, prim))
}

pub(super) fn resolve_option_constructors(
    modules: &[Module],
    is_builtin: &dyn Fn(&str) -> bool,
    lang: &Known<'_>,
) -> Option<(Rc<Constructor>, Rc<Constructor>)> {
    let (opt_mod, opt_name) = lang.get(Lang::Option)?;
    let (some_mod, some_name) = lang.get(Lang::Some)?;
    let (none_mod, none_name) = lang.get(Lang::None)?;
    if some_mod != opt_mod || none_mod != opt_mod || some_name == none_name || !is_builtin(opt_mod)
    {
        return None;
    }
    let owner = modules.iter().find(|m| m.name == opt_mod)?;
    let mut some = None;
    let mut none = None;
    for item in &owner.items {
        let ItemKind::Constructor(c) = &item.kind else {
            continue;
        };
        let (slot, expected_arity) = if c.name == some_name {
            (&mut some, 1)
        } else if c.name == none_name {
            (&mut none, 0)
        } else {
            continue;
        };
        if slot.is_some()
            || c.module != opt_mod
            || c.ty != opt_name
            || c.arity != expected_arity
            || c.rep != Rep::Tagged
            || c.dicts != 0
        {
            return None;
        }
        *slot = Some(Rc::new(c.clone()));
    }
    #[cfg_attr(not(feature = "typed-ir"), allow(unused_mut))]
    let mut some = some?;
    #[cfg_attr(not(feature = "typed-ir"), allow(unused_mut))]
    let mut none = none?;
    #[cfg(feature = "typed-ir")]
    if !some.fields.is_empty()
        && let Some((int_mod, int_name)) = lang.get(Lang::Int)
    {
        let int_ty = flick_ir::TypeRef::new(flick_ir::IrType::Named {
            module: int_mod.to_owned(),
            name: int_name.to_owned(),
            args: Vec::new(),
        });
        let s = Rc::make_mut(&mut some);
        s.fields = vec![int_ty.clone()];
        s.type_args = vec![int_ty.clone()];
        let n = Rc::make_mut(&mut none);
        n.fields.clear();
        n.type_args = vec![int_ty];
    }
    Some((some, none))
}
