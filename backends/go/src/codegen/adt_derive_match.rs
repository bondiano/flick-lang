//! Cycle-safe structural dictionary verification for derived `Eq`, `Ord`,
//! `Hash`, and `Show` instances on ADTs, `Option`, `List`, records, and tuples.

use std::borrow::Cow;
use std::sync::Arc;

use flick_backend_support::Known;
use flick_ir::{Dict, Lang};

use super::adt::{AdtShape, AdtSlot};
use super::adt_derive::{
    DerivedInstances, class_short_name, dict_matches_ordering, resolve_dict, scalar_lang_name,
    subst_dict,
};
use super::adt_ptr::{PtrAdtGroup, attach_group_adt};
use super::arith::Native;
use super::go_type::{GoType, OptPayload, OptRepr};
use super::record::{RecordShape, RecordSlot};
use super::tuple::{TupleShape, TupleSlot};

pub(super) fn dict_matches_adt(
    dict: &Dict,
    class: Lang,
    shape: &AdtShape,
    lang: &Known,
    derived: &DerivedInstances,
) -> bool {
    let mut seen = Vec::new();
    dict_matches_adt_inner(dict, class, shape, lang, derived, &mut seen, None)
}

fn dict_matches_adt_inner(
    dict: &Dict,
    class: Lang,
    shape: &AdtShape,
    lang: &Known,
    derived: &DerivedInstances,
    seen: &mut Vec<(Dict, AdtShape)>,
    group: Option<&Arc<PtrAdtGroup>>,
) -> bool {
    let Some(resolved) = resolve_dict(dict, class, lang, derived) else {
        return false;
    };
    if seen.iter().any(|(d, s)| d == &resolved && s == shape) {
        return true;
    }
    let active_group = shape.group.as_ref().or(group);
    let shape: Cow<'_, AdtShape> = if shape.variants.is_empty()
        && let Some(g) = active_group
    {
        let mut upgraded = shape.clone();
        attach_group_adt(&mut upgraded, g);
        Cow::Owned(upgraded)
    } else {
        Cow::Borrowed(shape)
    };
    let Dict::Instance { module, name, args } = &resolved else {
        return false;
    };
    if shape.is_result {
        let Some((instances_mod, _)) = lang.get(Lang::Instances) else {
            return false;
        };
        let Some(cls_name) = class_short_name(lang, class) else {
            return false;
        };
        let Some((_, result_name)) = lang.get(Lang::Result) else {
            return false;
        };
        if module != instances_mod
            || args.len() != 2
            || !name.starts_with(&format!("{cls_name} ({result_name} "))
        {
            return false;
        }
        return dict_matches_slot(
            &args[0],
            class,
            &shape.variants[0].fields[0].slot,
            lang,
            derived,
            seen,
            active_group,
        ) && dict_matches_slot(
            &args[1],
            class,
            &shape.variants[1].fields[0].slot,
            lang,
            derived,
            seen,
            active_group,
        );
    }

    let Some(entry) = derived.get(&(module.clone(), name.clone())) else {
        return false;
    };
    if entry.class != class
        || entry.context.len() != args.len()
        || entry.constructors.len() != shape.variants.len()
    {
        return false;
    }
    for ((cm, ct, cn), v) in entry.constructors.iter().zip(&shape.variants) {
        if cm != &shape.module || ct != &shape.name || cn != &v.name {
            return false;
        }
    }
    let mark = seen.len();
    seen.push((resolved.clone(), shape.as_ref().clone()));
    let env: Vec<(&str, &Dict)> = entry
        .context
        .iter()
        .map(String::as_str)
        .zip(args.iter())
        .collect();
    let mut offset = 0usize;
    let mut ok = true;
    'outer: for v in &shape.variants {
        for f in &v.fields {
            let Some(raw) = entry.field_dicts.get(offset) else {
                ok = false;
                break 'outer;
            };
            offset += 1;
            let Some(sub) = subst_dict(raw, &env) else {
                ok = false;
                break 'outer;
            };
            if !dict_matches_slot(&sub, class, &f.slot, lang, derived, seen, active_group) {
                ok = false;
                break 'outer;
            }
        }
    }
    seen.truncate(mark);
    ok && offset == entry.field_dicts.len()
}

pub(super) fn dict_matches_opt(
    dict: &Dict,
    class: Lang,
    repr: &OptRepr,
    lang: &Known,
    derived: &DerivedInstances,
) -> bool {
    let mut seen = Vec::new();
    dict_matches_opt_inner(dict, class, repr, lang, derived, &mut seen, None)
}

fn dict_matches_opt_inner(
    dict: &Dict,
    class: Lang,
    repr: &OptRepr,
    lang: &Known,
    derived: &DerivedInstances,
    seen: &mut Vec<(Dict, AdtShape)>,
    group: Option<&Arc<PtrAdtGroup>>,
) -> bool {
    let Some(resolved) = resolve_dict(dict, class, lang, derived) else {
        return false;
    };
    let Dict::Instance { module, name, args } = &resolved else {
        return false;
    };
    let Some((instances_mod, _)) = lang.get(Lang::Instances) else {
        return false;
    };
    let Some(cls_name) = class_short_name(lang, class) else {
        return false;
    };
    let Some((_, opt_name)) = lang.get(Lang::Option) else {
        return false;
    };
    if module != instances_mod
        || args.len() != 1
        || !name.starts_with(&format!("{cls_name} ({opt_name} "))
    {
        return false;
    }
    let inner_slot = match repr {
        OptRepr::BoolSentinel => AdtSlot::Scalar(Native::Bool),
        OptRepr::Flag(OptPayload::Int) => AdtSlot::Scalar(Native::Int),
        OptRepr::Flag(OptPayload::Float) => AdtSlot::Scalar(Native::Float),
        OptRepr::Flag(OptPayload::String) => AdtSlot::Scalar(Native::String),
        OptRepr::Flag(OptPayload::BigInt) => AdtSlot::Scalar(Native::BigInt),
        OptRepr::Flag(OptPayload::Ordering) => AdtSlot::Ordering,
        OptRepr::Flag(OptPayload::Adt(a)) if !a.contains_value() => AdtSlot::Adt(a.clone()),
        OptRepr::Flag(OptPayload::Record(r)) if !r.contains_value() => {
            AdtSlot::Record((**r).clone())
        }
        OptRepr::Flag(OptPayload::Tuple(t)) if !t.contains_value() => AdtSlot::Tuple(t.clone()),
        OptRepr::Flag(OptPayload::List(elem)) if !elem.contains_value() => {
            AdtSlot::List(elem.clone())
        }
        OptRepr::Flag(OptPayload::Nested(inner)) if !inner.contains_value() => {
            AdtSlot::Opt((**inner).clone())
        }
        OptRepr::RefSentinel | OptRepr::Flag(_) => return false,
    };
    dict_matches_slot(&args[0], class, &inner_slot, lang, derived, seen, group)
}

pub(super) fn dict_matches_list(
    dict: &Dict,
    class: Lang,
    elem: &GoType,
    lang: &Known,
    derived: &DerivedInstances,
) -> bool {
    let mut seen = Vec::new();
    dict_matches_list_inner(dict, class, elem, lang, derived, &mut seen, None)
}

fn dict_matches_list_inner(
    dict: &Dict,
    class: Lang,
    elem: &GoType,
    lang: &Known,
    derived: &DerivedInstances,
    seen: &mut Vec<(Dict, AdtShape)>,
    group: Option<&Arc<PtrAdtGroup>>,
) -> bool {
    let Some(resolved) = resolve_dict(dict, class, lang, derived) else {
        return false;
    };
    let Dict::Instance { module, name, args } = &resolved else {
        return false;
    };
    let Some((instances_mod, _)) = lang.get(Lang::Instances) else {
        return false;
    };
    let Some(cls_name) = class_short_name(lang, class) else {
        return false;
    };
    let Some((_, list_name)) = lang.get(Lang::List) else {
        return false;
    };
    if module != instances_mod
        || args.len() != 1
        || !name.starts_with(&format!("{cls_name} ({list_name} "))
    {
        return false;
    }
    let Some(inner_slot) = adt_slot_of_go_type(elem) else {
        return false;
    };
    dict_matches_slot(&args[0], class, &inner_slot, lang, derived, seen, group)
}

fn adt_slot_of_go_type(gt: &GoType) -> Option<AdtSlot> {
    match gt {
        GoType::Scalar(n) => Some(AdtSlot::Scalar(*n)),
        GoType::Ordering => Some(AdtSlot::Ordering),
        GoType::Opt(r) if !r.contains_value() => Some(AdtSlot::Opt(r.clone())),
        GoType::Record(r) if !r.contains_value() => Some(AdtSlot::Record(r.clone())),
        GoType::Adt(a) if !a.contains_value() => Some(AdtSlot::Adt(Box::new(a.clone()))),
        GoType::Tuple(t) if !t.contains_value() => Some(AdtSlot::Tuple(Box::new(t.clone()))),
        GoType::List(elem) if !elem.contains_value() => Some(AdtSlot::List(elem.clone())),
        GoType::Opt(_)
        | GoType::Record(_)
        | GoType::Adt(_)
        | GoType::Tuple(_)
        | GoType::List(_)
        | GoType::Fun(_) => None,
    }
}

pub(super) fn dict_matches_record(
    dict: &Dict,
    class: Lang,
    rec: &RecordShape,
    lang: &Known,
    derived: &DerivedInstances,
) -> bool {
    let mut seen = Vec::new();
    dict_matches_record_inner(dict, class, rec, lang, derived, &mut seen, None)
}

fn dict_matches_record_inner(
    dict: &Dict,
    class: Lang,
    rec: &RecordShape,
    lang: &Known,
    derived: &DerivedInstances,
    seen: &mut Vec<(Dict, AdtShape)>,
    group: Option<&Arc<PtrAdtGroup>>,
) -> bool {
    let Some(resolved) = resolve_dict(dict, class, lang, derived) else {
        return false;
    };
    let Dict::Structural {
        class: dcls,
        fields,
    } = &resolved
    else {
        return false;
    };
    let Some(cls_name) = class_short_name(lang, class) else {
        return false;
    };
    if dcls != cls_name || fields.len() != rec.fields.len() {
        return false;
    }
    let mut order: Vec<usize> = (0..rec.fields.len()).collect();
    order.sort_by(|&a, &b| {
        rec.fields[a]
            .0
            .encode_utf16()
            .cmp(rec.fields[b].0.encode_utf16())
    });
    for (dict_field, idx) in fields.iter().zip(order) {
        let slot = match &rec.fields[idx].1 {
            RecordSlot::Scalar(n) => AdtSlot::Scalar(*n),
            RecordSlot::Ordering => AdtSlot::Ordering,
            RecordSlot::Record(r) if !r.contains_value() => AdtSlot::Record(r.clone()),
            RecordSlot::Adt(a) if !a.contains_value() => AdtSlot::Adt(Box::new(a.clone())),
            RecordSlot::Tuple(t) if !t.contains_value() => AdtSlot::Tuple(Box::new(t.clone())),
            RecordSlot::List(elem) if !elem.contains_value() => AdtSlot::List(elem.clone()),
            RecordSlot::Value
            | RecordSlot::Record(_)
            | RecordSlot::Adt(_)
            | RecordSlot::Tuple(_)
            | RecordSlot::List(_) => return false,
        };
        if !dict_matches_slot(dict_field, class, &slot, lang, derived, seen, group) {
            return false;
        }
    }
    true
}

pub(super) fn dict_matches_tuple(
    dict: &Dict,
    class: Lang,
    tup: &TupleShape,
    lang: &Known,
    derived: &DerivedInstances,
) -> bool {
    let mut seen = Vec::new();
    dict_matches_tuple_inner(dict, class, tup, lang, derived, &mut seen, None)
}

fn dict_matches_tuple_inner(
    dict: &Dict,
    class: Lang,
    tup: &TupleShape,
    lang: &Known,
    derived: &DerivedInstances,
    seen: &mut Vec<(Dict, AdtShape)>,
    group: Option<&Arc<PtrAdtGroup>>,
) -> bool {
    let Some(resolved) = resolve_dict(dict, class, lang, derived) else {
        return false;
    };
    let Dict::Structural {
        class: dcls,
        fields,
    } = &resolved
    else {
        return false;
    };
    let Some(cls_name) = class_short_name(lang, class) else {
        return false;
    };
    if dcls != cls_name || fields.len() != tup.fields.len() {
        return false;
    }
    for (dict_field, tslot) in fields.iter().zip(&tup.fields) {
        let slot = match tslot {
            TupleSlot::Scalar(n) => AdtSlot::Scalar(*n),
            TupleSlot::Ordering => AdtSlot::Ordering,
            TupleSlot::Opt(r) if !r.contains_value() => AdtSlot::Opt(r.clone()),
            TupleSlot::Record(r) if !r.contains_value() => AdtSlot::Record(r.clone()),
            TupleSlot::Adt(a) if !a.contains_value() => AdtSlot::Adt(a.clone()),
            TupleSlot::Tuple(t) if !t.contains_value() => AdtSlot::Tuple(t.clone()),
            TupleSlot::List(elem) if !elem.contains_value() => AdtSlot::List(elem.clone()),
            TupleSlot::Value
            | TupleSlot::Opt(_)
            | TupleSlot::Record(_)
            | TupleSlot::Adt(_)
            | TupleSlot::Tuple(_)
            | TupleSlot::List(_) => {
                return false;
            }
        };
        if !dict_matches_slot(dict_field, class, &slot, lang, derived, seen, group) {
            return false;
        }
    }
    true
}

fn dict_matches_slot(
    dict: &Dict,
    class: Lang,
    slot: &AdtSlot,
    lang: &Known,
    derived: &DerivedInstances,
    seen: &mut Vec<(Dict, AdtShape)>,
    group: Option<&Arc<PtrAdtGroup>>,
) -> bool {
    match slot {
        AdtSlot::Value => false,
        AdtSlot::Scalar(n) => {
            let Some(resolved) = resolve_dict(dict, class, lang, derived) else {
                return false;
            };
            let Dict::Instance { module, name, args } = &resolved else {
                return false;
            };
            let Some((instances_mod, _)) = lang.get(Lang::Instances) else {
                return false;
            };
            let Some(cls_name) = class_short_name(lang, class) else {
                return false;
            };
            let Some(ty_name) = scalar_lang_name(lang, *n) else {
                return false;
            };
            module == instances_mod && args.is_empty() && name == &format!("{cls_name} {ty_name}")
        }
        AdtSlot::Ordering => dict_matches_ordering(dict, class, lang, derived),
        AdtSlot::Unit => {
            let Some(resolved) = resolve_dict(dict, class, lang, derived) else {
                return false;
            };
            let Dict::Instance { module, name, args } = &resolved else {
                return false;
            };
            let Some((instances_mod, _)) = lang.get(Lang::Instances) else {
                return false;
            };
            let Some(cls_name) = class_short_name(lang, class) else {
                return false;
            };
            let Some((_, unit_name)) = lang.get(Lang::Unit) else {
                return false;
            };
            module == instances_mod && args.is_empty() && name == &format!("{cls_name} {unit_name}")
        }
        AdtSlot::Opt(r) => dict_matches_opt_inner(dict, class, r, lang, derived, seen, group),
        AdtSlot::Record(r) => dict_matches_record_inner(dict, class, r, lang, derived, seen, group),
        AdtSlot::Adt(a) => dict_matches_adt_inner(dict, class, a, lang, derived, seen, group),
        AdtSlot::Tuple(t) => dict_matches_tuple_inner(dict, class, t, lang, derived, seen, group),
        AdtSlot::List(elem) => {
            dict_matches_list_inner(dict, class, elem, lang, derived, seen, group)
        }
    }
}
