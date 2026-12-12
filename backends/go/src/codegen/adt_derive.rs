//! Dictionary verification for compiler-derived and built-in `Eq`, `Ord`,
//! `Hash`, and `Show` instances across closed ADTs, concrete `Result` and
//! `Option` layouts, closed records, concrete tuples, and `Ordering`.
//!
//! Every field and context dictionary is checked against its canonical derived
//! or `Instances` origin so custom user-written instances are never bypassed.

use std::collections::HashMap;

use flick_backend_support::Known;
use flick_ir::{Dict, ItemKind, Lang, Module, STRUCTURAL};

use super::adt::{AdtShape, AdtSlot};
use super::arith::Native;
use super::go_type::{OptPayload, OptRepr};
use super::record::{RecordShape, RecordSlot};
use super::tuple::{TupleShape, TupleSlot, prelude_mod};

/// Recorded metadata for a compiler-derived `Eq`/`Ord`/`Hash`/`Show` instance.
pub(crate) struct DerivedEntry {
    pub(super) class: Lang,
    pub(super) context: Vec<String>,
    pub(super) field_dicts: Vec<Dict>,
    pub(super) constructors: Vec<(String, String, String)>,
    pub(super) supers: Vec<(String, Dict)>,
}

/// All derived `Eq`/`Ord`/`Hash`/`Show` instances across the program, keyed by
/// `(module, instance_name)`.
pub(crate) type DerivedInstances = HashMap<(String, String), DerivedEntry>;

pub(crate) fn derived_instances(modules: &[&Module], lang: &Known) -> DerivedInstances {
    let mut out = DerivedInstances::new();
    for m in modules {
        for item in &m.items {
            let ItemKind::Instance { info, .. } = &item.kind else {
                continue;
            };
            let Some((field_dicts, Some(ctors))) = &info.derived else {
                continue;
            };
            let Some(&class) = STRUCTURAL
                .iter()
                .find(|&&role| lang.is(role, &info.class.0, &info.class.1))
            else {
                continue;
            };
            let constructors = ctors
                .iter()
                .map(|c| (c.module.clone(), c.ty.clone(), c.name.clone()))
                .collect();
            out.insert(
                (m.name.clone(), info.name.clone()),
                DerivedEntry {
                    class,
                    context: info.context.clone(),
                    field_dicts: field_dicts.clone(),
                    constructors,
                    supers: info.supers.clone(),
                },
            );
        }
    }
    out
}

pub(super) fn class_short_name<'a>(lang: &Known<'a>, class: Lang) -> Option<&'a str> {
    lang.get(class).map(|(_, n)| n)
}

fn subst_dict(dict: &Dict, env: &[(&str, &Dict)]) -> Option<Dict> {
    if env.is_empty() {
        return Some(dict.clone());
    }
    match dict {
        Dict::Given(name) => env
            .iter()
            .find(|(k, _)| *k == name)
            .map(|(_, v)| (*v).clone()),
        Dict::Instance { module, name, args } => {
            let args: Option<Vec<Dict>> = args.iter().map(|a| subst_dict(a, env)).collect();
            Some(Dict::Instance {
                module: module.clone(),
                name: name.clone(),
                args: args?,
            })
        }
        Dict::Super { dict, class } => Some(Dict::Super {
            dict: Box::new(subst_dict(dict, env)?),
            class: class.clone(),
        }),
        Dict::Structural { class, fields } => {
            let fields: Option<Vec<Dict>> = fields.iter().map(|f| subst_dict(f, env)).collect();
            Some(Dict::Structural {
                class: class.clone(),
                fields: fields?,
            })
        }
        _ => None,
    }
}

/// Unwraps `Dict::Super` chains when the superclass is a known derived or built-in
/// `Eq` instance.
fn resolve_dict(
    dict: &Dict,
    expected_class: Lang,
    lang: &Known,
    derived: &DerivedInstances,
) -> Option<Dict> {
    match dict {
        Dict::Super { dict: inner, class } => {
            let short = class.rsplit('.').next().unwrap_or(class);
            if class_short_name(lang, expected_class) != Some(short) {
                return None;
            }
            match inner.as_ref() {
                Dict::Instance { module, name, args } => {
                    if let Some(entry) = derived.get(&(module.clone(), name.clone())) {
                        if entry.context.len() != args.len() {
                            return None;
                        }
                        let (_, super_dict) = entry
                            .supers
                            .iter()
                            .find(|(c, _)| c.rsplit('.').next().unwrap_or(c) == short)?;
                        let env: Vec<(&str, &Dict)> = entry
                            .context
                            .iter()
                            .map(String::as_str)
                            .zip(args.iter())
                            .collect();
                        let resolved = subst_dict(super_dict, &env)?;
                        return resolve_dict(&resolved, expected_class, lang, derived);
                    }
                    let instances_mod = lang.get(Lang::Instances)?.0;
                    if module == instances_mod
                        && let Some((_, tail)) = name.split_once(' ')
                    {
                        let target_name = format!("{short} {tail}");
                        let new_args: Option<Vec<Dict>> = args
                            .iter()
                            .map(|a| {
                                resolve_dict(
                                    &Dict::Super {
                                        dict: Box::new(a.clone()),
                                        class: class.clone(),
                                    },
                                    expected_class,
                                    lang,
                                    derived,
                                )
                            })
                            .collect();
                        return Some(Dict::Instance {
                            module: module.clone(),
                            name: target_name,
                            args: new_args?,
                        });
                    }
                    None
                }
                Dict::Structural { fields, .. } => {
                    let new_fields: Option<Vec<Dict>> = fields
                        .iter()
                        .map(|f| {
                            resolve_dict(
                                &Dict::Super {
                                    dict: Box::new(f.clone()),
                                    class: class.clone(),
                                },
                                expected_class,
                                lang,
                                derived,
                            )
                        })
                        .collect();
                    Some(Dict::Structural {
                        class: short.to_owned(),
                        fields: new_fields?,
                    })
                }
                _ => None,
            }
        }
        other => Some(other.clone()),
    }
}

fn scalar_lang_name<'a>(lang: &Known<'a>, n: Native) -> Option<&'a str> {
    let role = match n {
        Native::Int => Lang::Int,
        Native::Float => Lang::Float,
        Native::Bool => Lang::Bool,
        Native::String => Lang::String,
        Native::Int8 => Lang::Int8,
        Native::Int16 => Lang::Int16,
        Native::Int64 => Lang::Int64,
        Native::UInt8 => Lang::UInt8,
        Native::UInt16 => Lang::UInt16,
        Native::UInt32 => Lang::UInt32,
        Native::UInt64 => Lang::UInt64,
        Native::Float32 => Lang::Float32,
        Native::BigInt => Lang::BigInt,
    };
    lang.get(role).map(|(_, name)| name)
}

pub(super) fn dict_matches_ordering(
    dict: &Dict,
    class: Lang,
    lang: &Known,
    derived: &DerivedInstances,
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
    let _ = prelude_mod(lang);
    module == instances_mod && args.is_empty() && name == &format!("{cls_name} Ordering")
}

pub(super) fn dict_matches_adt(
    dict: &Dict,
    class: Lang,
    shape: &AdtShape,
    lang: &Known,
    derived: &DerivedInstances,
) -> bool {
    let Some(resolved) = resolve_dict(dict, class, lang, derived) else {
        return false;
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
        ) && dict_matches_slot(
            &args[1],
            class,
            &shape.variants[1].fields[0].slot,
            lang,
            derived,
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
    let env: Vec<(&str, &Dict)> = entry
        .context
        .iter()
        .map(String::as_str)
        .zip(args.iter())
        .collect();
    let mut offset = 0usize;
    for v in &shape.variants {
        for f in &v.fields {
            let Some(raw) = entry.field_dicts.get(offset) else {
                return false;
            };
            offset += 1;
            let Some(sub) = subst_dict(raw, &env) else {
                return false;
            };
            if !dict_matches_slot(&sub, class, &f.slot, lang, derived) {
                return false;
            }
        }
    }
    offset == entry.field_dicts.len()
}

pub(super) fn dict_matches_opt(
    dict: &Dict,
    class: Lang,
    repr: &OptRepr,
    lang: &Known,
    derived: &DerivedInstances,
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
    dict_matches_slot(&args[0], class, &inner_slot, lang, derived)
}

pub(super) fn dict_matches_list(
    dict: &Dict,
    class: Lang,
    elem: &super::go_type::GoType,
    lang: &Known,
    derived: &DerivedInstances,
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
    dict_matches_slot(&args[0], class, &inner_slot, lang, derived)
}

fn adt_slot_of_go_type(gt: &super::go_type::GoType) -> Option<AdtSlot> {
    use super::go_type::GoType;
    match gt {
        GoType::Scalar(n) => Some(AdtSlot::Scalar(*n)),
        GoType::Ordering => Some(AdtSlot::Ordering),
        GoType::Opt(r) if !r.contains_value() => Some(AdtSlot::Opt(r.clone())),
        GoType::Record(r) if !r.contains_value() => Some(AdtSlot::Record(r.clone())),
        GoType::Adt(a) => Some(AdtSlot::Adt(Box::new(a.clone()))),
        GoType::Tuple(t) if !t.contains_value() => Some(AdtSlot::Tuple(Box::new(t.clone()))),
        GoType::List(elem) if !elem.contains_value() => Some(AdtSlot::List(elem.clone())),
        GoType::Opt(_) | GoType::Record(_) | GoType::Tuple(_) | GoType::List(_) => None,
    }
}

pub(super) fn dict_matches_record(
    dict: &Dict,
    class: Lang,
    rec: &RecordShape,
    lang: &Known,
    derived: &DerivedInstances,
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
            RecordSlot::Adt(a) => AdtSlot::Adt(Box::new(a.clone())),
            RecordSlot::Tuple(t) if !t.contains_value() => AdtSlot::Tuple(Box::new(t.clone())),
            RecordSlot::List(elem) if !elem.contains_value() => AdtSlot::List(elem.clone()),
            RecordSlot::Value
            | RecordSlot::Record(_)
            | RecordSlot::Tuple(_)
            | RecordSlot::List(_) => return false,
        };
        if !dict_matches_slot(dict_field, class, &slot, lang, derived) {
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
            TupleSlot::Adt(a) => AdtSlot::Adt(a.clone()),
            TupleSlot::Tuple(t) if !t.contains_value() => AdtSlot::Tuple(t.clone()),
            TupleSlot::List(elem) if !elem.contains_value() => AdtSlot::List(elem.clone()),
            TupleSlot::Opt(_) | TupleSlot::Record(_) | TupleSlot::Tuple(_) | TupleSlot::List(_) => {
                return false;
            }
        };
        if !dict_matches_slot(dict_field, class, &slot, lang, derived) {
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
) -> bool {
    match slot {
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
        AdtSlot::Opt(r) => dict_matches_opt(dict, class, r, lang, derived),
        AdtSlot::Record(r) => dict_matches_record(dict, class, r, lang, derived),
        AdtSlot::Adt(a) => dict_matches_adt(dict, class, a, lang, derived),
        AdtSlot::Tuple(t) => dict_matches_tuple(dict, class, t, lang, derived),
        AdtSlot::List(elem) => dict_matches_list(dict, class, elem, lang, derived),
    }
}
