//! Dictionary metadata and superclass resolution for compiler-derived and
//! built-in `Eq`, `Ord`, `Hash`, and `Show` instances.
//!
//! Every field and context dictionary is checked against its canonical derived
//! or `Instances` origin so custom user-written instances are never bypassed.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use flick_backend_support::Known;
use flick_backend_support::reach::Key;
use flick_ir::{Dict, Item, ItemKind, Lang, Module, STRUCTURAL};

pub(super) use super::adt_derive_match::{
    dict_matches_adt, dict_matches_list, dict_matches_opt, dict_matches_record, dict_matches_tuple,
};
use super::arith::Native;
use super::around::Around;
use super::tuple::prelude_mod;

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
#[derive(Default)]
pub(crate) struct DerivedInstances<'a> {
    known: RefCell<HashMap<Key, Option<Rc<DerivedEntry>>>>,
    /// What knows the instances that were not asked for yet.
    around: Option<(Rc<dyn Around + 'a>, &'a Known<'a>)>,
}

impl<'a> DerivedInstances<'a> {
    /// The instances `around` a module.
    pub(crate) fn among(around: Rc<dyn Around + 'a>, lang: &'a Known<'a>) -> Self {
        Self {
            around: Some((around, lang)),
            ..Self::default()
        }
    }

    pub(super) fn get(&self, key: &Key) -> Option<Rc<DerivedEntry>> {
        if let Some(known) = self.known.borrow().get(key) {
            return known.clone();
        }
        let (around, lang) = self.around.as_ref()?;
        let item = around.item(&key.0, &key.1);
        let entry = item.and_then(|item| derived_entry(item, lang)).map(Rc::new);
        self.known.borrow_mut().insert(key.clone(), entry.clone());
        entry
    }
}

pub(crate) fn derived_instances<'a>(modules: &[&Module], lang: &Known) -> DerivedInstances<'a> {
    let mut known = HashMap::new();
    for m in modules {
        for item in &m.items {
            if let (ItemKind::Instance { info, .. }, Some(entry)) =
                (&item.kind, derived_entry(item, lang))
            {
                let key = (m.name.clone(), info.name.clone());
                known.insert(key, Some(Rc::new(entry)));
            }
        }
    }
    DerivedInstances {
        known: RefCell::new(known),
        around: None,
    }
}

fn derived_entry(item: &Item, lang: &Known) -> Option<DerivedEntry> {
    let ItemKind::Instance { info, .. } = &item.kind else {
        return None;
    };
    let Some((field_dicts, Some(ctors))) = &info.derived else {
        return None;
    };
    let mut structural = STRUCTURAL.iter();
    let class = *structural.find(|&&role| lang.is(role, &info.class.0, &info.class.1))?;
    Some(DerivedEntry {
        class,
        context: info.context.clone(),
        field_dicts: field_dicts.clone(),
        constructors: (ctors.iter())
            .map(|c| (c.module.clone(), c.ty.clone(), c.name.clone()))
            .collect(),
        supers: info.supers.clone(),
    })
}

pub(super) fn class_short_name<'a>(lang: &Known<'a>, class: Lang) -> Option<&'a str> {
    lang.get(class).map(|(_, n)| n)
}

pub(super) fn subst_dict(dict: &Dict, env: &[(&str, &Dict)]) -> Option<Dict> {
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
pub(super) fn resolve_dict(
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

pub(super) fn scalar_lang_name<'a>(lang: &Known<'a>, n: Native) -> Option<&'a str> {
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
