//! What of a program leads to something its environment lacks: a module or
//! package gated out, a facade of one, or a binding only the Effect adapter
//! implements.

use std::collections::HashSet;

use super::CheckOptions;
use super::builtin::BuiltinPreflight;
use super::facades::{
    build_iface_map, item_facade_uses, leading_through, module_facade_uses, names_any,
};
use super::gated::GatedTable;
use super::uses::{ItemUses, Use};
use crate::iface::{Export, Interface, Namespace};
use crate::parallel::parallel;
use crate::project::Compilation;
use crate::project::builtins::builtin_preflight_of;
use crate::project::environment::ResolvedEnvironment;
use crate::source::SourceMap;
use crate::types::{ConName, builtins_of};

pub(super) struct Taint {
    /// The modules gated out.
    pub(super) unavailable: HashSet<String>,
    /// The names of items that lead to something unavailable.
    keys: HashSet<(ConName, ConName)>,
    /// Those items, by module of the compilation and place in it.
    items: HashSet<(usize, usize)>,
}

impl Taint {
    pub(super) fn of(
        compilation: &Compilation,
        sources: &SourceMap,
        by_class: bool,
        env: &ResolvedEnvironment,
    ) -> Self {
        let unavailable = unavailable_modules(compilation, env, by_class);
        let mut taint = Self {
            unavailable,
            keys: HashSet::new(),
            items: HashSet::new(),
        };
        let adapter_missing = lacks_adapter(env);
        // no built-in item reaches one of the project
        taint.spread_builtins(builtin_preflight_of(by_class), adapter_missing);
        taint.spread(compilation, sources, by_class, adapter_missing);
        taint
    }

    fn spread_builtins(&mut self, builtins: &BuiltinPreflight, adapter_missing: bool) {
        let mut left = builtins.available(&self.unavailable);
        loop {
            let before = left.len();
            left.retain(|&at| {
                let tainted = adapter_missing && builtins.needs_adapter(at)
                    || builtins.is_tainted(at, &self.unavailable, &self.keys);
                if tainted {
                    self.keys.extend(builtins.names(at));
                }
                !tainted
            });
            if left.len() == before {
                return;
            }
        }
    }

    fn spread(
        &mut self,
        compilation: &Compilation,
        sources: &SourceMap,
        by_class: bool,
        adapter_missing: bool,
    ) {
        let modules = &compilation.modules;
        let iface_map = build_iface_map(compilation, by_class);
        let facades = leading_through(&iface_map, |name| self.unavailable.contains(name));
        let all: Vec<usize> = (0..modules.len())
            .filter(|&at| !self.unavailable.contains(&modules[at].name))
            .collect();
        // the items that name an unavailable facade, by module
        let through = parallel(&all, |at| {
            let module = &modules[at];
            module.ir.uses();
            if !names_any(module, sources, &facades) {
                return Vec::new();
            }
            let uses = module_facade_uses(module, sources, &iface_map);
            let unavailable = |facade: &String| self.unavailable.contains(facade);
            (module.ir.items.iter().enumerate())
                .filter(|(_, item)| {
                    (item_facade_uses(&uses, item).iter())
                        .any(|u| u.facades.iter().any(unavailable))
                })
                .map(|(i, _)| i)
                .collect()
        });
        let mut left: Vec<(usize, usize, ConName, &ItemUses)> = Vec::new();
        for (&at, through) in all.iter().zip(through) {
            let module = &modules[at];
            let name = ConName::from(module.name.as_str());
            for (i, item) in module.ir.uses().items.iter().enumerate() {
                if adapter_missing && item.adapter || through.contains(&i) {
                    self.add(at, i, name, item);
                } else {
                    left.push((at, i, name, item));
                }
            }
        }
        loop {
            let before = left.len();
            left.retain(|&(at, i, name, item)| {
                let tainted = self.any(&item.uses);
                if tainted {
                    self.add(at, i, name, item);
                }
                !tainted
            });
            if left.len() == before {
                return;
            }
        }
    }

    fn add(&mut self, at: usize, i: usize, module: ConName, item: &ItemUses) {
        self.items.insert((at, i));
        self.keys
            .extend(item.names.iter().map(|&name| (module, name)));
    }

    /// Whether one of `uses` leads to something unavailable.
    pub(super) fn any(&self, uses: &[Use]) -> bool {
        uses.iter().any(|used| match *used {
            Use::Value(module, name) => {
                self.unavailable.contains(module.as_str()) || self.keys.contains(&(module, name))
            }
            Use::Module(module) => self.unavailable.contains(module.as_str()),
        })
    }

    /// Whether item `i` of the module at `at` of the compilation does.
    pub(super) fn has_item(&self, at: usize, i: usize) -> bool {
        self.items.contains(&(at, i))
    }

    pub(super) fn has_name(&self, module: &str, name: &str) -> bool {
        self.keys.contains(&(module.into(), name.into()))
    }

    /// Whether `export` is of an unavailable module, or passes through one.
    pub(super) fn leaves(&self, export: &Export) -> bool {
        self.unavailable.contains(&export.entity.module)
            || export.via.iter().any(|via| self.unavailable.contains(via))
    }

    /// Whether `export` names something unavailable, or leads to it.
    pub(super) fn has_export(&self, export: &Export) -> bool {
        self.leaves(export)
            || export.entity.namespace == Namespace::Value
                && self.has_name(&export.entity.module, &export.entity.name)
    }
}

/// The modules `env` does not satisfy the condition of, their own or that of
/// their package.
fn unavailable_modules(
    compilation: &Compilation,
    env: &ResolvedEnvironment,
    by_class: bool,
) -> HashSet<String> {
    let mut unavailable = HashSet::new();
    for builtin in builtins_of(by_class) {
        if let Some(cond) = &builtin.when
            && !env.matches(cond)
        {
            unavailable.insert(builtin.module.clone());
        }
    }
    for compiled in &compilation.modules {
        let own_ok = compiled
            .interface
            .outline()
            .when
            .as_deref()
            .is_none_or(|cond| env.matches(cond));
        let pkg_cond = match &compiled.package {
            Some(pkg) => compilation.package_when.get(pkg).map(String::as_str),
            None => compilation
                .own_package_when
                .as_ref()
                .map(|(_, c)| c.as_str()),
        };
        let pkg_ok = pkg_cond.is_none_or(|cond| env.matches(cond));
        if !own_ok || !pkg_ok {
            unavailable.insert(compiled.name.clone());
        }
    }
    unavailable
}

/// Whether the walk from the roots of `options` reports nothing: neither an
/// item it starts from nor one a module runs when it loads leads to something
/// unavailable, and no item performs a service left unhandled. It walks no
/// IR; `false` says only that the walk has to tell.
pub(super) fn is_quiet(
    compilation: &Compilation,
    options: &CheckOptions<'_>,
    env: &ResolvedEnvironment,
    taint: &Taint,
    gated: &GatedTable,
) -> bool {
    let named = |name: &str| compilation.modules.iter().find(|m| m.name == name);
    let leads = |interface: Option<&Interface>, name: &str| {
        interface
            .and_then(|interface| interface.find(Namespace::Value, name))
            .is_some_and(|export| taint.has_export(export))
    };
    let entry = |module: &str| {
        let interface = named(module).map(|m| m.interface.outline());
        interface.is_some() && taint.unavailable.contains(module) || leads(interface, "main")
    };
    let runner = |module: &str| {
        let interface = named(module).map(|m| m.interface.outline());
        let builtin = || {
            builtins_of(options.by_class)
                .iter()
                .find(|m| m.module == module)
        };
        taint.unavailable.contains(module) || leads(interface.or_else(builtin), "run")
    };
    if options.entries.iter().any(|(_, module, _)| entry(module))
        || options.runners.iter().any(|r| runner(&r.module))
    {
        return false;
    }
    let library = !options.for_tests && options.entries.is_empty();
    let handled = gated.env_handled_mask(env, options.handles);
    let unhandled = |service: &ConName| gated.bit(service) & !handled != 0;
    let modules = compilation.modules.iter().enumerate();
    !modules
        .filter(|(_, m)| !taint.unavailable.contains(&m.name))
        .any(|(at, m)| {
            let starts = |item: &ItemUses| item.eager || library && item.instance;
            let items = &m.ir.uses().items;
            (items.iter().enumerate()).any(|(i, item)| {
                taint.has_item(at, i) && starts(item)
                    || env.explicit_environment && item.performs.iter().any(unhandled)
            }) || (m.interface.outline().exports.iter())
                .any(|export| taint.leaves(export) || library && taint.has_export(export))
                || m.test && options.for_tests && leads(Some(m.interface.outline()), "tests")
                || (m.ir.exports().host.iter()).any(|host| taint.has_name(&m.name, &host.name))
        })
}

/// Whether bindings only the Effect adapter implements are missing: on the
/// JS runtime without it.
pub(super) fn lacks_adapter(env: &ResolvedEnvironment) -> bool {
    env.tags.contains("js") && !env.tags.contains("effect") && !env.tags.contains("effect-adapter")
}
