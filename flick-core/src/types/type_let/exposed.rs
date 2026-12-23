//! An exposed `type let` is part of its module's contract: an importer
//! reduces its calls from the interface alone. Its kind, and what it
//! reduces to, may name only what the module exposes: a private helper
//! travels with it, but a private kind or type would reach importers that
//! cannot name or match it. It must also reduce outside its module as it
//! does inside: one that sees through an opaque alias of its module would
//! give importers another answer.

use crate::diagnostics::codes;
use crate::iface::{Decl, Interface, Namespace};
use crate::source::Span;
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::kinds::Kind;
use crate::types::ty::{Fun, Index, Type};

impl Checker<'_> {
    /// Reports each exposed `type let` of the module whose kind or result
    /// names a private kind or type, or that opens an opaque alias.
    pub(in crate::types) fn check_exposed_type_lets(&mut self, interface: &Interface) {
        let module = self.env.module.clone();
        let exposed: Vec<&str> = (interface.exports.iter())
            .filter(|e| e.entity.namespace == Namespace::Type && e.entity.module == module)
            .map(|e| e.entity.name.as_str())
            .collect();
        for export in &interface.exports {
            if export.decl != Decl::TypeLet || export.entity.module != module {
                continue;
            }
            let name = &export.entity.name;
            let Some(def) = self.env.type_def(&module, name) else {
                continue;
            };
            let Form::TypeLet { params, .. } = &def.form else {
                continue;
            };
            let call = Type::Index(Box::new(Index::Apply {
                fun: Fun::Let {
                    module: module.clone(),
                    name: name.clone(),
                },
                args: (0..params.len())
                    .map(|i| Type::Var(format!("${i}")))
                    .collect(),
            }));
            let result = self.reduce_calls(&call);
            let private = |other: &str| {
                !exposed.contains(&other)
                    && self.env.type_def(&module, other).is_some_and(|d| {
                        !matches!(
                            d.form,
                            Form::TypeLet { .. } | Form::Alias { opaque: false, .. }
                        )
                    })
            };
            let mut named = Vec::new();
            kind_names(&def.kind, &module, &mut named);
            result.contains(&mut |t| {
                if let Type::Con { module: m, name } = t
                    && *m == module
                {
                    named.push(name.to_string());
                }
                false
            });
            let at = export.at.map_or_else(
                || Span::new(self.file, 0, 0),
                |[start, end]| Span::new(self.file, start, end),
            );
            if let Some(hidden) = named.iter().find(|n| private(n)) {
                self.error(
                    codes::T105,
                    at,
                    format!(
                        "`{name}` is exposed, but its kind or what it reduces to names the private `{hidden}`: expose `{hidden}` too, or keep `{name}` private"
                    ),
                );
            } else if self.sealed_reduction(&call) != result {
                self.error(
                    codes::T105,
                    at,
                    format!(
                        "`{name}` reduces to another type outside its module: it sees through an opaque alias of the module, which importers cannot"
                    ),
                );
            }
        }
    }

    /// `call` reduced as an importer reduces it: each opaque alias of the
    /// module nominal, as its interface shows it.
    fn sealed_reduction(&mut self, call: &Type) -> Type {
        let opaque: Vec<(String, Form)> = (self.env.own_types())
            .filter(|(_, d)| matches!(d.form, Form::Alias { opaque: true, .. }))
            .map(|(name, d)| (name.to_owned(), d.form.clone()))
            .collect();
        if opaque.is_empty() {
            return self.reduce_calls(call);
        }
        let nominal = Form::Nominal {
            literals: Vec::new(),
            hidden: false,
        };
        for (name, _) in &opaque {
            if let Some(def) = self.env.type_def_mut(name) {
                def.form = nominal.clone();
            }
        }
        let sealed = self.reduce_calls(call);
        for (name, form) in opaque {
            if let Some(def) = self.env.type_def_mut(&name) {
                def.form = form;
            }
        }
        sealed
    }
}

/// The kinds of `module` a kind names.
fn kind_names(kind: &Kind, module: &str, out: &mut Vec<String>) {
    match kind {
        Kind::Named { module: m, name } if m == module => out.push(name.clone()),
        other => {
            for part in other.parts() {
                kind_names(part, module, out);
            }
        }
    }
}
