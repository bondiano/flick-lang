//! The tables that tell which Go function each `foreign` binding of a package
//! has.

use std::collections::HashMap;
use std::sync::OnceLock;

use flick_backend_support::Known;
use flick_backend_support::opt::eval::NativePrimitive;
use flick_ir::{Binding as IrBinding, Foreign};

use super::foreign::parameters;
use super::foreign_sig::{
    ParsedSig, check_foreign_sig, expected_primitive_binding, parse_typed_sig,
};
use super::go_type::TypeDecls;
use super::shape::Types;

/// The Go functions of `flickrt` that the tables of the implicit packages
/// bind JS exports to, and the Go types each takes and gives.
pub(super) struct Binding {
    pub(super) entry: String,
    pub(super) raw_sig: String,
    pub(super) target: String,
    pub(super) sig: Option<ParsedSig>,
    pub(super) types: Types,
    /// An opt-in Go function returning the remaining Flick stages as Fn.
    stages: Option<usize>,
}

/// The tables by section: an emission looks into few of them.
pub struct Bindings(HashMap<String, Section>);

#[derive(Default)]
struct Section {
    lines: String,
    entries: OnceLock<HashMap<Entry, Binding>>,
}

/// The module of a `Module.binding` override, or none, and an export.
type Entry = (String, String);

impl Bindings {
    /// The tables `texts`, by area: under `[module]` (or `[global Module]`
    /// for a JS global, which may mean different things for different
    /// types), an export (or `Module.binding` override) and its function of
    /// `flickrt`. `*` passes Fiber first; `@N` keeps N stages and returns Fn
    /// for the rest.
    pub fn parse<'t>(texts: impl IntoIterator<Item = &'t str>) -> Bindings {
        let mut sections: HashMap<String, Section> = HashMap::new();
        for text in texts {
            let mut section = sections.entry(String::new()).or_default();
            for line in text.split_inclusive('\n') {
                let header = line.strip_prefix('[').map(str::trim_end);
                match header.and_then(|header| header.strip_suffix(']')) {
                    Some(name) => section = sections.entry(name.to_owned()).or_default(),
                    None => section.lines.push_str(line),
                }
            }
            section.lines.push('\n');
        }
        Bindings(sections)
    }

    /// The Go functions and variables the tables name.
    pub fn targets(&self) -> impl Iterator<Item = &str> {
        let sections = self.0.iter();
        let bindings = sections.flat_map(|(name, section)| section.entries(name).values());
        bindings.map(|binding| {
            binding
                .target
                .trim_start_matches('*')
                .trim_start_matches("flickrt.")
        })
    }

    /// The Go function of the binding `name` of `module` to `export` of
    /// `from`, and the Go types it takes and gives.
    pub fn lookup(
        &self,
        module: &str,
        name: &str,
        from: Option<&str>,
        export: &str,
    ) -> Option<(&str, Types)> {
        self.binding(module, name, from, export)
            .map(|binding| (binding.target.as_str(), binding.types.clone()))
    }

    fn binding(
        &self,
        module: &str,
        name: &str,
        from: Option<&str>,
        export: &str,
    ) -> Option<&Binding> {
        let find = |section: &str, entry: Entry| {
            let (section, found) = self.0.get_key_value(section)?;
            found.entries(section).get(&entry)
        };
        let Some(from) = from else {
            return find(
                &format!("global {module}"),
                (String::new(), name.to_owned()),
            );
        };
        find(from, (module.to_owned(), name.to_owned()))
            .or_else(|| find(from, (String::new(), export.to_owned())))
    }

    pub(super) fn binding_of(
        &self,
        module: &str,
        name: &str,
        binding: &IrBinding,
    ) -> Option<&Binding> {
        match binding {
            IrBinding::Module { from, name: export } => {
                self.binding(module, name, Some(from), export)
            }
            IrBinding::Global { name: export } => self.binding(module, name, None, export),
            IrBinding::Inline(_) => None,
        }
    }

    /// Whether `f` of `module` resolves to an entry with an explicit typed Go signature.
    pub fn has_typed_sig(&self, module: &str, f: &Foreign) -> bool {
        self.binding_of(
            module,
            f.source_name.as_deref().unwrap_or(&f.name),
            &f.binding,
        )
        .is_some_and(|b| b.sig.is_some())
    }

    /// Validates `f`'s resolved typed Go signature (if any) against its Flick `IrType`.
    pub(super) fn validate_foreign(
        &self,
        lang: &Known,
        decls: &TypeDecls,
        module: &str,
        f: &Foreign,
    ) -> Option<String> {
        let bound = self.binding_of(
            module,
            f.source_name.as_deref().unwrap_or(&f.name),
            &f.binding,
        )?;
        let _ = bound.sig.as_ref()?;
        check_foreign_sig(lang, decls, self, module, f, bound).err()
    }

    /// The stages the Go function takes. Most bindings flatten all stages;
    /// an explicit `@N` mounts once and returns Fn for its remaining stages.
    pub fn parameters(&self, module: &str, f: &Foreign) -> usize {
        self.binding_of(
            module,
            f.source_name.as_deref().unwrap_or(&f.name),
            &f.binding,
        )
        .and_then(|binding| binding.stages)
        .unwrap_or_else(|| parameters(f))
    }

    /// The Go types of the function the binding `f` of `module` is bound to.
    pub fn types(&self, module: &str, f: &Foreign) -> Types {
        self.binding_of(
            module,
            f.source_name.as_deref().unwrap_or(&f.name),
            &f.binding,
        )
        .map_or_else(Types::default, |binding| binding.types.clone())
    }

    /// Validates that `f` of `module` resolves in this Go binding table to the
    /// exact audited `flickrt` implementation and ABI expected for `prim`.
    pub fn allows_primitive(&self, module: &str, f: &Foreign, prim: NativePrimitive) -> bool {
        let (expected_target, expected_types) = expected_primitive_binding(prim);
        let Some(binding) = self.binding_of(
            module,
            f.source_name.as_deref().unwrap_or(&f.name),
            &f.binding,
        ) else {
            return false;
        };
        binding.target == expected_target
            && binding.types == expected_types
            && self.parameters(module, f) == prim.arity()
    }
}

impl Section {
    /// The bindings of this section, which is named `module`.
    fn entries(&self, module: &str) -> &HashMap<Entry, Binding> {
        self.entries.get_or_init(|| {
            let mut out = HashMap::new();
            for line in self.lines.lines().map(str::trim) {
                if line.is_empty() || line.starts_with('#') {
                    continue;
                }
                let (export, raw_go) = line.split_once(' ').expect("an export and a Go function");
                let (go, stages) = match raw_go.rsplit_once('@') {
                    Some((go, count)) => {
                        (go, Some(count.parse::<usize>().expect("a staged Go arity")))
                    }
                    None => (raw_go, None),
                };
                let (go, sig, types) = parse_typed_sig(go);
                let target = match go.strip_prefix('*') {
                    Some(go) => format!("*flickrt.{go}"),
                    None => format!("flickrt.{go}"),
                };
                let (owner, name) = (export.rsplit_once('.'))
                    .filter(|_| !module.starts_with("global "))
                    .unwrap_or(("", export));
                let binding = Binding {
                    entry: format!("[{module}] {export}"),
                    raw_sig: raw_go.to_owned(),
                    target,
                    sig,
                    types,
                    stages,
                };
                let earlier = out.insert((owner.to_owned(), name.to_owned()), binding);
                assert!(earlier.is_none(), "`{export}` of `{module}` is bound twice");
            }
            out
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Bindings;

    #[test]
    fn a_section_is_of_every_table_that_names_it() {
        let bindings = Bindings::parse([
            "# of files\n[flick:a]\none One\nB.two Two\n\n[global G]\nx.y Dotted",
            "[flick:a]\nthree *Three\n",
        ]);
        let go = |module, name, from, export| {
            (bindings.lookup(module, name, from, export)).map(|(go, _)| go)
        };
        let a = Some("flick:a");
        assert_eq!(go("A", "f", a, "one"), Some("flickrt.One"));
        assert_eq!(go("A", "f", a, "three"), Some("*flickrt.Three"));
        // an override is of one binding of one module
        assert_eq!(go("B", "two", a, "one"), Some("flickrt.Two"));
        assert_eq!(go("A", "two", a, "two"), None);
        assert_eq!(go("G", "x.y", None, "z"), Some("flickrt.Dotted"));
        assert_eq!(go("A", "f", Some("flick:b"), "one"), None);
        assert_eq!(bindings.targets().count(), 4);
    }
}
