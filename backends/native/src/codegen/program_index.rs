//! O(log N) immutable program lookup index shared across all CGUs via `Rc`.
//!
//! Eliminates repeated O(modules * items) linear scans over `Program.modules`
//! for nominal type declarations, enum classifiers, foreign bindings, globals,
//! and foreign arities.

use std::collections::{HashMap, HashSet};

use flick_ir::{Binding, EnumLit, Foreign, IrType, ItemKind, Program, Rep, TypeDecl};

/// Pre-indexed metadata tables over an immutable [`Program`].
#[derive(Debug, Default)]
pub(crate) struct ProgramIndex {
    types: HashMap<String, HashMap<String, (usize, usize)>>,
    payload_free_enums: HashMap<String, HashSet<String>>,
    string_lit_enums: HashMap<String, HashSet<String>>,
    foreign_items: HashMap<String, HashMap<String, (usize, usize)>>,
    foreign_bindings: HashMap<String, HashMap<String, (String, String)>>,
    foreign_globals: HashMap<String, HashMap<String, String>>,
    foreign_arities: HashMap<String, HashMap<String, usize>>,
}

impl ProgramIndex {
    #[must_use]
    pub(crate) fn build(program: &Program) -> Self {
        let mut idx = Self::default();
        for (mi, m) in program.modules.iter().enumerate() {
            let mut tmap = HashMap::new();
            let mut pfe = HashSet::new();
            let mut sle = HashSet::new();
            for (ti, td) in m.types.iter().enumerate() {
                tmap.insert(td.name.clone(), (mi, ti));
                if !td.error && !td.constructors.is_empty() {
                    if td.constructors.iter().all(|c| {
                        c.fields.is_empty()
                            && c.constraints.is_empty()
                            && !matches!(c.rep, Rep::Literal(EnumLit::String(_)))
                    }) {
                        pfe.insert(td.name.clone());
                    }
                    if td
                        .constructors
                        .iter()
                        .all(|c| matches!(c.rep, Rep::Literal(EnumLit::String(_))))
                    {
                        sle.insert(td.name.clone());
                    }
                }
            }
            if !tmap.is_empty() {
                idx.types.insert(m.name.clone(), tmap);
            }
            if !pfe.is_empty() {
                idx.payload_free_enums.insert(m.name.clone(), pfe);
            }
            if !sle.is_empty() {
                idx.string_lit_enums.insert(m.name.clone(), sle);
            }

            let mut fitems = HashMap::new();
            let mut fbinds = HashMap::new();
            let mut fglobs = HashMap::new();
            let mut farits = HashMap::new();
            for (ii, item) in m.items.iter().enumerate() {
                if let ItemKind::Foreign(f) = &item.kind {
                    fitems.insert(f.name.clone(), (mi, ii));
                    if let Some((fm, fn_name)) = f.binding.module_export() {
                        fbinds.insert(f.name.clone(), (fm.to_owned(), fn_name.to_owned()));
                    } else if let Binding::Global { name: g } = &f.binding {
                        fglobs.insert(f.name.clone(), g.clone());
                    }
                    if let Some(arity) = compute_foreign_arity(f) {
                        farits.insert(f.name.clone(), arity);
                    }
                }
            }
            if !fitems.is_empty() {
                idx.foreign_items.insert(m.name.clone(), fitems);
            }
            if !fbinds.is_empty() {
                idx.foreign_bindings.insert(m.name.clone(), fbinds);
            }
            if !fglobs.is_empty() {
                idx.foreign_globals.insert(m.name.clone(), fglobs);
            }
            if !farits.is_empty() {
                idx.foreign_arities.insert(m.name.clone(), farits);
            }
        }
        idx
    }

    #[must_use]
    pub(crate) fn find_type_decl<'p>(
        &self,
        program: &'p Program,
        module: &str,
        name: &str,
    ) -> Option<&'p TypeDecl> {
        let &(mi, ti) = self.types.get(module)?.get(name)?;
        program.modules.get(mi)?.types.get(ti)
    }

    #[must_use]
    pub(crate) fn is_payload_free_enum(&self, module: &str, name: &str) -> bool {
        self.payload_free_enums
            .get(module)
            .is_some_and(|s| s.contains(name))
    }

    #[must_use]
    pub(crate) fn is_string_literal_enum(&self, module: &str, name: &str) -> bool {
        self.string_lit_enums
            .get(module)
            .is_some_and(|s| s.contains(name))
    }

    #[must_use]
    pub(crate) fn lookup_foreign_binding(&self, module: &str, name: &str) -> Option<(&str, &str)> {
        let (fm, fn_name) = self.foreign_bindings.get(module)?.get(name)?;
        Some((fm.as_str(), fn_name.as_str()))
    }

    #[must_use]
    pub(crate) fn lookup_foreign_global(&self, module: &str, name: &str) -> Option<&str> {
        self.foreign_globals
            .get(module)?
            .get(name)
            .map(String::as_str)
    }

    #[must_use]
    pub(crate) fn declared_foreign_arity(&self, module: &str, name: &str) -> Option<usize> {
        self.foreign_arities.get(module)?.get(name).copied()
    }

    #[must_use]
    pub(crate) fn find_foreign<'p>(
        &self,
        program: &'p Program,
        module: &str,
        name: &str,
    ) -> Option<&'p Foreign> {
        let &(mi, ii) = self.foreign_items.get(module)?.get(name)?;
        match &program.modules.get(mi)?.items.get(ii)?.kind {
            ItemKind::Foreign(f) => Some(f),
            _ => None,
        }
    }
}

fn compute_foreign_arity(f: &Foreign) -> Option<usize> {
    if !f.stages.is_empty() {
        // An effectful foreign executes at its first effectful arrow; any
        // trailing stages belong to the function value it returns (e.g.
        // `Http.Router.router : Config -> List Route ->{Alloc} Handler`).
        if let Some(first_eff) = f.stages.iter().position(|&is_eff| is_eff) {
            return Some(first_eff + 1);
        }
        return Some(f.stages.len());
    }
    let mut cur = f.ty.as_ref()?;
    let mut n = 0usize;
    loop {
        match &**cur {
            IrType::Forall { body, .. } => cur = body,
            IrType::Fun { result, .. } => {
                n += 1;
                cur = result;
            }
            _ => break,
        }
    }
    (n > 0).then_some(n)
}
