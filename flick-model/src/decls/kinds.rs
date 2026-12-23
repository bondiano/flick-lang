//! Index kind declarations, strict-positivity registration, and transparent
//! alias unfolding on [`Decls`].

use std::collections::HashMap;

use flick_core::iface::{Interface, Namespace};
use flick_core::types::{self as fc, Form};

use crate::decls::Decls;
use crate::syntax::{Name, Path};
use crate::translate::types::kind;
use crate::type_let;
use crate::type_let::kinds::{IndexKind, KindDecl, check_positivity};
use crate::types::{Kind, Type};

impl Decls {
    pub fn add_kinds(&mut self, interface: &Interface) {
        let mut record = |module: &str, name: &str, def: &fc::TypeDef| {
            let path = Path::new(module, name);
            let mut params = Vec::new();
            let mut k = &def.kind;
            while let fc::Kind::Arrow(param, result) = k {
                params.push(kind(param).unwrap_or(Kind::Type));
                k = result;
            }
            if let Some(ik) = IndexKind::from_fc(&def.kind) {
                let ik = if matches!(def.form, Form::TypeLet { .. }) {
                    ik.as_functions()
                } else {
                    ik
                };
                self.index_kinds.insert(path.clone(), ik);
            }
            if let Form::Adt { constructors, .. } = &def.form {
                self.erased_witnesses
                    .adts
                    .insert(path.clone(), constructors.clone());
            }
            if let Form::TypeLet { params, .. } = &def.form {
                self.type_let_params.insert(path.clone(), params.len());
            }
            if !params.is_empty() {
                self.params.insert(path, params);
            }
        };
        for export in &interface.exports {
            if export.entity.namespace == Namespace::Type
                && let Some(def) = &export.definition
            {
                record(&export.entity.module, &export.entity.name, def);
            } else if export.entity.namespace == Namespace::Constructor
                && let Some(scheme) = &export.scheme
            {
                self.erased_witnesses.ctors.insert(
                    Path::new(&export.entity.module, &export.entity.name),
                    scheme.clone(),
                );
            }
        }
        for support in &interface.support_types {
            record(
                &support.entity.module,
                &support.entity.name,
                &support.definition,
            );
        }
    }

    pub(super) fn add_kind_declarations(&mut self, interface: &Interface) {
        let mut member_kinds: HashMap<Path, IndexKind> = HashMap::new();
        for export in &interface.exports {
            if export.entity.namespace == Namespace::Type
                && let Some(def) = &export.definition
                && matches!(def.form, Form::KindMember)
                && let Some(ik) = IndexKind::from_fc(&def.kind)
            {
                member_kinds.insert(Path::new(&export.entity.module, &export.entity.name), ik);
            }
        }
        for support in &interface.support_types {
            if matches!(support.definition.form, Form::KindMember)
                && let Some(ik) = IndexKind::from_fc(&support.definition.kind)
            {
                member_kinds.insert(Path::new(&support.entity.module, &support.entity.name), ik);
            }
        }
        let mut declared = Vec::new();
        let all_defs = interface
            .exports
            .iter()
            .filter(|e| e.entity.namespace == Namespace::Type)
            .filter_map(|e| Some((&e.entity, e.definition.as_deref()?)))
            .chain(
                interface
                    .support_types
                    .iter()
                    .map(|s| (&s.entity, &s.definition)),
            );
        for (entity, def) in all_defs {
            let Form::Kind {
                params,
                members,
                member,
            } = &def.form
            else {
                continue;
            };
            let path = Path::new(&entity.module, &entity.name);
            if self.kind_decls.contains_key(&path) {
                continue;
            }
            let param_names: Vec<Name> =
                params.iter().map(|(p, _)| Name::from(p.as_str())).collect();
            let mut decl_members = Vec::with_capacity(members.len());
            for m in members {
                let m_kind = if m == &entity.name {
                    member.as_ref().and_then(IndexKind::from_fc)
                } else {
                    member_kinds.get(&Path::new(&entity.module, m)).cloned()
                };
                if let Some(mk) = m_kind {
                    if m == &entity.name {
                        self.index_kinds.insert(path.clone(), mk.clone());
                    }
                    let (fields, _) = mk.peel_arrows();
                    decl_members.push((Name::from(m.as_str()), fields));
                }
            }
            declared.push(KindDecl {
                path,
                params: param_names,
                members: decl_members,
            });
        }
        if declared.is_empty() {
            return;
        }
        match check_positivity(&declared, &self.kind_strict_params) {
            Ok(flags) => {
                self.kind_strict_params.extend(flags);
                for decl in declared {
                    self.kind_decls.insert(decl.path.clone(), decl);
                }
            }
            Err(errors) => {
                self.kind_positivity_errors.extend(errors);
            }
        }
    }

    /// Expands transparent `type alias` heads until the head is not a transparent alias.
    #[must_use]
    pub fn unfold_transparent(&self, t: &Type) -> Type {
        if self.transparent_aliases.is_empty() {
            return t.clone();
        }
        let mut current = t.clone();
        for _ in 0..64 {
            let mut args = Vec::new();
            let mut head = &current;
            while let Type::App(h, a) = head {
                args.push((**a).clone());
                head = h;
            }
            let Type::Con(path) = head else {
                return current;
            };
            let Some((params, body)) = self.transparent_aliases.get(path) else {
                return current;
            };
            if args.len() < params.len() {
                return current;
            }
            args.reverse();
            let subst: Vec<(Name, Type)> = params
                .iter()
                .cloned()
                .zip(args[..params.len()].iter().cloned())
                .collect();
            let expanded = type_let::substitute(body, &subst);
            current = args[params.len()..]
                .iter()
                .cloned()
                .fold(expanded, Type::app);
        }
        current
    }
}
