//! `deriving Eq, Ord, Hash, Show`: an instance over the fields of every
//! constructor, requiring the class of each type parameter. `Hash` and `Ord`
//! are derived only together with `Eq`, so all of them use the same fields.
//! A class marked `@derive` is derived by its plugin, before checking.

use super::capability::capability_class;
use super::declare::Declared;
use super::solve::Outcome;
use super::{Dict, STRUCTURAL, has_metas, split, which};
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::{self, Entity, Namespace};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::env::{Form, Instance};
use crate::types::gadt::scheme::is_indexed;
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::ty::{Binder, Type};

impl<'n> Checker<'_> {
    pub(super) fn derive(&mut self, decl: &'n Node) -> Vec<Declared<'n>> {
        let clauses: Vec<&Node> = decl
            .nodes()
            .filter(|n| n.kind == K::DerivingClause)
            .collect();
        if clauses.is_empty() {
            return Vec::new();
        }
        let module = self.env.module.clone();
        let Some(name) = self.con_token(decl) else {
            return Vec::new();
        };
        let Some(def) = self.env.type_def(&module, &name).cloned() else {
            return Vec::new();
        };
        let mut kinds = Vec::new();
        let mut kind = def.kind.clone();
        while let Kind::Arrow(param, result) = kind {
            kinds.push(*param);
            kind = *result;
        }
        let params: Vec<Binder> = decl
            .nodes()
            .filter(|n| n.kind == K::TypeParam)
            .filter_map(|p| p.child_tokens().find(|t| t.kind == K::Ident))
            .zip(kinds)
            .map(|(t, kind)| Binder::new(t.text(self.text).to_owned(), kind))
            .collect();
        let mut out = Vec::new();
        let mut generic = false;
        for clause in clauses {
            if clause.has_token(K::ViaKw) {
                out.extend(self.derive_via(decl, clause, &name, &params));
                continue;
            }
            out.extend(self.derive_clause(
                decl,
                clause,
                &module,
                &name,
                &def.form,
                &params,
                &mut generic,
            ));
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn derive_clause(
        &mut self,
        decl: &'n Node,
        clause: &Node,
        module: &str,
        name: &str,
        form: &Form,
        params: &[Binder],
        generic: &mut bool,
    ) -> Vec<Declared<'n>> {
        let span = self.span(clause);
        let classes = self.derived_classes(clause);
        if classes.is_empty() {
            return Vec::new();
        }
        let has_eq = classes.iter().any(|(m, c)| lang::is(Lang::Eq, m, c));
        let Some(fields) = self.fields_of(span, name, form, params) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        // the instance `Generic` of the type, once: named, or for a default
        let names_generic = (classes.iter()).any(|(m, c)| lang::is(Lang::Generic, m, c));
        let mut emitted_generic = *generic || names_generic;
        for (class_module, class) in classes {
            if Self::is_ownership_class(&class_module, &class).is_some()
                || capability_class(&class_module, &class).is_some()
            {
                self.error(
                    codes::C012,
                    span,
                    format!(
                        "`{class}` is derived automatically by the compiler and cannot be listed in `deriving`"
                    ),
                );
                continue;
            }
            if lang::is(Lang::Generic, &class_module, &class) {
                if !*generic {
                    *generic = true;
                    out.extend(self.generic_instance(decl, name, params, span));
                }
                continue;
            }
            let is_default = lang::is(Lang::DefaultClass, &class_module, &class);
            let structural = which(&STRUCTURAL, &class_module, &class).is_some() || is_default;
            if is_default
                && let Form::Adt { constructors, .. } = form
                && constructors.len() != 1
            {
                self.error(
                    codes::C013,
                    span,
                    format!(
                        "cannot derive `Default` for `{name}`: it has {} constructors, so there is no unambiguous default; write `instance Default {name}` by hand",
                        constructors.len()
                    ),
                );
                continue;
            }
            if !structural && !emitted_generic && self.defaults_need_generic(&class_module, &class)
            {
                emitted_generic = true;
                *generic = true;
                out.extend(self.generic_instance(decl, name, params, span));
            }
            if which(&[Lang::Hash, Lang::Ord], &class_module, &class).is_some() && !has_eq {
                self.error(
                    codes::C013,
                    span,
                    format!(
                        "derive `Eq` together with `{class}`, so that both use the same fields"
                    ),
                );
                continue;
            }
            let con = Type::con(&class_module, &class);
            let head = Type::app(
                con.clone(),
                Type::apps(
                    Type::con(module, name),
                    params.iter().map(|p| Type::Var(p.name.clone())),
                ),
            );
            let context = params
                .iter()
                .filter(|p| p.kind == Kind::Type)
                .map(|p| Type::app(con.clone(), Type::Var(p.name.clone())))
                .collect();
            let instance = Instance {
                implicit: false,
                module: module.to_owned(),
                name: self.show_exact(&head),
                vars: params.to_vec(),
                context,
                head,
            };
            if self.admit(&instance, span) {
                out.push(Declared {
                    decl,
                    span,
                    instance,
                    // a class of defaults takes them, as an instance without methods
                    fields: structural.then(|| fields.clone()),
                    generic: None,
                    enumerates: None,
                    via: None,
                });
            }
        }
        out
    }

    /// Whether a default signature of the class needs `Generic`.
    fn defaults_need_generic(&self, module: &str, class: &str) -> bool {
        let generic = |c: &Type| split(c).is_some_and(|((m, n), _)| lang::is(Lang::Generic, m, n));
        self.class_info(module, class).is_some_and(|info| {
            (info.default_sigs.iter()).any(|(_, t)| {
                matches!(t, Type::Forall { constraints, .. } if constraints.iter().any(generic))
            })
        })
    }

    /// The types of the fields of a declaration, which derived instances
    /// cover; `None` after a diagnostic.
    fn fields_of(
        &mut self,
        span: Span,
        name: &str,
        form: &Form,
        params: &[Binder],
    ) -> Option<Vec<Type>> {
        let message = match form {
            Form::Adt { constructors, .. } => {
                let mut fields = Vec::new();
                for c in constructors {
                    let entity = self.env.entity(Namespace::Constructor, c);
                    let scheme = self.env.value(&entity).cloned().unwrap_or(Type::Error);
                    if !is_indexed(&scheme, &self.env.module, name) {
                        fields.extend(self.constructor_fields(c));
                        continue;
                    }
                    // a constructor of a GADT, over the type's parameters
                    match self.indexed_fields(&scheme, name, params) {
                        Ok(more) => fields.extend(more),
                        Err(why) => {
                            let message = format!(
                                "cannot derive instances of `{name}`: its constructor `{c}` {why}; write the instances by hand"
                            );
                            self.error(codes::C013, span, message);
                            return None;
                        }
                    }
                }
                return Some(fields);
            }
            Form::Error => return Some(self.constructor_fields(name)),
            Form::Alias {
                body, opaque: true, ..
            } => return Some(vec![body.clone()]),
            Form::Alias { .. } => format!(
                "`{name}` is a transparent alias: its form already has the structural instances, so there is nothing to derive"
            ),
            _ => format!("`{name}` has no definition to derive instances from"),
        };
        self.error(codes::C013, span, message);
        None
    }

    /// The classes a `deriving` clause names; others are reported.
    fn derived_classes(&mut self, clause: &Node) -> Vec<(String, String)> {
        let mut out = Vec::new();
        let tokens: Vec<_> = clause
            .child_tokens()
            .filter(|t| !matches!(t.kind, K::DerivingKw))
            .collect();
        for path in tokens.split(|t| t.kind == K::Comma) {
            let parts: Vec<&str> = path
                .iter()
                .filter(|t| t.kind != K::Dot)
                .map(|t| t.text(self.text))
                .collect();
            let Some((last, qualifier)) = parts.split_last() else {
                continue;
            };
            let found = self.find_type(clause, &qualifier.join("."), last);
            // the class name has no node of its own: hover and rename find it by its token
            if let (Some((module, _)), Some(token)) = (&found, path.last()) {
                let named = (module.clone(), (*last).to_owned());
                self.typing
                    .type_names
                    .insert((token.start, token.end), named);
            }
            match found {
                // its plugin derived the instance, written after the declaration
                Some((_, def)) if matches!(def.form, Form::Class { derive: true, .. }) => {}
                Some((module, def))
                    if matches!(def.form, Form::Class { .. })
                        && (which(&STRUCTURAL, &module, last).is_some()
                            || lang::is(Lang::DefaultClass, &module, last)) =>
                {
                    out.push((module, (*last).to_owned()));
                }
                // nominal witness types marked `@derive`: derived by their plugin
                Some((module, _)) if self.is_derived_type(&module, last) => {}
                Some((module, _)) if lang::is(Lang::Generic, &module, last) => {
                    out.push((module, (*last).to_owned()));
                }
                Some((module, def)) if of_defaults(&def.form) => {
                    out.push((module, (*last).to_owned()));
                }
                None => {}
                Some((_, def)) => {
                    let message = underivable(last, &def.form);
                    self.error(codes::C013, self.span(clause), message);
                }
            }
        }
        out
    }

    /// Whether `module.name` is a non-class type marked `@derive`.
    fn is_derived_type(&self, module: &str, name: &str) -> bool {
        if module == self.env.module {
            return self.derived.iter().any(|d| d.class == name);
        }
        self.env
            .interface(module)
            .is_some_and(|i| i.tagged(iface::DERIVE, name).is_some())
    }

    /// The field types of a constructor of this module, over the type's parameters.
    pub(crate) fn constructor_fields(&self, constructor: &str) -> Vec<Type> {
        self.entity_fields(&self.env.entity(Namespace::Constructor, constructor))
    }

    /// The field types of a constructor of any module.
    pub(crate) fn entity_fields(&self, constructor: &Entity) -> Vec<Type> {
        let mut ty = match self.env.value(constructor) {
            Some(Type::Forall { body, .. }) => (**body).clone(),
            Some(t) => t.clone(),
            None => return Vec::new(),
        };
        let mut fields = Vec::new();
        while let Type::Fun { param, result, .. } = ty {
            fields.push(*param);
            ty = *result;
        }
        fields
    }

    /// Each field of a derived instance needs the class too; the dictionary
    /// of each field.
    pub(super) fn derived_fields(&mut self, d: &Declared, fields: &[Type]) -> Vec<Dict> {
        let (head, _) = d.instance.head.spine();
        let head = head.clone();
        let class = super::split(&d.instance.head).map(|((_, n), _)| n.to_owned());
        let mut dicts = Vec::new();
        for field in fields {
            let c = Type::app(head.clone(), field.clone());
            let outcome = self.entails(&c, &d.instance.context);
            if let Outcome::Solved(dict) = outcome {
                dicts.push(dict);
                continue;
            }
            if has_metas(field) {
                dicts.push(Dict::Error);
                continue;
            }
            // the field's type as written: its implicit capture row is not
            // part of what the reader declared
            let (bare, _) = self.whnf_captured(field);
            let (shown, class) = (self.show(&bare), class.clone().unwrap_or_default());
            let name = &d.instance.name;
            self.diagnostics.push(
                Diagnostic::error(
                    codes::C013,
                    format!("cannot derive `{name}`: a field of type `{shown}` has no `{class}` instance"),
                    d.span,
                ).with_fix(|| (format!("write `instance {name}` by hand, or wrap the field in a nominal type with its own `{class}`"), Vec::new())),
            );
            return dicts;
        }
        dicts
    }
}

/// Whether a class is derived by its defaults: of one parameter, with a
/// default for each method.
fn of_defaults(form: &Form) -> bool {
    matches!(form, Form::Class { params, methods, defaults, derive: false, .. }
        if params.len() == 1 && methods.iter().all(|m| defaults.contains(m)))
}

/// Why `deriving` gives no instance of the class `name`.
fn underivable(name: &str, form: &Form) -> String {
    let why = match form {
        Form::Class { params, .. } if params.len() != 1 => {
            "it has more than one parameter, and a derived class has one".to_owned()
        }
        Form::Class {
            methods, defaults, ..
        } => {
            let abstract_ = methods.iter().find(|m| !defaults.contains(m));
            format!("`{}` has no default", abstract_.map_or("", String::as_str))
        }
        _ => "it is no class".to_owned(),
    };
    format!(
        "the class `{name}` has no derive: {why}; deriving covers `Eq`, `Ord`, `Hash`, `Show`, `Default`, `Generic`, the classes marked `@derive` and those of one parameter with a default for each method"
    )
}
