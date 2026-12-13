impl Checker<'_> {
    fn dictionary_type_name(&self, qualifier: &str) -> Option<(Type, Kind)> {
        if let Some((alias, member)) = qualifier.rsplit_once('.')
            && let Some(opened) = self.opened_modules.iter().rev().find(|m| m.alias == alias)
            && let Some((_, Type::Con { module, name }, kind)) =
                opened.types.iter().find(|(name, _, _)| name == member)
        {
            let mut result = kind;
            while let Kind::Arrow(_, inner) = result {
                result = inner;
            }
            if *result == Kind::Constraint
                && self
                    .env
                    .type_def(module, name)
                    .is_some_and(|definition| matches!(definition.form, Form::Class { .. }))
            {
                return Some((
                    Type::con(module, &format!("{name}$Dict")),
                    as_value_kind(kind.clone()),
                ));
            }
        }
        let local_class = self
            .contract_types
            .iter()
            .rev()
            .find(|(local, _, _)| local == qualifier)
            .map(|(_, ty, kind)| (ty.clone(), kind.clone()));
        let class = local_class.or_else(|| match self.env.find_type(qualifier) {
            Found::Entity(entity) => self
                .env
                .type_def(&entity.module, &entity.name)
                .map(|def| (Type::con(&entity.module, &entity.name), def.kind.clone())),
            _ => None,
        });
        match class? {
            (Type::Var(name), kind) => {
                Some((Type::Var(format!("{name}$Dict")), as_value_kind(kind)))
            }
            (Type::Con { module, name }, kind)
                if self
                    .env
                    .type_def(&module, &name)
                    .is_some_and(|def| matches!(def.form, Form::Class { .. })) =>
            {
                Some((
                    Type::con(&module, &format!("{name}$Dict")),
                    as_value_kind(kind),
                ))
            }
            _ => None,
        }
    }

    /// A type variable, `none`, or a type constructor by its (qualified) name.
    pub(super) fn type_name(&mut self, node: &Node, free: Free) -> Option<(Type, Kind)> {
        let tokens: Vec<_> = node.child_tokens().filter(|t| t.kind != K::Dot).collect();
        let first = tokens.first()?;
        match first.kind {
            K::NoneKw => return Some((Type::empty_row(), self.kinds.fresh())),
            K::String => {
                let label = literal::string_value(first.text(self.text));
                return Some((Type::Symbol(label), Kind::Symbol));
            }
            K::Ident => {
                let name = first.text(self.text);
                if let Some(v) = self.cx.tyvars.iter().rev().find(|v| v.name == name) {
                    return Some((v.ty.clone(), v.kind.clone()));
                }
                let ambient = self
                    .annotation_contexts
                    .last()
                    .cloned()
                    .unwrap_or_else(|| self.store.lexical_context());
                let kind = self.kinds.fresh_in(&ambient);
                let ty = match free {
                    Free::Quantify => Type::Var(name.to_owned()),
                    Free::Fresh => self.store.fresh_of_in(&kind, &ambient),
                    Free::Reject => {
                        self.error(
                            codes::T001,
                            self.span(node),
                            format!("unknown type variable `{name}`: declare it as a parameter"),
                        );
                        return None;
                    }
                };
                self.cx.tyvars.push(TyVar {
                    name: name.to_owned(),
                    ty: ty.clone(),
                    kind: kind.clone(),
                });
                return Some((ty, kind));
            }
            _ => {}
        }
        let parts: Vec<&str> = tokens.iter().map(|t| t.text(self.text)).collect();
        let (name, qualifier) = parts.split_last()?;
        let qualifier = qualifier.join(".");
        if *name == "Dict"
            && !qualifier.is_empty()
            && let Some(dictionary) = self.dictionary_type_name(&qualifier)
        {
            return Some(dictionary);
        }
        if let Some(opened) = self
            .opened_modules
            .iter()
            .rev()
            .find(|opened| opened.alias == qualifier)
        {
            if let Some((_, ty, kind)) = opened.types.iter().find(|(member, _, _)| member == name) {
                return Some((ty.clone(), kind.clone()));
            }
            self.error(
                codes::T001,
                self.span(node),
                format!("opened module `{qualifier}` has no type `{name}`"),
            );
            return None;
        }
        if qualifier.is_empty()
            && let Some((_, ty, kind)) = self
                .contract_types
                .iter()
                .rev()
                .find(|(local, _, _)| local == name)
        {
            return Some((ty.clone(), kind.clone()));
        }
        if let Some(found) = self.builtin_index(&qualifier, name) {
            return Some(found);
        }
        let (module, def) = self.find_type(node, &qualifier, name)?;
        let named = (module.clone(), (*name).to_owned());
        self.typing
            .type_names
            .insert((node.range().0, node.range().1), named);
        let ty = if let Some((_, service)) = self.service_module(&qualifier, name) {
            Type::con(&module, &format!("{service}.{name}"))
        } else {
            Type::con(&module, name)
        };
        self.named_type(node, name, ty, def)
    }

    /// A type-level name as a type of its kind, fresh for each use of a
    /// declaration that quantifies; a kind or a `type let` is reported.
    fn named_type(
        &mut self,
        node: &Node,
        name: &str,
        ty: Type,
        def: super::env::TypeDef,
    ) -> Option<(Type, Kind)> {
        let kind = match def.form {
            Form::Kind {
                member: Some(kind), ..
            } => kind,
            Form::Kind { .. } => {
                self.error(
                    codes::T002,
                    self.span(node),
                    format!("`{name}` is a kind, not a type"),
                );
                return None;
            }
            Form::TypeLet { .. } => {
                let Type::Con { module, .. } = ty else {
                    return None;
                };
                let fun = Fun::Let {
                    module,
                    name: name.to_owned(),
                };
                return Some((function(fun), self.kinds.instantiate(&def.kind)));
            }
            _ => def.kind,
        };
        // the operations of the core library on records, functions whose
        // arrows are applicable, and its lists of labels
        let kind = match &ty {
            Type::Con { module, name } if lang::table().row_operation(module, name).is_some() => {
                kind.as_functions()
            }
            _ => kind,
        };
        let ty = match &ty {
            Type::Con { module, name } => match lang::table().row_operation(module, name) {
                Some(op) => function(Fun::Builtin(Builtin::Row(op))),
                None if lang::is(Lang::RowNil, module, name) => {
                    Type::Index(Box::new(Index::List(Vec::new())))
                }
                None if lang::is(Lang::RowCons, module, name) => function(Fun::Builtin(Builtin::Cons)),
                None => ty,
            },
            _ => ty,
        };
        Some((ty, self.kinds.instantiate(&kind)))
    }

    /// The definition of a type-level name; `None` after a diagnostic or
    /// for a name from a module that could not be checked.
    pub fn find_type(
        &mut self,
        node: &Node,
        qualifier: &str,
        name: &str,
    ) -> Option<(String, super::env::TypeDef)> {
        let module = if qualifier.is_empty() {
            match self.env.find(Namespace::Type, name) {
                Found::Entity(e) => e.module,
                Found::Unknown => return None,
                Found::Missing => {
                    self.error_guess(
                        codes::T001,
                        self.name_span(node),
                        format!("unknown type `{name}`"),
                        |this| closest(name, this.env.names(Namespace::Type)).map(str::to_owned),
                    );
                    return None;
                }
            }
        } else if let Some((module, service)) = self.service_module(qualifier, name) {
            let def = self
                .env
                .type_def(&module, &format!("{service}.{name}"))?
                .clone();
            return Some((module, def));
        } else {
            let Some((_, interface)) = self.env.qualified_module(qualifier) else {
                self.error_guess(
                    codes::T001,
                    self.name_span(node),
                    super::qualified::unknown_module(qualifier),
                    |this| {
                        closest(qualifier, this.env.qualifier_names())
                            .map(|g| format!("{g}.{name}"))
                    },
                );
                return None;
            };
            let interface = interface?;
            let Some(export) = interface.find(Namespace::Type, name) else {
                self.error_guess(
                    codes::T001,
                    self.name_span(node),
                    format!("`{qualifier}` does not export type `{name}`"),
                    |this| {
                        let (_, Some(interface)) = this.env.qualified_module(qualifier)? else {
                            return None;
                        };
                        let types = interface
                            .exports
                            .iter()
                            .filter(|e| e.entity.namespace == Namespace::Type);
                        closest(name, types.map(|e| e.entity.name.as_str()))
                            .map(|g| format!("{qualifier}.{g}"))
                    },
                );
                return None;
            };
            export.entity.module.clone()
        };
        let def = self.env.type_def(&module, name)?.clone();
        Some((module, def))
    }

    /// The module and the name of the service `S` in `S.Impl` or `M.S.Impl`:
    /// a service in scope wins over a module of its name, as it does for
    /// `S.operation`.
    fn service_module(&self, qualifier: &str, name: &str) -> Option<(String, String)> {
        if name != "Impl" {
            return None;
        }
        let Found::Entity(entity) = self.env.find_type(qualifier) else {
            return None;
        };
        matches!(
            self.env
                .type_def(&entity.module, &entity.name)
                .map(|d| &d.form),
            Some(Form::Service { .. })
        )
        .then_some((entity.module, entity.name))
    }

    pub fn constraints(&mut self, node: &Node, free: Free) -> Vec<Type> {
        self.constraints_in(node, free, true)
    }

    /// Class superclass constraints, where quantified `(forall ... => H)` forms
    /// are permitted.
    pub(in crate::types) fn superclass_constraints(
        &mut self,
        node: &Node,
        free: Free,
    ) -> Vec<Type> {
        self.constraints_in(node, free, true)
    }

    /// GADT constructor held constraints, where quantified constraints are
    /// rejected.
    pub(in crate::types) fn gadt_constraints(&mut self, node: &Node, free: Free) -> Vec<Type> {
        self.constraints_in(node, free, false)
    }

    fn constraints_in(&mut self, node: &Node, free: Free, allow_quantified: bool) -> Vec<Type> {
        match node.kind {
            K::TupleType => node
                .nodes()
                .flat_map(|c| self.single_constraint(c, free, allow_quantified))
                .collect(),
            K::ParenType => node
                .nodes()
                .flat_map(|c| self.constraints_in(c, free, allow_quantified))
                .collect(),
            _ => self.single_constraint(node, free, allow_quantified),
        }
    }

    fn single_constraint(&mut self, node: &Node, free: Free, allow_quantified: bool) -> Vec<Type> {
        let ty = self.ty(node, &Kind::Constraint, free);
        if !allow_quantified && matches!(ty, Type::Forall { .. }) {
            let shown = self.show_exact(&ty);
            self.error(
                codes::T002,
                self.span(node),
                format!("quantified constraint `{shown}` is not allowed on a GADT constructor"),
            );
            return vec![Type::Error];
        }
        vec![ty]
    }
}

/// A type-level function before its arguments.
fn function(fun: Fun) -> Type {
    Type::Index(Box::new(Index::Apply {
        fun,
        args: Vec::new(),
    }))
}
