struct UnpackedValue {
    body: Type,
    binder: String,
    scope: Scope,
}

impl super::Checker<'_> {
    #[allow(clippy::too_many_lines)]
    pub(super) fn unpack_module(&mut self, node: &Node) -> Type {
        let mut children = node.nodes();
        let Some(source) = children.next() else {
            return Type::Error;
        };
        let Some(body) = children.find(|n| n.kind == K::Block) else {
            return Type::Error;
        };
        let Some(alias) = node.child_tokens().find(|t| t.kind == K::Con) else {
            return Type::Error;
        };
        let alias = alias.text(self.text).to_owned();
        let mut tokens = node.child_tokens();
        let payload = tokens
            .find(|t| t.kind == K::Comma)
            .and_then(|_| tokens.find(|t| t.kind == K::Ident));
        let witness = self.fresh_module_witness();
        let Some((signature, opened_value)) =
            self.unpacked_signature(node, source, payload.is_some(), &witness)
        else {
            return Type::Error;
        };
        let Type::Con { module, name } = &signature else {
            self.error(
                codes::T002,
                self.span(source),
                "`unpack` requires a named `type module` contract",
            );
            return Type::Error;
        };
        let Some(def) = self.env.type_def(module, name) else {
            self.error(
                codes::T001,
                self.span(source),
                format!("module contract `{module}.{name}` is not available here"),
            );
            return Type::Error;
        };
        let Form::ModuleContract { requirements } = &def.form else {
            self.error(
                codes::T002,
                self.span(source),
                format!("`{module}.{name}` is not a `type module` contract"),
            );
            return Type::Error;
        };
        let requirements = requirements.clone();
        let issued = match self.materialize_existential_witness(&signature, &witness) {
            Ok(view) => view,
            Err(message) => {
                self.error(codes::P010, self.span(source), message);
                return Type::Error;
            }
        };
        self.with_lexical_witness(&witness, |this, opened| {
            let opened_value = opened_value
                .as_ref()
                .map(|value| lexical::open_type(&value.body, &value.binder, value.scope, opened));
            let view = issued.view();
            let requirements = super::ModuleSignature::instantiate_members(&requirements, view);
            let bindings = Self::witness_bindings(issued.signature(), view, &alias);
            let subst: Vec<_> = bindings
                .first()
                .into_iter()
                .flat_map(|opened| &opened.types)
                .map(|(name, ty, _)| (name.clone(), ty.clone()))
                .collect();
            let local_mark = this.classes.local.len();
            for requirement in &requirements {
                if let ModuleRequirement::Dictionary { head, from } = requirement {
                    this.classes.local.push((
                        head.substitute(&subst),
                        super::Dict::Opened {
                            binder: alias.clone(),
                            field: from.clone(),
                        },
                    ));
                }
            }
            let module_mark = this.opened_modules.len();
            this.opened_modules.extend(bindings);
            let value_mark = this.cx.locals.len();
            if let (Some(payload), Some(value)) = (payload, opened_value) {
                this.push_local(payload.text(this.text), payload.start, value);
            }
            let result = this.block(body, None);
            let result = this.resolved_witness_type(&result);
            this.cx.locals.truncate(value_mark);
            this.opened_modules.truncate(module_mark);
            this.classes.local.truncate(local_mark);
            if this.witness_escapes(&result, &witness) {
                this.typing.existential_unpacks.insert(node.range());
                let closed = Scope::default();
                Type::Exists {
                    scope: closed,
                    binder: alias.clone(),
                    contract: Box::new(Type::con(module, name)),
                    body: Box::new(lexical::close_type(&result, opened, &alias, closed)),
                }
            } else {
                let mut outer = this.store.lexical_context();
                outer.pop();
                if let Ok(result) = this.restrict_lexical_result(&result, &outer) {
                    result
                } else {
                    this.error(
                        codes::T003,
                        this.span(body),
                        "an inference variable cannot escape its module witness",
                    );
                    Type::Error
                }
            }
        })
    }

    fn unpacked_signature(
        &mut self,
        node: &Node,
        source: &Node,
        payload: bool,
        _witness: &str,
    ) -> Option<(Type, Option<UnpackedValue>)> {
        let source_ty = self.infer(source);
        let (unwrapped, _) = self.whnf_captured(&source_ty);
        let (signature, opened_value) = if let Type::Exists {
            scope,
            binder,
            contract,
            body,
        } = &unwrapped
        {
            self.typing.existential_opens.insert(node.range());
            if !payload {
                self.error(
                    codes::T002,
                    self.span(node),
                    "opening an existential value requires `unpack value as K, item in ...`",
                );
                return None;
            }
            (
                (**contract).clone(),
                Some(UnpackedValue {
                    body: (**body).clone(),
                    binder: binder.clone(),
                    scope: *scope,
                }),
            )
        } else {
            if payload {
                self.error(
                    codes::T002,
                    self.span(node),
                    "`Module Sig` has no carried value; write `unpack packed as K in ...`",
                );
                return None;
            }
            let (head, args) = unwrapped.spine();
            let [signature] = &args[..] else {
                self.error(
                    codes::T002,
                    self.span(source),
                    "`unpack` requires `Module Sig` or `exists K : Sig. T`",
                );
                return None;
            };
            if !matches!(head, Type::Con { module, name } if module == "Prelude" && name == "Module")
            {
                self.error(
                    codes::T002,
                    self.span(source),
                    "`unpack` requires `Module Sig` or `exists K : Sig. T`",
                );
                return None;
            }
            ((*signature).clone(), None)
        };
        Some((signature, opened_value))
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn pack_module(&mut self, node: &Node) -> Type {
        let Some(path) = node.nodes().find(|n| n.kind == K::ModulePath) else {
            return Type::Error;
        };
        let Some(contract_node) = node.nodes().find(|n| super::is_type(n.kind)) else {
            return Type::Error;
        };
        let signature = self.ty(
            contract_node,
            &super::Kind::Module,
            super::convert::Free::Reject,
        );
        let Type::Con { module, name } = &signature else {
            return Type::Error;
        };
        let Some(contract) = self.env.type_def(module, name).cloned() else {
            return Type::Error;
        };
        let Form::ModuleContract { requirements } = &contract.form else {
            self.error(
                codes::T068,
                self.span(contract_node),
                "a static parameterized module cannot be packed as a runtime module",
            );
            return Type::Error;
        };
        if requirements
            .iter()
            .any(|r| matches!(r, ModuleRequirement::Module { .. }))
        {
            self.error(
                codes::T068,
                self.span(contract_node),
                "nested static modules cannot be packed as a runtime module; flatten the runtime contract",
            );
            return Type::Error;
        }
        let module_name: String = path.text(self.text).split_whitespace().collect();
        let Some((_, Some(actual))) = self.env.qualified_module(&module_name) else {
            self.error(
                codes::T001,
                self.span(path),
                format!("unknown named module `{module_name}` in `pack`"),
            );
            return Type::Error;
        };
        let actual = actual.clone();
        let mut failed = false;
        for requirement in requirements {
            if let ModuleRequirement::Nominal {
                name,
                identity: None,
                ..
            } = requirement
            {
                self.error(
                    codes::T063,
                    self.span(contract_node),
                    format!("`Module {}` cannot carry abstract class or service `{name}`; fix its identity with `class {name} = Path.{name}` or `service {name} = Path.{name}`", self.text_of(contract_node)),
                );
                failed = true;
            }
        }
        for mismatch in check(&contract, &actual) {
            let (code, message) = match mismatch {
                Mismatch::Missing(member) => (
                    codes::T060,
                    format!(
                        "module `{module_name}` does not export required member `{member}` of `{}`",
                        self.text_of(contract_node)
                    ),
                ),
                Mismatch::NominalIdentity(member) => (
                    codes::T062,
                    format!(
                        "module `{module_name}` exports `{member}` with a different nominal identity than required by `{}`",
                        self.text_of(contract_node)
                    ),
                ),
                Mismatch::Kind(member)
                | Mismatch::TypeEquality(member)
                | Mismatch::ValueType(member)
                | Mismatch::Shape(member) => (
                    codes::T061,
                    format!(
                        "module `{module_name}` exports `{member}`, but its kind, type or shape does not satisfy `{}`",
                        self.text_of(contract_node)
                    ),
                ),
            };
            self.error(code, self.span(path), message);
            failed = true;
        }
        if failed {
            Type::Error
        } else {
            let fields = requirements
                .iter()
                .filter_map(|requirement| match requirement {
                    ModuleRequirement::Value { name, .. } => {
                        let export = actual.find(Namespace::Value, name)?;
                        Some((
                            name.clone(),
                            export.entity.module.clone(),
                            export.entity.name.clone(),
                        ))
                    }
                    _ => None,
                })
                .collect();
            self.typing.packs.insert(node.range(), fields);
            let at = self.span(path);
            for requirement in requirements {
                if let ModuleRequirement::Proof { name, .. } = requirement {
                    let used = (at, actual.module.clone(), name.clone());
                    self.typing.certified.push(used);
                }
            }
            Type::app(Type::con("Prelude", "Module"), signature)
        }
    }
}
