fn rebase_kind_members(interface: &mut Interface, requirements: &[R], path: &str) {
    let replacements: Vec<_> = requirements
        .iter()
        .filter_map(|requirement| {
            let R::Kind {
                name,
                identity: None,
                definition,
            } = requirement
            else {
                return None;
            };
            let Kind::Named { module, .. } = &definition.kind else {
                return None;
            };
            Some((Type::con(module, name), Type::con(path, name)))
        })
        .collect();
    map_interface_types(interface, &mut |ty| replace_types(ty, &replacements));
}

impl ModuleSignature {
    /// An abstract interface usable when checking a body independently of its
    /// implementations. Abstract members are stable names in this interface.
    #[allow(clippy::too_many_lines)]
    pub fn interface(&self, path: &str) -> Interface {
        let mut interface = Interface {
            module: path.into(),
            ..Interface::default()
        };
        let Self::Structure { requirements } = self else {
            interface.parameterized = Some(self.clone());
            interface.signature_explicit = true;
            return interface;
        };
        for requirement in requirements {
            if let R::Module {
                name, signature, ..
            } = requirement
            {
                interface
                    .modules
                    .insert(name.clone(), signature.interface(&format!("{path}.{name}")));
            }
        }
        let requirements = Self::instantiate_members(requirements, &interface);
        let mut subst: Vec<_> = requirements
            .iter()
            .filter_map(|r| match r {
                R::Type { name, .. } => Some((name.clone(), Type::con(path, name))),
                R::Kind { name, identity, .. } | R::Nominal { name, identity, .. } => Some((
                    name.clone(),
                    identity
                        .as_ref()
                        .map_or_else(|| Type::con(path, name), |e| Type::con(&e.module, &e.name)),
                )),
                _ => None,
            })
            .collect();
        for requirement in &requirements {
            if let R::Nominal {
                name,
                category: ModuleNominalKind::Class,
                identity,
                ..
            } = requirement
            {
                let (module, actual_name) = identity.as_ref().map_or((path, name.as_str()), |e| {
                    (e.module.as_str(), e.name.as_str())
                });
                subst.push((
                    format!("{name}$Dict"),
                    Type::con(module, &format!("{actual_name}$Dict")),
                ));
            }
        }
        for requirement in &requirements {
            let (name, namespace, decl, definition, scheme) = match requirement {
                R::Kind {
                    name,
                    identity,
                    definition,
                } => {
                    interface.exports.push(Export {
                        entity: identity.clone().unwrap_or(Entity {
                            module: path.into(),
                            namespace: Namespace::Type,
                            name: name.clone(),
                        }),
                        decl: if matches!(definition.form, Form::Kind { .. }) {
                            Decl::Kind
                        } else {
                            Decl::KindMember
                        },
                        parent: if matches!(definition.form, Form::KindMember) {
                            if let Kind::Named { name, .. } = &definition.kind {
                                Some(name.clone())
                            } else {
                                None
                            }
                        } else {
                            None
                        },
                        definition: Some(definition.clone()),
                        scheme: None,
                        blocked: None,
                        at: None,
                        #[cfg(not(target_arch = "wasm32"))]
                        via: Vec::new(),
                    });
                    continue;
                }
                R::Type {
                    name,
                    params,
                    manifest,
                    ownership,
                } => (
                    name,
                    Namespace::Type,
                    Decl::Abstract,
                    Some(TypeDef {
                        kind: Kind::arrows(params.iter().map(|p| p.kind.clone()), Kind::Type),
                        form: manifest.as_ref().map_or(Form::NOMINAL, |ty| Form::Alias {
                            params: params.iter().map(|p| p.name.clone()).collect(),
                            body: substitute_contract_type(ty, &subst),
                            opaque: false,
                        }),
                        variance: Vec::new(),
                        native: None,
                        stores: false,
                        waits: Vec::new(),
                        ownership: *ownership,
                        capabilities: Vec::new(),
                    }),
                    None,
                ),
                R::Value { name, ty } => (
                    name,
                    Namespace::Value,
                    Decl::Let,
                    None,
                    Some(substitute_contract_type(ty, &subst)),
                ),
                R::Nominal {
                    name,
                    category,
                    identity,
                    definition,
                    methods,
                } => {
                    let entity = identity.clone().unwrap_or(Entity {
                        module: path.into(),
                        namespace: Namespace::Type,
                        name: name.clone(),
                    });
                    for (name, ty) in methods {
                        interface.exports.push(Export {
                            entity: Entity {
                                module: entity.module.clone(),
                                namespace: Namespace::Value,
                                name: name.clone(),
                            },
                            decl: Decl::Method,
                            scheme: Some(substitute_contract_type(ty, &subst)),
                            definition: None,
                            parent: Some(entity.name.clone()),
                            blocked: None,
                            at: None,
                            #[cfg(not(target_arch = "wasm32"))]
                            via: Vec::new(),
                        });
                    }
                    interface.exports.push(Export {
                        entity,
                        decl: if matches!(category, ModuleNominalKind::Class) {
                            Decl::Class
                        } else {
                            Decl::Service
                        },
                        definition: definition.clone().map(|mut def| {
                            map_definition_types(&mut def, &mut |ty| {
                                substitute_contract_type(ty, &subst)
                            });
                            def
                        }),
                        scheme: None,
                        parent: None,
                        blocked: None,
                        at: None,
                        #[cfg(not(target_arch = "wasm32"))]
                        via: Vec::new(),
                    });
                    continue;
                }
                R::Module {
                    name, signature, ..
                } => {
                    let mut signature = (**signature).clone();
                    signature.substitute_outer_types(&subst);
                    interface
                        .modules
                        .insert(name.clone(), signature.interface(&format!("{path}.{name}")));
                    continue;
                }
                R::Dictionary { .. } => continue,
                // the abstract module certifies what its contract requires
                R::Proof { name, head, from } => {
                    interface.certificates.push(Certificate {
                        proof: name.clone(),
                        head: substitute_contract_type(head, &subst),
                        module: path.into(),
                        value: from.clone(),
                    });
                    interface.proofs.push(name.clone());
                    continue;
                }
            };
            interface.exports.push(Export {
                entity: Entity {
                    module: path.into(),
                    namespace,
                    name: name.clone(),
                },
                decl,
                definition: definition.map(Box::new),
                scheme,
                parent: None,
                blocked: None,
                at: None,
                #[cfg(not(target_arch = "wasm32"))]
                via: Vec::new(),
            });
        }
        rebase_kind_members(&mut interface, &requirements, path);
        interface
    }
}
