impl Row {
    /// Optional field labels as a sorted, deduplicated slice.
    pub fn optional_slice(&self) -> &[Elem] {
        self.optional.as_deref().map_or(&[], Vec::as_slice)
    }

    /// Whether any field in this row is declared optional.
    pub fn has_optional(&self) -> bool {
        self.optional.as_deref().is_some_and(|v| !v.is_empty())
    }

    /// Whether `label` is declared optional (`label? : T`) in this row.
    pub fn is_optional(&self, label: &(impl Label + ?Sized)) -> bool {
        self.optional_slice()
            .binary_search_by(|l| label.against(l))
            .is_ok()
    }

    /// If `label` is declared optional in this row and `ty` is `Option T`, returns `Some(T)`.
    pub fn optional_payload<'a>(&self, label: &Elem, ty: &'a Type) -> Option<&'a Type> {
        match ty {
            Type::App { head, arg } if self.is_optional(label) && head.is_lang(Lang::Option) => {
                Some(arg)
            }
            _ => None,
        }
    }

    /// Normalizes optional field markers: sorts, deduplicates, and collapses
    /// empty vectors to `None`.
    pub fn box_optional(mut optional: Vec<Elem>) -> Option<Box<Vec<Elem>>> {
        if optional.is_empty() {
            return None;
        }
        if optional.len() >= 2 {
            optional.sort();
            optional.dedup();
        }
        Some(Box::new(optional))
    }
}

impl Type {
    /// Whether this is a pure arrow as a type: `->`, or an arrow whose rows
    /// are both closed and empty, which is the same type (its stage may
    /// still differ). `direct` and `provides` are no part of the type.
    pub fn is_pure_arrow(&self) -> bool {
        let empty =
            |row: &Type| matches!(row, Type::Row(r) if r.entries.is_empty() && r.tail.is_none());
        match self {
            Type::Fun { effects: None, .. } => true,
            Type::Fun {
                effects: Some(e), ..
            } => !e.sync && empty(&e.services) && empty(&e.errors),
            _ => false,
        }
    }

    /// Whether `self` contains any uncanonicalized closed-empty non-sync arrow
    /// (`effects: Some(empty)`). Solved types must keep this false (`#2350`).
    pub fn has_unnormalized_pure_arrow(&self) -> bool {
        self.contains(&mut |t| {
            matches!(
                t,
                Type::Fun {
                    effects: Some(e), ..
                } if !e.sync
                    && !e.direct
                    && e.provides.is_none()
                    && arrow_stage::is_empty_closed_row(&e.services)
                    && arrow_stage::is_empty_closed_row(&e.errors)
            )
        })
    }

    /// The type with every pure arrow written as `->` (`effects: None`),
    /// preserving any runtime calling-convention stage in [`ArrowStage`].
    #[must_use]
    pub fn with_canonical_pure_arrows(&self) -> Type {
        match self {
            Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            } if self.is_pure_arrow() => Type::Fun {
                param_name: param_name.clone(),
                param: Box::new(param.with_canonical_pure_arrows()),
                effects: None,
                stage: match effects.as_deref() {
                    None => *stage,
                    Some(e) => match e.widened_from_pure {
                        Some(id) => ArrowStage::Widened(id),
                        None => ArrowStage::Runtime,
                    },
                },
                result: Box::new(result.with_canonical_pure_arrows()),
            },
            other => other.map_children(&mut Type::with_canonical_pure_arrows),
        }
    }

    /// Applies `f` to every direct child type.
    #[must_use]
    pub fn map_children(&self, f: &mut dyn FnMut(&Type) -> Type) -> Type {
        let row = |row: &Row, f: &mut dyn FnMut(&Type) -> Type| Row {
            entries: row.entries.iter().map(|(l, t)| (l.clone(), f(t))).collect(),
            tail: row.tail.as_ref().map(|t| Box::new(f(t))),
            optional: row.optional.clone(),
            written: row.written.clone(),
        };
        match self {
            Type::App { head, arg } => Type::app(f(head), f(arg)),
            Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            } => Type::Fun {
                param_name: param_name.clone(),
                param: Box::new(f(param)),
                effects: effects.as_ref().map(|e| {
                    Box::new(Effects {
                        services: f(&e.services),
                        errors: f(&e.errors),
                        sync: e.sync,
                        direct: e.direct,
                        provides: e.provides.as_ref().map(&mut *f),
                        widened_from_pure: e.widened_from_pure,
                        written: e.written.clone(),
                    })
                }),
                stage: *stage,
                result: Box::new(f(result)),
            },
            Type::Erased(inner) => Type::Erased(Box::new(f(inner))),
            Type::Tuple(items) => Type::Tuple(items.iter().map(&mut *f).collect()),
            Type::Index(index) => Type::Index(Box::new(index.map_types(f))),
            Type::Record(r) => Type::Record(row(r, f)),
            Type::Row(r) => Type::Row(row(r, f)),
            Type::Union(a, b) => Type::Union(Box::new(f(a)), Box::new(f(b))),
            Type::Without { row, gone } => Type::Without {
                row: Box::new(f(row)),
                gone: gone.clone(),
            },
            Type::Captured {
                ty,
                captures,
                value,
                elided,
            } => Type::Captured {
                ty: Box::new(f(ty)),
                captures: Box::new(f(captures)),
                value: *value,
                elided: *elided,
            },
            Type::Bounded { ty, captures } => Type::Bounded {
                ty: Box::new(f(ty)),
                captures: Box::new(f(captures)),
            },
            Type::Forall {
                vars,
                constraints,
                body,
            } => Type::Forall {
                vars: vars.clone(),
                constraints: constraints.iter().map(&mut *f).collect(),
                body: Box::new(f(body)),
            },
            Type::Exists {
                scope,
                binder,
                contract,
                body,
            } => Type::Exists {
                scope: *scope,
                binder: binder.clone(),
                contract: Box::new(f(contract)),
                body: Box::new(f(body)),
            },
            Type::Con { .. }
            | Type::Var(_)
            | Type::Symbol(_)
            | Type::Meta(_)
            | Type::Skolem(_)
            | Type::Error => self.clone(),
        }
    }

    /// Calls `f` on every direct child type.
    pub fn for_each_child(&self, f: &mut dyn FnMut(&Type)) {
        let row = |row: &Row, f: &mut dyn FnMut(&Type)| {
            row.entries.iter().for_each(|(_, t)| f(t));
            row.tail.iter().for_each(|t| f(t));
        };
        match self {
            Type::App { head, arg } => {
                f(head);
                f(arg);
            }
            Type::Fun {
                param,
                effects,
                result,
                ..
            } => {
                f(param);
                if let Some(e) = effects {
                    f(&e.services);
                    f(&e.errors);
                    if let Some(provides) = &e.provides {
                        f(provides);
                    }
                }
                f(result);
            }
            Type::Erased(inner) => f(inner),
            Type::Tuple(items) => items.iter().for_each(f),
            Type::Index(index) => index.for_each_type(f),
            Type::Record(r) | Type::Row(r) => row(r, f),
            Type::Without { row, .. } => f(row),
            Type::Union(a, b)
            | Type::Captured {
                ty: a, captures: b, ..
            }
            | Type::Bounded { ty: a, captures: b } => {
                f(a);
                f(b);
            }
            Type::Forall {
                constraints, body, ..
            } => {
                constraints.iter().for_each(&mut *f);
                f(body);
            }
            Type::Exists { contract, body, .. } => {
                f(contract);
                f(body);
            }
            Type::Con { .. }
            | Type::Var(_)
            | Type::Symbol(_)
            | Type::Meta(_)
            | Type::Skolem(_)
            | Type::Error => {}
        }
    }

    /// Calls `f` on every type inside, this one first. Shared `Arc<[Type]>`
    /// environments of type-level closures and thunks are visited once per
    /// unique allocation so DAGs stay linear.
    pub fn visit(&self, f: &mut dyn FnMut(&Type)) {
        self.visit_with(f, &mut None);
    }

    fn visit_with(&self, f: &mut dyn FnMut(&Type), seen: &mut Option<HashSet<usize>>) {
        f(self);
        if let Type::Index(index) = self
            && let Index::Apply { fun, args } = &**index
        {
            if let Fun::Closure { env, .. } | Fun::Thunk { env, .. } = fun
                && !env.is_empty()
                && seen
                    .get_or_insert_with(HashSet::new)
                    .insert(Arc::as_ptr(env).cast::<()>() as usize)
            {
                for t in env.iter() {
                    t.visit_with(f, seen);
                }
            }
            for arg in args {
                arg.visit_with(f, seen);
            }
            return;
        }
        self.for_each_child(&mut |t| t.visit_with(f, seen));
    }

    /// Whether any type inside satisfies `pred`, short-circuiting on the first
    /// match and visiting shared closure/thunk environments once.
    pub fn contains(&self, pred: &mut dyn FnMut(&Type) -> bool) -> bool {
        self.contains_with(pred, &mut None)
    }

    fn contains_with(
        &self,
        pred: &mut dyn FnMut(&Type) -> bool,
        seen: &mut Option<HashSet<usize>>,
    ) -> bool {
        if pred(self) {
            return true;
        }
        if let Type::Index(index) = self
            && let Index::Apply { fun, args } = &**index
        {
            if let Fun::Closure { env, .. } | Fun::Thunk { env, .. } = fun
                && !env.is_empty()
                && seen
                    .get_or_insert_with(HashSet::new)
                    .insert(Arc::as_ptr(env).cast::<()>() as usize)
                && env.iter().any(|t| t.contains_with(pred, seen))
            {
                return true;
            }
            return args.iter().any(|a| a.contains_with(pred, seen));
        }
        let mut found = false;
        self.for_each_child(&mut |t| {
            if !found && t.contains_with(pred, seen) {
                found = true;
            }
        });
        found
    }

    /// Replaces the free variables named in `subst`; stops at a `forall`
    /// that rebinds a name, preserving `Arc<[Type]>` sharing in closure and
    /// thunk environments.
    #[must_use]
    pub fn substitute(&self, subst: &[(String, Type)]) -> Type {
        self.substitute_inner(subst, &mut None)
    }

    fn substitute_inner(
        &self,
        subst: &[(String, Type)],
        seen: &mut Option<HashMap<usize, Arc<[Type]>>>,
    ) -> Type {
        match self {
            Type::Exists {
                scope,
                binder,
                contract,
                body,
            } => {
                let copied = Scope::default();
                // Rename the original body before inserting substitutions:
                // free caller handles in replacements are not bound here.
                let body = body.copy_bound_handle(scope.identity(), copied.identity());
                Type::Exists {
                    scope: copied,
                    binder: binder.clone(),
                    contract: Box::new(contract.substitute_inner(subst, seen)),
                    body: Box::new(body.substitute_inner(subst, &mut None)),
                }
            }
            Type::Var(name) => {
                if let Some((_, ty)) = subst.iter().find(|(n, _)| n == name) {
                    return ty.copy_template();
                }
                if let Some(class) = name.strip_suffix("$Dict")
                    && let Some((_, identity)) = subst.iter().find(|(n, _)| n == class)
                {
                    return match identity {
                        Type::Con { module, name } => Type::con(module, &format!("{name}$Dict")),
                        Type::Var(name) => Type::Var(format!("{name}$Dict")),
                        _ => self.clone(),
                    };
                }
                self.clone()
            }
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                let mut substitutions: Vec<(String, Type)> = subst
                    .iter()
                    .filter(|(n, _)| !vars.iter().any(|v| &v.name == n))
                    .cloned()
                    .collect();
                let mut binders = vars.clone();
                for binder in &mut binders {
                    if !substitutions.iter().any(|(name, ty)| {
                        free_variable(ty, &binder.name)
                            && constraints
                                .iter()
                                .chain([body.as_ref()])
                                .any(|part| free_variable(part, name))
                    }) {
                        continue;
                    }
                    // A free name of an argument must stay free beneath this
                    // quantifier. Choose a name absent even from inner binders
                    // so inserting it cannot capture one of their occurrences.
                    let used = |candidate: &str| {
                        vars.iter().any(|v| v.name == candidate)
                            || substitutions
                                .iter()
                                .any(|(name, ty)| name == candidate || free_variable(ty, candidate))
                            || constraints.iter().chain([body.as_ref()]).any(|ty| {
                                ty.contains(&mut |t| match t {
                                    Type::Var(name) => variable_name(name) == candidate,
                                    Type::Forall { vars, .. } => {
                                        vars.iter().any(|v| v.name == candidate)
                                    }
                                    _ => false,
                                })
                            })
                    };
                    let original = &binder.name;
                    let mut n = 1u32;
                    let mut fresh = format!("{original}{n}");
                    while used(&fresh) {
                        n += 1;
                        fresh = format!("{original}{n}");
                    }
                    substitutions.push((binder.name.clone(), Type::Var(fresh.clone())));
                    binder.name = fresh;
                }
                Type::Forall {
                    vars: binders,
                    constraints: constraints
                        .iter()
                        .map(|c| c.substitute_inner(&substitutions, &mut None))
                        .collect(),
                    body: Box::new(body.substitute_inner(&substitutions, &mut None)),
                }
            }
            Type::Index(index) => Type::Index(Box::new(substitute_index(index, subst, seen))),
            _ => self.map_children(&mut |t| t.substitute_inner(subst, seen)),
        }
    }
}

fn substitute_index(
    index: &Index,
    subst: &[(String, Type)],
    seen: &mut Option<HashMap<usize, Arc<[Type]>>>,
) -> Index {
    match index {
        Index::Apply { fun, args } => {
            let mut subst_env = |env: &Arc<[Type]>| {
                if env.is_empty() {
                    return Arc::clone(env);
                }
                let key = Arc::as_ptr(env).cast::<()>() as usize;
                if let Some(cached) = seen.as_ref().and_then(|m| m.get(&key)) {
                    return Arc::clone(cached);
                }
                let next: Arc<[Type]> = env
                    .iter()
                    .map(|t| t.substitute_inner(subst, seen))
                    .collect::<Vec<_>>()
                    .into();
                seen.get_or_insert_with(HashMap::new)
                    .insert(key, Arc::clone(&next));
                next
            };
            let fun = match fun {
                Fun::Closure { lam, env } => Fun::Closure {
                    lam: lam.clone(),
                    env: subst_env(env),
                },
                Fun::Thunk { term, env } => Fun::Thunk {
                    term: term.clone(),
                    env: subst_env(env),
                },
                other => other.clone(),
            };
            Index::Apply {
                fun,
                args: args
                    .iter()
                    .map(|a| a.substitute_inner(subst, seen))
                    .collect(),
            }
        }
        other => other.map_types(&mut |t| t.substitute_inner(subst, seen)),
    }
}

/// A class parameter binds the generated companion variable of its dictionary.
fn variable_name(name: &str) -> &str {
    name.strip_suffix("$Dict").unwrap_or(name)
}

fn free_variable(ty: &Type, name: &str) -> bool {
    match ty {
        Type::Var(var) => variable_name(var) == name,
        Type::Forall { vars, .. } if vars.iter().any(|v| v.name == name) => false,
        _ => {
            let mut found = false;
            ty.for_each_child(&mut |child| found = found || free_variable(child, name));
            found
        }
    }
}

impl Type {
    /// Where this row is written, when it is a row written as a type.
    pub fn written(&self) -> Written {
        match self {
            Type::Row(r) => r.written.clone(),
            _ => Written::default(),
        }
    }

    /// The function head without collecting the arguments.
    pub(in crate::types) fn application_head(&self) -> &Type {
        let mut ty = self;
        while let Type::App { head, .. } = ty {
            ty = head;
        }
        ty
    }

    /// The head constructor and arguments of an application.
    pub fn spine(&self) -> (&Type, Vec<&Type>) {
        let mut args = Vec::new();
        let mut head = self;
        while let Type::App { head: h, arg } = head {
            args.push(&**arg);
            head = h;
        }
        args.reverse();
        (head, args)
    }
}
