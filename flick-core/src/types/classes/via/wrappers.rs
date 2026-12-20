//! Wrapper representation peeling and visibility checks for `deriving ... via ...`.

use std::collections::HashSet;

use crate::iface::{Entity, Namespace};
use crate::types::Checker;
use crate::types::env::{Abi, Form};
use crate::types::gadt::scheme::{dicts as ctor_dicts, is_hidden_captures, is_indexed};
use crate::types::ty::Type;
use crate::types::typing::Constructor;

/// Reason a single wrapper peeling step stopped.
enum PeelStop {
    NotUnboxed(String),
    Refined(String),
    HiddenCtor(String),
    NotSingleField(String),
    IndexedOrDict(String),
    NotNominal,
}

const MAX_PEEL_DEPTH: usize = 32;

impl Checker<'_> {
    /// Peels Target (>= 1 visible unboxed step) and Strategy (>= 0 visible
    /// unboxed steps, expanding transparent aliases only) until their underlying
    /// types are identically equal.
    pub(super) fn match_wrapper_representations(
        &self,
        instance_name: &str,
        target: &Type,
        strategy: &Type,
    ) -> Result<(Vec<Constructor>, Vec<Constructor>), String> {
        let shown_strategy = self.show(strategy);
        let (target_chain, target_stop) = self.peel_chain(target);
        if target_chain.len() < 2 {
            let why = match target_stop {
                PeelStop::Refined(n) => {
                    format!("`{n}` is a refined type whose invariant cannot be bypassed by `via`")
                }
                PeelStop::HiddenCtor(n) => format!("constructor of `{n}` is hidden"),
                PeelStop::IndexedOrDict(n) => {
                    format!("constructor of `{n}` is indexed or holds existential dictionaries")
                }
                PeelStop::NotSingleField(n) => {
                    format!("`{n}` must have a single constructor with one field")
                }
                PeelStop::NotUnboxed(n) => {
                    format!("`{n}` must be a single-constructor `unboxed type`")
                }
                PeelStop::NotNominal => {
                    "target type must be a single-constructor `unboxed type`".to_owned()
                }
            };
            return Err(format!(
                "cannot derive `{instance_name}` via `{shown_strategy}`: {why}"
            ));
        }
        let (strategy_chain, strategy_stop) = self.peel_chain(strategy);

        // Search for the shallowest meeting point (i >= 1 on Target, j >= 0 on Strategy),
        // preferring minimal Strategy peels so `Outer = Outer Inner` via `Inner` never
        // unnecessarily peels `Inner` (allowing `Inner` to stay opaque).
        let mut best: Option<(usize, usize)> = None;
        for (j, (s_ty, _)) in strategy_chain.iter().enumerate() {
            for (i, (t_ty, _)) in target_chain.iter().enumerate().skip(1) {
                if t_ty == s_ty {
                    best = match best {
                        None => Some((i, j)),
                        Some((bi, bj)) if (j, i) < (bj, bi) => Some((i, j)),
                        existing => existing,
                    };
                    break;
                }
            }
        }
        if let Some((i, j)) = best {
            let target_ctors = target_chain[1..=i]
                .iter()
                .filter_map(|(_, c)| c.clone())
                .collect();
            let strategy_ctors = strategy_chain[1..=j]
                .iter()
                .filter_map(|(_, c)| c.clone())
                .collect();
            return Ok((target_ctors, strategy_ctors));
        }

        let target_base = self.show(&target_chain.last().expect("non-empty chain").0);
        let strategy_base = self.show(&strategy_chain.last().expect("non-empty chain").0);
        let detail = match strategy_stop {
            PeelStop::HiddenCtor(n) => {
                format!("constructor of `{n}` is not visible in this module")
            }
            PeelStop::Refined(n) => {
                format!(
                    "`{n}` is a refined type whose sealed constructor cannot be peeled by `via`"
                )
            }
            PeelStop::IndexedOrDict(n) => {
                format!("constructor of `{n}` is indexed or holds existential dictionaries")
            }
            _ => format!(
                "`{}` wraps `{target_base}`, which is not representation-compatible with `{shown_strategy}` (underlying `{strategy_base}`)",
                self.show(target)
            ),
        };
        Err(format!(
            "cannot derive `{instance_name}` via `{shown_strategy}`: {detail}"
        ))
    }

    /// Peels visible single-field `unboxed` wrappers repeatedly starting from
    /// `start`. Returns `[(ty_0, None), (ty_1, Some(ctor_0)), ...]` together with
    /// the reason peeling stopped.
    fn peel_chain(&self, start: &Type) -> (Vec<(Type, Option<Constructor>)>, PeelStop) {
        let mut chain = Vec::new();
        let mut seen = HashSet::new();
        let mut current = self.canon_via_ty(start);
        chain.push((current.clone(), None));
        for _ in 0..MAX_PEEL_DEPTH {
            let (bare, outer_captures) = self.peel_head(&current);
            let (head, args) = bare.spine();
            let Type::Con { module, name } = head else {
                return (chain, PeelStop::NotNominal);
            };
            let key = (module.clone(), name.clone());
            if !seen.insert(key) {
                return (chain, PeelStop::NotUnboxed(name.clone()));
            }
            match self.peel_one(module, name, &args, outer_captures) {
                Ok((ctor, inner)) => {
                    chain.push((inner.clone(), Some(ctor)));
                    current = inner;
                }
                Err(stop) => return (chain, stop),
            }
        }
        (chain, PeelStop::NotNominal)
    }

    /// Peels a single visible `unboxed` constructor layer from `module.name args`.
    fn peel_one(
        &self,
        module: &str,
        name: &str,
        args: &[&Type],
        outer_captures: Option<Type>,
    ) -> Result<(Constructor, Type), PeelStop> {
        let Some(def) = self.env.type_def(module, name) else {
            return Err(PeelStop::NotNominal);
        };
        let Form::Adt {
            constructors,
            abi: Abi::Unboxed,
        } = def.typing()
        else {
            return Err(PeelStop::NotUnboxed(name.to_owned()));
        };
        let [ctor] = constructors.as_slice() else {
            return Err(PeelStop::NotSingleField(name.to_owned()));
        };
        if ctor.contains('$') {
            return Err(PeelStop::Refined(name.to_owned()));
        }
        let entity = Entity {
            module: module.to_owned(),
            namespace: Namespace::Constructor,
            name: ctor.clone(),
        };
        let visible = module == self.env.module || self.env.value(&entity).is_some();
        if !visible {
            return Err(PeelStop::HiddenCtor(name.to_owned()));
        }
        let Some(scheme) = self.env.value(&entity) else {
            return Err(PeelStop::HiddenCtor(name.to_owned()));
        };
        if is_indexed(scheme, module, name) || ctor_dicts(scheme) > 0 {
            return Err(PeelStop::IndexedOrDict(name.to_owned()));
        }
        let (vars, body) = match scheme {
            Type::Forall { vars, body, .. } => (vars.as_slice(), body.as_ref()),
            body => (&[][..], body),
        };
        let Type::Fun {
            param,
            effects: None,
            result,
            ..
        } = body
        else {
            return Err(PeelStop::NotSingleField(name.to_owned()));
        };
        let stripped_result = match result.as_ref() {
            Type::Captured { ty, .. } => ty.as_ref(),
            other => other,
        };
        if matches!(stripped_result, Type::Fun { .. }) {
            return Err(PeelStop::NotSingleField(name.to_owned()));
        }
        let type_param_count = vars.iter().take_while(|v| !is_hidden_captures(v)).count();
        if args.len() != type_param_count {
            return Err(PeelStop::NotSingleField(name.to_owned()));
        }
        let mut subst: Vec<(String, Type)> = vars[..type_param_count]
            .iter()
            .zip(args)
            .map(|(v, a)| (v.name.clone(), (*a).clone()))
            .collect();
        let cap_row = outer_captures.unwrap_or_else(Type::empty_row);
        for v in &vars[type_param_count..] {
            subst.push((v.name.clone(), cap_row.clone()));
        }
        let field = self.canon_via_ty(&param.substitute(&subst));
        let constructor = Constructor {
            module: module.to_owned(),
            ty: name.to_owned(),
            name: ctor.clone(),
            arity: 1,
            rep: self.env.constructor_rep(module, name, ctor),
            dicts: 0,
            fields: Vec::new(),
            type_args: Vec::new(),
        };
        Ok((constructor, field))
    }

    /// Expands transparent aliases (never opaque aliases) and splits off any
    /// outer non-empty capture qualifier on the head.
    fn peel_head(&self, t: &Type) -> (Type, Option<Type>) {
        let mut cur = self.witness_head(&self.zonk(t));
        let mut captures: Option<Type> = None;
        for _ in 0..64 {
            match cur {
                Type::Captured {
                    ty, captures: c, ..
                }
                | Type::Bounded { ty, captures: c } => {
                    let norm = self.store.normalize(&self.expanded(&c));
                    if !norm.entries.is_empty() || !norm.tails.is_empty() {
                        let row = norm.into_type();
                        captures = Some(match captures {
                            Some(outer) => Type::Union(Box::new(outer), Box::new(row)),
                            None => row,
                        });
                    }
                    cur = self.witness_head(&ty);
                }
                _ => break,
            }
        }
        (cur, captures)
    }

    /// Transparent-alias expansion preserving opaque boundaries and non-empty
    /// capture rows while stripping empty `Bounded`/`Captured` qualifiers.
    fn via_head(&self, t: &Type) -> Type {
        let mut cur = self.witness_head(&self.zonk(t));
        for _ in 0..64 {
            match cur {
                Type::Bounded { ty, captures } => {
                    let norm = self.store.normalize(&self.expanded(&captures));
                    if norm.entries.is_empty() && norm.tails.is_empty() {
                        cur = self.witness_head(&ty);
                    } else {
                        return Type::Bounded {
                            ty,
                            captures: Box::new(norm.into_type()),
                        };
                    }
                }
                Type::Captured {
                    ty,
                    captures,
                    value,
                    elided,
                } => {
                    let norm = self.store.normalize(&self.expanded(&captures));
                    if norm.entries.is_empty() && norm.tails.is_empty() {
                        cur = self.witness_head(&ty);
                    } else {
                        return Type::Captured {
                            ty,
                            captures: Box::new(norm.into_type()),
                            value,
                            elided,
                        };
                    }
                }
                other => return other,
            }
        }
        cur
    }

    pub(super) fn canon_via_ty(&self, t: &Type) -> Type {
        self.expand_all(t, &|ty| self.via_head(ty), &mut Vec::new())
    }
}
