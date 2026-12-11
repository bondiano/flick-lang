//! Directional scheme matching with rigid, scoped higher-rank field binders.

use std::collections::{BTreeMap, BTreeSet};

use super::{collect_names, fresh_name};
use crate::validate::agree::{
    record_field_pair, types_agree, types_agree_in_data, unfold_opaque_alias,
};
use crate::validate::decls::TypeIndex;
use crate::{IrType, Lang, TypeInterner, TypeRef};

pub(super) fn matches(
    types: &TypeIndex<'_>,
    source: &TypeRef,
    parameters: &[String],
    target: &TypeRef,
    names: &mut BTreeSet<String>,
    in_data: bool,
) -> bool {
    Matcher {
        types,
        parameters: parameters.to_vec(),
        allowed_rigids: BTreeMap::new(),
        substitutions: BTreeMap::new(),
        tail_bindings: BTreeMap::new(),
        rigid: BTreeSet::new(),
        names,
    }
    .compare(source, target, 0, in_data)
}

struct MatchedTail {
    known: Vec<String>,
    rest_fields: Vec<(String, TypeRef)>,
    rest_tail: Option<String>,
}

fn matched_tail_from_type(ty: &IrType) -> Option<MatchedTail> {
    match ty {
        IrType::Record { fields, tail } => Some(MatchedTail {
            known: Vec::new(),
            rest_fields: fields.clone(),
            rest_tail: tail.clone(),
        }),
        IrType::Var(v) => Some(MatchedTail {
            known: Vec::new(),
            rest_fields: Vec::new(),
            rest_tail: Some(v.clone()),
        }),
        _ => None,
    }
}

fn matched_tails_agree(types: &TypeIndex<'_>, a: &MatchedTail, b: &MatchedTail) -> bool {
    if a.rest_tail != b.rest_tail {
        return false;
    }
    let shadowed =
        |label: &str| a.known.iter().any(|l| l == label) || b.known.iter().any(|l| l == label);
    for (label, ty_a) in &a.rest_fields {
        if shadowed(label) {
            continue;
        }
        let Some((_, ty_b)) = b.rest_fields.iter().find(|(l, _)| l == label) else {
            return false;
        };
        if !types_agree_in_data(types, ty_a, ty_b, false) {
            return false;
        }
    }
    for (label, _) in &b.rest_fields {
        if shadowed(label) {
            continue;
        }
        if !a.rest_fields.iter().any(|(l, _)| l == label) {
            return false;
        }
    }
    true
}

struct Matcher<'a, 'p> {
    types: &'a TypeIndex<'p>,
    parameters: Vec<String>,
    allowed_rigids: BTreeMap<String, BTreeSet<String>>,
    substitutions: BTreeMap<String, TypeRef>,
    tail_bindings: BTreeMap<String, Vec<MatchedTail>>,
    rigid: BTreeSet<String>,
    names: &'a mut BTreeSet<String>,
}

impl Matcher<'_, '_> {
    fn allows_rigids(&self, name: &str, target: &IrType) -> bool {
        let mut used = BTreeSet::new();
        collect_names(target, &mut used);
        !used.iter().any(|rigid| {
            self.rigid.contains(rigid)
                && !self
                    .allowed_rigids
                    .get(name)
                    .is_some_and(|allowed| allowed.contains(rigid))
        })
    }

    fn compare(&mut self, source: &TypeRef, target: &TypeRef, depth: usize, in_data: bool) -> bool {
        if depth > 128 {
            return false;
        }
        if let IrType::Var(name) = &**source
            && self.parameters.contains(name)
        {
            if !self.allows_rigids(name, target) {
                return false;
            }
            if let Some(previous) = self.substitutions.get(name) {
                return types_agree(self.types, previous, target, false);
            }
            if let Some(existing_tails) = self.tail_bindings.get(name) {
                let Some(binding) = matched_tail_from_type(target) else {
                    return false;
                };
                if !existing_tails
                    .iter()
                    .all(|prev| matched_tails_agree(self.types, prev, &binding))
                {
                    return false;
                }
            }
            self.substitutions.insert(name.clone(), target.clone());
            return true;
        }
        if let Some(unfolded) = unfold_opaque_alias(self.types, source) {
            return self.compare(&unfolded, target, depth + 1, in_data);
        }
        if let Some(unfolded) = unfold_opaque_alias(self.types, target) {
            return self.compare(source, &unfolded, depth + 1, in_data);
        }
        if [Lang::Errors, Lang::ServiceImpl].iter().any(|role| {
            self.types.is_lang_con(source, *role) || self.types.is_lang_con(target, *role)
        }) && types_agree(self.types, source, target, false)
        {
            return true;
        }
        if let Some((source, target)) = record_field_pair(self.types, source, target) {
            return self.compare(
                &TypeRef::new(source.clone()),
                &TypeRef::new(target.clone()),
                depth + 1,
                true,
            );
        }
        match (
            self.types.is_lang_named(source, Lang::FuncRef),
            self.types.is_lang_named(target, Lang::FuncRef),
        ) {
            (Some([function]), None) => return self.compare(function, target, depth + 1, in_data),
            (None, Some([function])) => return self.compare(source, function, depth + 1, in_data),
            _ => {}
        }
        if let Some(result) = self.polymorphic(source, target, depth, in_data) {
            return result;
        }
        self.compare_shape(source, target, depth, in_data)
    }

    fn polymorphic(
        &mut self,
        source: &TypeRef,
        target: &TypeRef,
        depth: usize,
        in_data: bool,
    ) -> Option<bool> {
        Some(match (&**source, &**target) {
            (
                IrType::Forall {
                    vars: a,
                    constraints: ac,
                    body: ab,
                },
                IrType::Forall {
                    vars: b,
                    constraints: bc,
                    body: bb,
                },
            ) => {
                if a.len() != b.len() || ac.len() != bc.len() {
                    return Some(false);
                }
                let mut interner = TypeInterner::new();
                let fresh: Vec<_> = a.iter().map(|_| fresh_name(self.names)).collect();
                self.rigid.extend(fresh.iter().cloned());
                let refs: Vec<_> = fresh.iter().map(|name| interner.var(name)).collect();
                let sa: Vec<_> = a
                    .iter()
                    .zip(&refs)
                    .map(|(name, ty)| (name.as_str(), ty))
                    .collect();
                let sb: Vec<_> = b
                    .iter()
                    .zip(&refs)
                    .map(|(name, ty)| (name.as_str(), ty))
                    .collect();
                for (a, b) in ac.iter().zip(bc) {
                    if a.module != b.module || a.class != b.class || a.args.len() != b.args.len() {
                        return Some(false);
                    }
                    for (a, b) in a.args.iter().zip(&b.args) {
                        let a = a.substitute(&sa, &mut interner);
                        let b = b.substitute(&sb, &mut interner);
                        if !self.compare(&a, &b, depth + 1, true) {
                            return Some(false);
                        }
                    }
                }
                let a = ab.substitute(&sa, &mut interner);
                let b = bb.substitute(&sb, &mut interner);
                self.compare(&a, &b, depth + 1, in_data)
            }
            (IrType::Forall { vars, body, .. }, _) => {
                let mark = self.parameters.len();
                let mut interner = TypeInterner::new();
                let fresh: Vec<_> = vars.iter().map(|_| fresh_name(self.names)).collect();
                let refs: Vec<_> = fresh.iter().map(|name| interner.var(name)).collect();
                let replacements: Vec<_> = vars
                    .iter()
                    .zip(&refs)
                    .map(|(name, ty)| (name.as_str(), ty))
                    .collect();
                let body = body.substitute(&replacements, &mut interner);
                for name in &fresh {
                    self.allowed_rigids.insert(name.clone(), self.rigid.clone());
                }
                self.parameters.extend(fresh.iter().cloned());
                let result = self.compare(&body, target, depth + 1, in_data);
                self.parameters.truncate(mark);
                for name in fresh {
                    self.substitutions.remove(&name);
                    self.tail_bindings.remove(&name);
                    self.allowed_rigids.remove(&name);
                }
                result
            }
            (_, IrType::Forall { .. }) => false,
            _ => return None,
        })
    }

    fn compare_shape(
        &mut self,
        source: &TypeRef,
        target: &TypeRef,
        depth: usize,
        in_data: bool,
    ) -> bool {
        match (&**source, &**target) {
            (
                IrType::Named {
                    module: am,
                    name: an,
                    args: a,
                },
                IrType::Named {
                    module: bm,
                    name: bn,
                    args: b,
                },
            ) => am == bm && an == bn && self.sequence(a, b, depth),
            (IrType::App { head: a, args: aa }, IrType::App { head: b, args: ba }) => {
                self.compare(a, b, depth + 1, in_data) && self.sequence(aa, ba, depth)
            }
            (
                IrType::Fun {
                    param: a,
                    result: ar,
                    stage: sa,
                },
                IrType::Fun {
                    param: b,
                    result: br,
                    stage: sb,
                },
            ) => {
                (in_data || sa == sb)
                    && self.compare(a, b, depth + 1, in_data)
                    && self.compare(ar, br, depth + 1, in_data)
            }
            (IrType::Tuple(a), IrType::Tuple(b)) => self.sequence(a, b, depth),
            (
                IrType::Record {
                    fields: a,
                    tail: Some(tail),
                },
                IrType::Record {
                    fields: b,
                    tail: bt,
                },
            ) if self.parameters.contains(tail) => {
                self.compare_open_record(a, tail, b, bt.as_ref(), depth)
            }
            (
                IrType::Record {
                    fields: a,
                    tail: at,
                },
                IrType::Record {
                    fields: b,
                    tail: bt,
                },
            ) => {
                at == bt
                    && a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|((an, a), (bn, b))| an == bn && self.compare(a, b, depth + 1, true))
            }
            _ => {
                let substitutions: Vec<_> = self
                    .substitutions
                    .iter()
                    .map(|(name, ty)| (name.as_str(), ty))
                    .collect();
                let mut interner = TypeInterner::new();
                let source = source.substitute(&substitutions, &mut interner);
                types_agree(self.types, &source, target, false)
            }
        }
    }

    fn compare_open_record(
        &mut self,
        a: &[(String, TypeRef)],
        tail: &str,
        b: &[(String, TypeRef)],
        bt: Option<&String>,
        depth: usize,
    ) -> bool {
        for (label, source) in a {
            let Some((_, target)) = b.iter().find(|(name, _)| name == label) else {
                return false;
            };
            if !self.compare(source, target, depth + 1, true) {
                return false;
            }
        }
        let rest: Vec<(String, TypeRef)> = b
            .iter()
            .filter(|(name, _)| !a.iter().any(|(label, _)| label == name))
            .cloned()
            .collect();
        let rest_record = IrType::Record {
            fields: rest.clone(),
            tail: bt.cloned(),
        };
        if !self.allows_rigids(tail, &rest_record) {
            return false;
        }
        let binding = MatchedTail {
            known: a.iter().map(|(label, _)| label.clone()).collect(),
            rest_fields: rest,
            rest_tail: bt.cloned(),
        };
        if let Some(previous) = self.substitutions.get(tail) {
            let Some(prev_binding) = matched_tail_from_type(previous) else {
                return false;
            };
            if !matched_tails_agree(self.types, &prev_binding, &binding) {
                return false;
            }
        }
        let entry = self.tail_bindings.entry(tail.to_owned()).or_default();
        if !entry
            .iter()
            .all(|prev| matched_tails_agree(self.types, prev, &binding))
        {
            return false;
        }
        entry.push(binding);
        true
    }

    fn sequence(&mut self, a: &[TypeRef], b: &[TypeRef], depth: usize) -> bool {
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(a, b)| self.compare(a, b, depth + 1, true))
    }
}
