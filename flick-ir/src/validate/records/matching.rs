//! Directional scheme matching with rigid, scoped higher-rank field binders.

use std::collections::{BTreeMap, BTreeSet};

use super::{collect_names, fresh_name};
use crate::validate::agree::{record_field_pair, types_agree, unfold_opaque_alias};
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
        rigid: BTreeSet::new(),
        names,
    }
    .compare(source, target, 0, in_data)
}

struct Matcher<'a, 'p> {
    types: &'a TypeIndex<'p>,
    parameters: Vec<String>,
    allowed_rigids: BTreeMap<String, BTreeSet<String>>,
    substitutions: BTreeMap<String, TypeRef>,
    rigid: BTreeSet<String>,
    names: &'a mut BTreeSet<String>,
}

impl Matcher<'_, '_> {
    fn compare(&mut self, source: &TypeRef, target: &TypeRef, depth: usize, in_data: bool) -> bool {
        if depth > 128 {
            return false;
        }
        if let IrType::Var(name) = &**source
            && self.parameters.contains(name)
        {
            let mut used = BTreeSet::new();
            collect_names(target, &mut used);
            if used.iter().any(|rigid| {
                self.rigid.contains(rigid)
                    && !self
                        .allowed_rigids
                        .get(name)
                        .is_some_and(|allowed| allowed.contains(rigid))
            }) {
                return false;
            }
            return if let Some(previous) = self.substitutions.get(name) {
                types_agree(self.types, previous, target, false)
            } else {
                self.substitutions.insert(name.clone(), target.clone());
                true
            };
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
                for (label, source) in a {
                    let Some((_, target)) = b.iter().find(|(name, _)| name == label) else {
                        return false;
                    };
                    if !self.compare(source, target, depth + 1, true) {
                        return false;
                    }
                }
                let rest = b
                    .iter()
                    .filter(|(name, _)| !a.iter().any(|(label, _)| label == name))
                    .cloned()
                    .collect();
                self.compare(
                    &TypeRef::new(IrType::Var(tail.clone())),
                    &TypeRef::new(IrType::Record {
                        fields: rest,
                        tail: bt.clone(),
                    }),
                    depth + 1,
                    true,
                )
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

    fn sequence(&mut self, a: &[TypeRef], b: &[TypeRef], depth: usize) -> bool {
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(a, b)| self.compare(a, b, depth + 1, true))
    }
}
