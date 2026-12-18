//! Shared De Bruijn binder state and module/kind encoders for canonical checker types.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::iter;

use crate::iface::Entity;
use crate::types::{Kind, Ownership, Variance};

use super::NonCanonical;
use crate::ir::identity::cbor::CborValue;
use crate::ir::identity::logical::{ModuleIdentity, namespace_tag};

const EXISTS_PREFIX: &str = "$exists:";
const MODULE_PREFIX: &str = "$module:";

pub(super) fn node<const N: usize>(tag: u8, fields: [CborValue; N]) -> CborValue {
    CborValue::Array(iter::once(CborValue::from(tag)).chain(fields).collect())
}

pub(super) fn count(len: usize) -> CborValue {
    CborValue::Unsigned(u64::try_from(len).expect("in-memory length fits in u64"))
}

pub(super) fn list<T>(
    items: &[T],
    mut f: impl FnMut(&T) -> Result<CborValue, NonCanonical>,
) -> Result<CborValue, NonCanonical> {
    items
        .iter()
        .map(&mut f)
        .collect::<Result<Vec<_>, _>>()
        .map(CborValue::Array)
}

pub(super) const fn ownership_tag(ownership: Ownership) -> u8 {
    match ownership {
        Ownership::Unrestricted => 0,
        Ownership::Affine => 1,
        Ownership::Linear => 2,
    }
}

pub(super) const fn variance_tag(variance: Variance) -> u8 {
    match variance {
        Variance::Bivariant => 0,
        Variance::Covariant => 1,
        Variance::Contravariant => 2,
        Variance::Invariant => 3,
    }
}

enum TypeVarBinding {
    Binder(String),
    TermHole { name: String, term_idx: u32 },
}

pub(super) enum ResolvedTypeVar<'a> {
    Bound(u64),
    BoundDict(u64),
    TermHole(u32),
    TermHoleDict(u32),
    Free(&'a str),
}

pub(super) struct Encoder<'a> {
    provenance: Option<&'a BTreeMap<String, ModuleIdentity>>,
    /// The modules whose provenance an encoding has read.
    read: RefCell<BTreeSet<String>>,
    type_vars: Vec<TypeVarBinding>,
    bound_kind_vars: Vec<String>,
    implicit_kind_vars: Vec<String>,
    existentials: Vec<String>,
    module_binders: Vec<String>,
}

impl<'a> Encoder<'a> {
    pub(super) fn new(provenance: Option<&'a BTreeMap<String, ModuleIdentity>>) -> Self {
        Self {
            provenance,
            read: RefCell::default(),
            type_vars: Vec::new(),
            bound_kind_vars: Vec::new(),
            implicit_kind_vars: Vec::new(),
            existentials: Vec::new(),
            module_binders: Vec::new(),
        }
    }

    /// The modules whose provenance the encoding so far has read.
    pub(super) fn into_read(self) -> BTreeSet<String> {
        self.read.into_inner()
    }

    pub(super) fn with_type_binders<T>(
        &mut self,
        names: impl IntoIterator<Item = String>,
        f: impl FnOnce(&mut Self) -> Result<T, NonCanonical>,
    ) -> Result<T, NonCanonical> {
        let depth = self.type_vars.len();
        self.type_vars
            .extend(names.into_iter().map(TypeVarBinding::Binder));
        let out = f(self);
        self.type_vars.truncate(depth);
        out
    }

    pub(super) fn with_term_holes<T>(
        &mut self,
        holes: &[(String, u32)],
        f: impl FnOnce(&mut Self) -> Result<T, NonCanonical>,
    ) -> Result<T, NonCanonical> {
        let depth = self.type_vars.len();
        for (name, term_idx) in holes {
            self.type_vars.push(TypeVarBinding::TermHole {
                name: name.clone(),
                term_idx: *term_idx,
            });
        }
        let out = f(self);
        self.type_vars.truncate(depth);
        out
    }

    pub(super) fn with_bound_kind_vars<T>(
        &mut self,
        names: impl IntoIterator<Item = String>,
        f: impl FnOnce(&mut Self) -> Result<T, NonCanonical>,
    ) -> Result<T, NonCanonical> {
        let depth = self.bound_kind_vars.len();
        self.bound_kind_vars.extend(names);
        let out = f(self);
        self.bound_kind_vars.truncate(depth);
        out
    }

    pub(super) fn with_existential<T>(
        &mut self,
        binder: &str,
        f: impl FnOnce(&mut Self) -> Result<T, NonCanonical>,
    ) -> Result<T, NonCanonical> {
        let depth = self.existentials.len();
        self.existentials.push(binder.to_owned());
        let out = f(self);
        self.existentials.truncate(depth);
        out
    }

    pub(super) fn with_module_binders<T>(
        &mut self,
        binders: impl IntoIterator<Item = String>,
        f: impl FnOnce(&mut Self) -> Result<T, NonCanonical>,
    ) -> Result<T, NonCanonical> {
        let depth = self.module_binders.len();
        self.module_binders.extend(binders);
        let out = f(self);
        self.module_binders.truncate(depth);
        out
    }

    pub(super) fn resolve_type_var<'b>(&self, name: &'b str) -> ResolvedTypeVar<'b> {
        let dict_base = name.strip_suffix("$Dict");
        let mut binder_index = 0_u64;
        for entry in self.type_vars.iter().rev() {
            match entry {
                TypeVarBinding::Binder(bound) => {
                    if bound == name {
                        return ResolvedTypeVar::Bound(binder_index);
                    }
                    if dict_base == Some(bound.as_str()) {
                        return ResolvedTypeVar::BoundDict(binder_index);
                    }
                    binder_index += 1;
                }
                TypeVarBinding::TermHole {
                    name: bound,
                    term_idx,
                } => {
                    if bound == name {
                        return ResolvedTypeVar::TermHole(*term_idx);
                    }
                    if dict_base == Some(bound.as_str()) {
                        return ResolvedTypeVar::TermHoleDict(*term_idx);
                    }
                }
            }
        }
        ResolvedTypeVar::Free(name)
    }

    fn de_bruijn_pos(stack: &[String], name: &str) -> Option<u64> {
        stack
            .iter()
            .rev()
            .position(|bound| bound == name)
            .map(|idx| u64::try_from(idx).expect("stack depth fits in u64"))
    }

    pub(super) fn encode_module(&self, module: &str) -> Result<CborValue, NonCanonical> {
        if let Some(rest) = module.strip_prefix(EXISTS_PREFIX) {
            let (root, suffix) = rest.split_once('.').unwrap_or((rest, ""));
            return Ok(match Self::de_bruijn_pos(&self.existentials, root) {
                Some(idx) => node(2, [CborValue::Unsigned(idx), suffix.into()]),
                None => node(3, [root.into(), suffix.into()]),
            });
        }
        if let Some(rest) = module.strip_prefix(MODULE_PREFIX) {
            let (root, suffix) = rest.split_once('.').unwrap_or((rest, ""));
            return Ok(match Self::de_bruijn_pos(&self.module_binders, root) {
                Some(idx) => node(4, [CborValue::Unsigned(idx), suffix.into()]),
                None => node(5, [root.into(), suffix.into()]),
            });
        }
        if module.starts_with('$') {
            return Ok(node(6, [module.into()]));
        }
        match self.provenance {
            None => Ok(node(0, [module.into()])),
            Some(map) => {
                let identity = map
                    .get(module)
                    .ok_or_else(|| NonCanonical::MissingProvenance(module.to_owned()))?;
                let encoded = identity
                    .to_cbor()
                    .map_err(|_| NonCanonical::MissingProvenance(module.to_owned()))?;
                self.read.borrow_mut().insert(module.to_owned());
                Ok(node(1, [encoded]))
            }
        }
    }

    pub(super) fn encode_entity(&self, entity: &Entity) -> Result<CborValue, NonCanonical> {
        Ok(CborValue::Array(vec![
            self.encode_module(&entity.module)?,
            CborValue::Unsigned(namespace_tag(entity.namespace)),
            entity.name.as_str().into(),
        ]))
    }

    pub(super) fn encode_kind(&mut self, kind: &Kind) -> Result<CborValue, NonCanonical> {
        Ok(match kind {
            Kind::Type => node(0, []),
            Kind::Module => node(1, []),
            Kind::ServiceRow => node(2, []),
            Kind::ErrorRow => node(3, []),
            Kind::CaptureRow => node(4, []),
            Kind::Symbol => node(5, []),
            Kind::Region => node(6, []),
            Kind::Constraint => node(7, []),
            Kind::Service => node(8, []),
            Kind::Row(inner) => node(9, [self.encode_kind(inner)?]),
            Kind::Named { module, name } => {
                node(10, [self.encode_module(module)?, name.as_str().into()])
            }
            Kind::Arrow(param, result) => {
                node(11, [self.encode_kind(param)?, self.encode_kind(result)?])
            }
            Kind::Fun(param, result) => {
                node(12, [self.encode_kind(param)?, self.encode_kind(result)?])
            }
            Kind::Nat => node(13, []),
            Kind::Int => node(14, []),
            Kind::Char => node(15, []),
            Kind::List(inner) => node(16, [self.encode_kind(inner)?]),
            Kind::Tuple(items) => node(17, [list(items, |k| self.encode_kind(k))?]),
            Kind::App(head, arg) => node(18, [self.encode_kind(head)?, self.encode_kind(arg)?]),
            Kind::Var(name) => {
                if let Some(idx) = Self::de_bruijn_pos(&self.bound_kind_vars, name) {
                    node(19, [CborValue::Unsigned(idx)])
                } else {
                    let idx = if let Some(pos) = self
                        .implicit_kind_vars
                        .iter()
                        .position(|known| known == name)
                    {
                        pos
                    } else {
                        let pos = self.implicit_kind_vars.len();
                        self.implicit_kind_vars.push(name.clone());
                        pos
                    };
                    node(20, [count(idx)])
                }
            }
            Kind::Meta(_) => return Err(NonCanonical::UnresolvedMeta),
        })
    }
}
