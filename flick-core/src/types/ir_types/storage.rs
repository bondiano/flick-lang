//! Preserve local owner evidence while lowering storage types and generic calls.

use std::collections::BTreeSet;

use flick_ir::TypeRef;

use super::{IrTypeLower, is_layout_kind, peel_scheme};
use crate::syntax::fields::FieldMode;
use crate::types::gadt::scheme::is_hidden_captures;
use crate::types::ir_type_decls::collect_free_vars;
use crate::types::lang::{self, Lang};
use crate::types::{Binder, Kind, Row, Type, local_storage};

pub(super) enum StorageNamed {
    NotStorage,
    Converted(Option<TypeRef>),
}

fn collect_effect_regions(ty: &Type, regions: &mut BTreeSet<String>) {
    if let Type::Forall { vars, body, .. } = ty {
        let mut inner = BTreeSet::new();
        collect_effect_regions(body, &mut inner);
        for var in vars {
            inner.remove(&var.name);
        }
        regions.extend(inner);
        return;
    }
    if let Type::Fun {
        effects: Some(eff), ..
    } = ty
        && let Some(Type::Var(name)) = eff.local_region()
    {
        regions.insert(name.clone());
    }
    ty.for_each_child(&mut |child| collect_effect_regions(child, regions));
}

impl IrTypeLower<'_, '_> {
    pub(in crate::types) fn scheme_params(&mut self, vars: &[Binder], body: &Type) -> Vec<String> {
        let ir_body = vars
            .iter()
            .any(|v| v.kind == Kind::Region)
            .then(|| self.lower(body))
            .flatten();
        Self::ir_params(vars, body, ir_body.as_ref())
    }

    pub(super) fn ir_params(
        vars: &[Binder],
        body: &Type,
        ir_body: Option<&TypeRef>,
    ) -> Vec<String> {
        let mut regions = BTreeSet::new();
        if vars.iter().any(|v| v.kind == Kind::Region) {
            // Local handles retain their owner after aliases and field types lower.
            if let Some(ir_body) = ir_body {
                collect_free_vars(ir_body, &mut regions);
            }
            // A local arrow can require a region even when both endpoints erase it.
            collect_effect_regions(body, &mut regions);
        }
        vars.iter()
            .filter(|v| {
                !is_hidden_captures(v)
                    && (is_layout_kind(&v.kind)
                        || v.kind == Kind::Region && regions.contains(&v.name))
            })
            .map(|v| v.name.clone())
            .collect()
    }

    pub(super) fn storage_region_name(&self, region: &Type) -> String {
        if let Type::Skolem(id) = self.checker.store.resolve(region)
            && let Some(name) = self.storage_regions.get(&id)
        {
            return name.clone();
        }
        self.checker.storage_region_name(region)
    }

    pub(in crate::types) fn lower_instantiation<'s>(
        &mut self,
        args: &[(Kind, Type)],
        scheme: impl FnOnce() -> Option<&'s Type>,
    ) -> Option<Vec<TypeRef>> {
        let region_params = if args.iter().any(|(k, _)| *k == Kind::Region) {
            scheme().map(|s| {
                let (vars, _, body) = peel_scheme(s);
                let params = self.scheme_params(&vars, body);
                vars.into_iter()
                    .map(|v| params.contains(&v.name))
                    .collect::<Vec<_>>()
            })
        } else {
            None
        };
        let mut lowered = Vec::new();
        for (i, (kind, ty)) in args.iter().enumerate() {
            if is_layout_kind(kind) {
                lowered.push(self.lower(ty)?);
            } else if *kind == Kind::Region
                && region_params.as_ref().and_then(|p| p.get(i)) == Some(&true)
            {
                let name = self.storage_region_name(ty);
                lowered.push(self.interner.var(name));
            }
        }
        Some(lowered)
    }

    pub(super) fn convert_value_record(
        &mut self,
        ty: &Type,
        row: &Row,
        depth: u8,
    ) -> Option<TypeRef> {
        if row
            .entries
            .iter()
            .any(|(_, t)| local_storage::slot_parts(t).0 != FieldMode::Plain)
            && let Some(shape) = self.checker.storage_shape(ty)
        {
            return self.convert_storage(&shape, depth);
        }
        self.convert_record(row, depth)
    }

    pub(super) fn convert_storage_named(
        &mut self,
        ty: &Type,
        module: &str,
        name: &str,
        args: &[&Type],
        depth: u8,
    ) -> StorageNamed {
        if lang::is(Lang::LocalStorage, module, name) {
            if let Some(shape) = self.checker.storage_shape(ty) {
                return StorageNamed::Converted(self.convert_storage(&shape, depth));
            }
            if let [region, payload] = args {
                let r = self.interner.var(self.storage_region_name(region));
                let Some(payload) = self.convert(payload, depth + 1) else {
                    return StorageNamed::Converted(None);
                };
                return StorageNamed::Converted(Some(self.interner.named(
                    "$storage",
                    "Local",
                    vec![r, payload],
                )));
            }
        }
        if lang::is(Lang::OwnedStorage, module, name) {
            if let Some(shape) = self.checker.storage_shape(ty) {
                return StorageNamed::Converted(self.convert_storage(&shape, depth));
            }
            if let [payload] = args {
                let Some(payload) = self.convert(payload, depth + 1) else {
                    return StorageNamed::Converted(None);
                };
                return StorageNamed::Converted(Some(self.interner.named(
                    "$storage",
                    "Exclusive",
                    vec![payload],
                )));
            }
        }
        StorageNamed::NotStorage
    }

    pub(super) fn convert_storage(
        &mut self,
        shape: &local_storage::StorageShape,
        depth: u8,
    ) -> Option<TypeRef> {
        use flick_ir::{StorageFieldMode, StorageOwner};
        let norm = self.checker.store.normalize(&Type::Row(shape.row.clone()));
        let mut tail = None;
        for t in norm.tails {
            match t {
                Type::Var(v) if tail.is_none() => tail = Some(v),
                Type::Skolem(id) if tail.is_none() => {
                    tail = Some(self.checker.store.skolem_name(id).to_owned());
                }
                Type::Meta(_) | Type::Error => return None,
                _ => {}
            }
        }
        let fields = norm
            .entries
            .iter()
            .map(|(label, slot)| {
                let (mode, ty) = local_storage::slot_parts(slot);
                let mode = match mode {
                    FieldMode::Plain => StorageFieldMode::Plain,
                    FieldMode::Mutable => StorageFieldMode::Mutable,
                    FieldMode::Atomic => StorageFieldMode::Atomic,
                };
                Some((label.name()?.to_owned(), mode, self.convert(ty, depth + 1)?))
            })
            .collect::<Option<_>>()?;
        let owner = match &shape.owner {
            local_storage::ShapeOwner::Local(r) => StorageOwner::Local(self.storage_region_name(r)),
            local_storage::ShapeOwner::Confined => StorageOwner::Confined,
            local_storage::ShapeOwner::Exclusive => StorageOwner::Exclusive,
        };
        Some(self.interner.storage_handle_with_tail(owner, fields, tail))
    }

    pub(super) fn convert_slot(&mut self, slot: &Type, depth: u8) -> Option<TypeRef> {
        let (mode, ty) = local_storage::slot_parts(slot);
        let inner = self.convert(ty, depth)?;
        Some(match mode {
            FieldMode::Plain => inner,
            FieldMode::Mutable => self.interner.named("$storage", "MutableSlot", vec![inner]),
            FieldMode::Atomic => self.interner.named("$storage", "AtomicSlot", vec![inner]),
        })
    }
}
