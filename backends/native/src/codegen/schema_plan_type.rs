//! Type-directed [`NativeSchemaPlan`] resolution from Flick IR types (`Schema`,
//! `Codec`, records, tuples, lists, options, results, and nominal ADTs).

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, ValueRep};
use flick_ir::{IrType, Lang, TypeInterner, TypeRef, cmp_utf16};

use super::expr::FnLower;
use super::schema_plan::{NativeAdtVariant, NativeCodecKind, NativeSchemaPlan};
use super::types::{LlvmType, lang_of};

fn expand_alias(
    program: &flick_ir::Program,
    index: &super::program_index::ProgramIndex,
    ty: &TypeRef,
) -> Option<TypeRef> {
    let IrType::Named { module, name, args } = &**ty else {
        return None;
    };
    let td = index.find_type_decl(program, module, name)?;
    let alias = td.alias.as_ref()?;
    if args.is_empty() {
        return Some(alias.clone());
    }
    if td.params.len() != args.len() {
        return None;
    }
    let pairs: Vec<(&str, &TypeRef)> = td
        .params
        .iter()
        .map(String::as_str)
        .zip(args.iter())
        .collect();
    let mut interner = TypeInterner::new();
    Some(alias.substitute(&pairs, &mut interner))
}

impl FnLower<'_> {
    pub(super) fn unfold_ty(&self, ty: &TypeRef) -> TypeRef {
        let mut cur = ty.clone();
        for _ in 0..10 {
            match expand_alias(self.program, &self.catalog.index, &cur) {
                Some(next) => cur = next,
                None => break,
            }
        }
        cur
    }

    /// Builds a [`NativeSchemaPlan`] directly from a concrete value expression's
    /// Flick type (guarantees exact `UnboxedCatalog` layout agreement).
    pub(super) fn plan_from_val_expr_ty(&mut self, expr: &SpecExpr) -> Option<NativeSchemaPlan> {
        let ty = expr.ty.as_ref().or(match &expr.rep {
            ValueRep::Unboxed(t) => Some(t),
            ValueRep::Boxed => None,
        })?;
        let mut vis = BTreeSet::new();
        self.plan_from_type(ty, 0, &mut vis)
    }

    /// Builds a [`NativeSchemaPlan`] from the `Ok` payload of a `Result e a` return type.
    #[expect(dead_code, reason = "helper for Result ok-payload plan resolution")]
    pub(super) fn plan_from_result_ok_ty(
        &mut self,
        ret_ty: Option<&TypeRef>,
    ) -> Option<NativeSchemaPlan> {
        let u = self.unfold_ty(ret_ty?);
        let IrType::Named { module, name, args } = &*u else {
            return None;
        };
        if (lang_of(self.program, module, name) == Some(Lang::Result) || name == "Result")
            && args.len() == 2
        {
            let mut vis = BTreeSet::new();
            self.plan_from_type(&args[1], 0, &mut vis)
        } else {
            None
        }
    }

    pub(super) fn make_list_plan(&self, elem: NativeSchemaPlan) -> NativeSchemaPlan {
        let elem_ty = elem.llvm_type();
        let ptr_bytes = if self.rt.profile.pointer_bits == 32 {
            4
        } else {
            8
        };
        let (elem_storage, elem_size, elem_kind) = match elem_ty {
            LlvmType::Ptr => (LlvmType::Ptr, ptr_bytes, 1),
            LlvmType::Agg(id) if self.catalog.get(id).has_ptr => (LlvmType::Ptr, ptr_bytes, 1),
            other => (other, self.catalog.byte_size(other).max(1), 0),
        };
        NativeSchemaPlan::List {
            elem: Box::new(elem),
            elem_ty,
            elem_storage,
            elem_size,
            elem_kind,
        }
    }

    pub(super) fn unwrap_schema_type(&self, ty: &TypeRef) -> Option<TypeRef> {
        let u = self.unfold_ty(ty);
        let IrType::Named { module, name, args } = &*u else {
            return None;
        };
        if (lang_of(self.program, module, name) == Some(Lang::Schema) || name == "Schema")
            && args.len() == 1
        {
            Some(args[0].clone())
        } else {
            None
        }
    }

    pub(super) fn plan_from_schema_expr_ty(&mut self, expr: &SpecExpr) -> Option<NativeSchemaPlan> {
        let inner = self.unwrap_schema_type(expr.ty.as_ref()?)?;
        let mut vis = BTreeSet::new();
        self.plan_from_type(&inner, 0, &mut vis)
    }

    pub(super) fn unwrap_codec_val_type(&self, ty: Option<&TypeRef>) -> Option<TypeRef> {
        let u = self.unfold_ty(ty?);
        let IrType::Named { name, args, .. } = &*u else {
            return None;
        };
        if (name == "PureCodec" || name == "Codec") && args.len() == 2 {
            Some(args[1].clone())
        } else if name == "Codec" && args.len() == 4 {
            Some(args[3].clone())
        } else {
            None
        }
    }

    pub(super) fn plan_from_codec_expr_ty(&mut self, expr: &SpecExpr) -> Option<NativeCodecKind> {
        let u = self.unfold_ty(expr.ty.as_ref()?);
        let IrType::Named { name, args, .. } = &*u else {
            return None;
        };
        let (wire_ty, val_ty) = if (name == "PureCodec" || name == "Codec") && args.len() == 2 {
            (&args[0], &args[1])
        } else if name == "Codec" && args.len() == 4 {
            (&args[2], &args[3])
        } else {
            return None;
        };
        let mut vis = BTreeSet::new();
        let plan = self.plan_from_type(val_ty, 0, &mut vis)?;
        let wu = self.unfold_ty(wire_ty);
        if let IrType::Named { module, name, .. } = &*wu {
            if name == "Json" {
                return Some(NativeCodecKind::Json(plan));
            }
            if module == "Fln" && name == "Value" {
                return Some(NativeCodecKind::Fln(plan));
            }
        }
        None
    }

    pub(super) fn plan_from_type(
        &mut self,
        ty: &TypeRef,
        depth: usize,
        vis: &mut BTreeSet<String>,
    ) -> Option<NativeSchemaPlan> {
        if depth > 16 {
            return None;
        }
        let u = self.unfold_ty(ty);
        match &*u {
            IrType::Record { fields, .. } if fields.len() <= 64 => {
                let rec_ty = self.catalog.resolve_type(self.program, &u);
                let mut sorted: Vec<(String, TypeRef)> =
                    fields.iter().map(|(l, t)| (l.clone(), t.clone())).collect();
                sorted.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
                let mut out = Vec::with_capacity(sorted.len());
                for (l, ft) in sorted {
                    let fp = self.plan_from_type(&ft, depth + 1, vis)?;
                    let flt = self.catalog.resolve_type(self.program, &ft);
                    out.push((l, fp, flt));
                }
                Some(NativeSchemaPlan::Record {
                    fields: out,
                    rec_ty,
                })
            }
            IrType::Tuple(items) => {
                let tup_ty = self.catalog.resolve_type(self.program, &u);
                let mut out = Vec::with_capacity(items.len());
                for it in items {
                    let ip = self.plan_from_type(it, depth + 1, vis)?;
                    let ilt = self.catalog.resolve_type(self.program, it);
                    out.push((ip, ilt));
                }
                Some(NativeSchemaPlan::Tuple { items: out, tup_ty })
            }
            IrType::Named { module, name, args } => {
                if name == "Unknown" || name == "Json" {
                    return Some(NativeSchemaPlan::Unknown);
                }
                match (lang_of(self.program, module, name), args.as_slice()) {
                    (Some(Lang::Unit), []) => Some(NativeSchemaPlan::Unit),
                    (Some(Lang::Bool), []) => Some(NativeSchemaPlan::Bool),
                    (Some(Lang::Int), []) => Some(NativeSchemaPlan::Int),
                    (Some(Lang::Int8), []) => Some(NativeSchemaPlan::Int8),
                    (Some(Lang::Int16), []) => Some(NativeSchemaPlan::Int16),
                    (Some(Lang::Int64), []) => Some(NativeSchemaPlan::Int64),
                    (Some(Lang::UInt8), []) => Some(NativeSchemaPlan::UInt8),
                    (Some(Lang::UInt16), []) => Some(NativeSchemaPlan::UInt16),
                    (Some(Lang::UInt32), []) => Some(NativeSchemaPlan::UInt32),
                    (Some(Lang::UInt64), []) => Some(NativeSchemaPlan::UInt64),
                    (Some(Lang::Float), []) => Some(NativeSchemaPlan::Float),
                    (Some(Lang::Float32), []) => Some(NativeSchemaPlan::Float32),
                    (Some(Lang::String), []) => Some(NativeSchemaPlan::String),
                    (Some(Lang::BigInt), []) => Some(NativeSchemaPlan::BigInt),
                    (Some(Lang::List), [elem]) => {
                        let ep = self.plan_from_type(elem, depth + 1, vis)?;
                        Some(self.make_list_plan(ep))
                    }
                    (Some(Lang::Option), [inner]) => {
                        let ip = self.plan_from_type(inner, depth + 1, vis)?;
                        let inner_ty = self.catalog.resolve_type(self.program, inner);
                        let opt_ty = self.catalog.resolve_type(self.program, &u);
                        Some(NativeSchemaPlan::Option {
                            inner: Box::new(ip),
                            inner_ty,
                            opt_ty,
                        })
                    }
                    (Some(Lang::Result), [err, ok]) => {
                        let ep = self.plan_from_type(err, depth + 1, vis)?;
                        let op = self.plan_from_type(ok, depth + 1, vis)?;
                        let err_ty = self.catalog.resolve_type(self.program, err);
                        let ok_ty = self.catalog.resolve_type(self.program, ok);
                        let res_ty = self.catalog.resolve_type(self.program, &u);
                        Some(NativeSchemaPlan::Result {
                            err: Box::new(ep),
                            ok: Box::new(op),
                            err_ty,
                            ok_ty,
                            res_ty,
                        })
                    }
                    _ => self.plan_from_nominal_adt(module, name, args, &u, depth, vis),
                }
            }
            _ => None,
        }
    }

    fn plan_from_nominal_adt(
        &mut self,
        module: &str,
        name: &str,
        args: &[TypeRef],
        full_ty: &TypeRef,
        depth: usize,
        vis: &mut BTreeSet<String>,
    ) -> Option<NativeSchemaPlan> {
        let key = if args.is_empty() {
            format!("{module}.{name}")
        } else {
            format!("{module}.{name}<{args:?}>")
        };
        let adt_ty = self.catalog.resolve_type(self.program, full_ty);
        if !vis.insert(key.clone()) {
            return Some(NativeSchemaPlan::RecRef {
                key,
                llvm_ty: adt_ty,
            });
        }
        let td = self
            .catalog
            .index
            .find_type_decl(self.program, module, name)?
            .clone();
        if td.constructors.is_empty() || td.params.len() != args.len() {
            vis.remove(&key);
            return None;
        }
        let pairs: Vec<(&str, &TypeRef)> = td
            .params
            .iter()
            .map(String::as_str)
            .zip(args.iter())
            .collect();
        let mut interner = TypeInterner::new();
        let is_enum = !td.error && td.constructors.iter().all(|c| c.fields.is_empty());
        let mut variants = Vec::with_capacity(td.constructors.len());
        for c in &td.constructors {
            let tag = self.registry.lookup(module, &c.name)?.tag;
            let mut fields = Vec::with_capacity(c.fields.len());
            for ft in &c.fields {
                let inst = if pairs.is_empty() {
                    ft.clone()
                } else {
                    ft.substitute(&pairs, &mut interner)
                };
                let fp = self.plan_from_type(&inst, depth + 1, vis)?;
                let flt = self.catalog.resolve_type(self.program, &inst);
                fields.push((fp, flt));
            }
            variants.push(NativeAdtVariant {
                name: c.name.clone(),
                tag,
                fields,
            });
        }
        vis.remove(&key);
        Some(NativeSchemaPlan::Adt {
            rec_key: Some(key),
            variants,
            adt_ty,
            is_enum,
        })
    }
}
