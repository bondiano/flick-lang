//! Unboxed small-aggregate representation catalog and LLVM SSA struct lowering (`#2534`).
//!
//! Reuses Flick's monomorphic layout and non-recursiveness rules so small immutable
//! ADTs (e.g. `Step = Add Int Int | Scale Int Int`, `Option Int`, `Result Int Int`),
//! pairs/tuples, and closed records stay in LLVM SSA registers instead of allocating
//! `flick_rc_alloc` heap objects. Recursive or large aggregates remain heap-managed
//! (`LlvmType::Ptr`), with explicit boxing/unboxing adapters only at boundaries
//! where representation actually changes.

use flick_ir::{Constructor, IrType, Lang, Program, TypeRef, cmp_utf16};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::target::TargetProfile;
use super::types::{AggId, LlvmType, is_payload_free_enum, lang_of};
use super::unboxed_util::{
    build_subst, find_recursive_nominal_types, find_type_decl, is_monomorphic, substitute_type,
    type_cache_key,
};

pub use super::unboxed_coerce::emit_coerce_agg;
pub use super::unboxed_emit::{
    emit_box_value, emit_construct_unboxed, emit_extract_unboxed_field, emit_test_unboxed_tag,
    emit_unbox_value,
};
pub use super::unboxed_eq::emit_unboxed_eq;

/// Maximum number of payload fields admitted for unboxed aggregate unboxing.
pub const MAX_UNBOXED_FIELDS: usize = 4;

/// Maximum estimated byte footprint for an unboxed aggregate passed by value.
pub const MAX_UNBOXED_BYTES: u32 = 32;

/// Maximum packed 64-bit scalar payload words for heterogeneous scalar sums.
pub const MAX_PACKED_WORDS: usize = 3;

/// Maximum recursive type-alias expansion hops to guard against cyclic aliases.
const MAX_ALIAS_DEPTH: u8 = 16;

/// Structural encoding of one registered `%flick_agg_<id>` LLVM struct type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum AggKind {
    /// Zero-tag product: tuple `(T0, ...)`, closed record, or single-constructor ADT.
    Product,
    /// Two-variant option-like sum (`{ i1, T }`, `false` = nullary, `true` = payload).
    OptionTag {
        nullary_tag: u32,
        payload_tag: u32,
        payload_ty: LlvmType,
    },
    /// Multi-constructor ADT whose constructors share uniform field types per slot:
    /// `{ i32 tag, F0, F1, ... }`.
    TaggedUniform { ctor_arities: BTreeMap<u32, usize> },
    /// Multi-constructor pure-scalar ADT with heterogeneous field types packed into
    /// `{ i32 tag, i64, ... }`.
    TaggedPacked {
        ctor_fields: BTreeMap<u32, Vec<LlvmType>>,
    },
}

/// Complete layout descriptor for one `%flick_agg_<id>` value type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AggLayout {
    pub id: AggId,
    pub kind: AggKind,
    /// Exact LLVM element types inside `%flick_agg_<id> = type { ... }`.
    pub fields: Vec<LlvmType>,
    /// Whether any field (directly or transitively) holds a heap-managed `LlvmType::Ptr`.
    pub has_ptr: bool,
    /// Conservative aligned byte size on the target profile.
    pub byte_size: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct AggKey {
    kind: AggKind,
    fields: Vec<LlvmType>,
}

/// Deterministic catalog of unboxed aggregate types for one compilation unit.
#[derive(Debug, Clone)]
pub struct UnboxedCatalog {
    pointer_bits: u8,
    recursive_nominal: BTreeSet<(String, String)>,
    layouts: Vec<AggLayout>,
    by_key: BTreeMap<AggKey, AggId>,
    type_cache: BTreeMap<String, LlvmType>,
    resolving: BTreeSet<String>,
}

impl UnboxedCatalog {
    /// Builds a fresh catalog for `program` and `profile`, precomputing recursive
    /// nominal types so cyclic ADTs remain boxed behind `LlvmType::Ptr`.
    #[must_use]
    pub fn build(program: &Program, profile: TargetProfile) -> Self {
        let recursive_nominal = find_recursive_nominal_types(program);
        Self {
            pointer_bits: profile.pointer_bits,
            recursive_nominal,
            layouts: Vec::new(),
            by_key: BTreeMap::new(),
            type_cache: BTreeMap::new(),
            resolving: BTreeSet::new(),
        }
    }

    /// Forces a nominal type `(module, name)` to stay boxed behind `LlvmType::Ptr`.
    pub fn force_boxed(&mut self, module: &str, name: &str) {
        self.recursive_nominal
            .insert((module.to_owned(), name.to_owned()));
        self.type_cache.clear();
    }

    /// Returns the registered layout for `id`.
    #[must_use]
    pub fn get(&self, id: AggId) -> &AggLayout {
        &self.layouts[id.0 as usize]
    }

    /// Returns all registered aggregate definitions in deterministic ID order.
    #[must_use]
    pub fn layouts(&self) -> &[AggLayout] {
        &self.layouts
    }

    /// Whether values of `ty` own (directly or transitively) any heap `LlvmType::Ptr`.
    #[must_use]
    pub fn is_managed(&self, ty: LlvmType) -> bool {
        match ty {
            LlvmType::Ptr => true,
            LlvmType::Agg(id) => self.get(id).has_ptr,
            _ => false,
        }
    }

    /// Returns the conservative byte footprint of `ty` on this target.
    #[must_use]
    pub fn byte_size(&self, ty: LlvmType) -> u32 {
        match ty {
            LlvmType::Agg(id) => self.get(id).byte_size,
            other => other.slot_bytes(self.pointer_bits),
        }
    }

    /// Returns the alignment of `ty` on this target.
    #[must_use]
    pub fn align_of(&self, ty: LlvmType) -> u32 {
        match ty {
            LlvmType::Agg(id) => self
                .get(id)
                .fields
                .iter()
                .map(|&f| self.align_of(f))
                .max()
                .unwrap_or(1),
            other => other.slot_bytes(self.pointer_bits).max(1),
        }
    }

    /// Resolves a concrete Flick [`TypeRef`] to its canonical, depth-independent
    /// LLVM representation (scalar, unboxed `Agg`, or boxed `Ptr`).
    pub fn resolve_type(&mut self, program: &Program, ty: &TypeRef) -> LlvmType {
        let key = type_cache_key(ty);
        if let Some(&cached) = self.type_cache.get(&key) {
            return cached;
        }
        if !self.resolving.insert(key.clone()) {
            return LlvmType::Ptr;
        }
        let resolved = self.resolve_type_uncached(program, ty, 0);
        self.resolving.remove(&key);
        self.type_cache.insert(key, resolved);
        resolved
    }

    /// Resolves the enclosing ADT type of a constructor reference, preferring `expr_ty`
    /// when concrete and falling back to `ctor.{module, ty, type_args}`.
    pub fn resolve_ctor_type(
        &mut self,
        program: &Program,
        ctor: &Constructor,
        expr_ty: Option<&TypeRef>,
    ) -> LlvmType {
        if let Some(ty) = expr_ty
            && matches!(&**ty, IrType::Named { .. })
        {
            return self.resolve_type(program, ty);
        }
        let synth = TypeRef::new(IrType::Named {
            module: ctor.module.clone(),
            name: ctor.ty.clone(),
            args: ctor.type_args.clone(),
        });
        self.resolve_type(program, &synth)
    }

    /// Resolves the concrete LLVM field types for one constructor instantiation.
    pub fn resolve_ctor_fields(
        &mut self,
        program: &Program,
        ctor: &Constructor,
        adt_ty: Option<&TypeRef>,
    ) -> Vec<LlvmType> {
        if !ctor.fields.is_empty() && ctor.fields.iter().all(is_monomorphic) {
            return ctor
                .fields
                .iter()
                .map(|f| self.resolve_type(program, f))
                .collect();
        }
        let Some(decl) = find_type_decl(program, &ctor.module, &ctor.ty) else {
            return Vec::new();
        };
        let Some(cdecl) = decl.constructors.iter().find(|c| c.name == ctor.name) else {
            return Vec::new();
        };
        let args: &[TypeRef] = match adt_ty.map(|t| &**t) {
            Some(IrType::Named { args, .. }) if !args.is_empty() => args,
            _ => &ctor.type_args,
        };
        let subst = build_subst(&decl.params, args);
        cdecl
            .fields
            .iter()
            .map(|f| {
                let inst = substitute_type(f, &subst);
                self.resolve_type(program, &inst)
            })
            .collect()
    }

    /// Formats all `%flick_agg_<id> = type { ... }` declarations for `ModuleWriter::finish`.
    #[must_use]
    pub fn format_type_defs(&self) -> String {
        let mut out = String::new();
        for layout in &self.layouts {
            let _ = write!(out, "%flick_agg_{} = type {{ ", layout.id.0);
            for (idx, &fty) in layout.fields.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                out.push_str(&fty.ir_name());
            }
            out.push_str(" }\n");
        }
        out
    }

    fn resolve_type_uncached(
        &mut self,
        program: &Program,
        ty: &TypeRef,
        alias_depth: u8,
    ) -> LlvmType {
        match &**ty {
            IrType::Named { module, name, args } => {
                if let Some(lang) = lang_of(program, module, name) {
                    match lang {
                        Lang::Bool => return LlvmType::I1,
                        Lang::Int8 | Lang::UInt8 => return LlvmType::I8,
                        Lang::Int16 | Lang::UInt16 => return LlvmType::I16,
                        Lang::Int | Lang::UInt32 | Lang::Unit => return LlvmType::I32,
                        Lang::Int64 | Lang::UInt64 => return LlvmType::I64,
                        Lang::Float32 => return LlvmType::F32,
                        Lang::Float => return LlvmType::F64,
                        Lang::Option | Lang::Result => {
                            // Eligible for nominal ADT unboxing below.
                        }
                        _ => return LlvmType::Ptr,
                    }
                }
                if let Some(decl) = find_type_decl(program, module, name)
                    && let Some(alias_body) = &decl.alias
                    && decl.params.len() == args.len()
                    && alias_depth < MAX_ALIAS_DEPTH
                {
                    let subst = build_subst(&decl.params, args);
                    let expanded = substitute_type(alias_body, &subst);
                    return self.resolve_type_uncached(program, &expanded, alias_depth + 1);
                }
                if args.is_empty() && is_payload_free_enum(program, module, name) {
                    return LlvmType::I32;
                }
                if !is_monomorphic(ty) {
                    return LlvmType::Ptr;
                }
                if self
                    .recursive_nominal
                    .contains(&(module.clone(), name.clone()))
                {
                    return LlvmType::Ptr;
                }
                self.try_unbox_nominal(program, module, name, args)
                    .unwrap_or(LlvmType::Ptr)
            }
            IrType::Tuple(elems) => {
                if elems.is_empty()
                    || elems.len() > MAX_UNBOXED_FIELDS
                    || !elems.iter().all(is_monomorphic)
                {
                    return LlvmType::Ptr;
                }
                let field_tys: Vec<LlvmType> = elems
                    .iter()
                    .map(|e| self.resolve_type(program, e))
                    .collect();
                self.try_register_product(field_tys)
                    .unwrap_or(LlvmType::Ptr)
            }
            IrType::Record { fields, tail } => {
                if tail.is_some()
                    || fields.is_empty()
                    || fields.len() > MAX_UNBOXED_FIELDS
                    || !fields.iter().all(|(_, t)| is_monomorphic(t))
                {
                    return LlvmType::Ptr;
                }
                let mut sorted: Vec<(&String, &TypeRef)> =
                    fields.iter().map(|(l, t)| (l, t)).collect();
                sorted.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
                let field_tys: Vec<LlvmType> = sorted
                    .into_iter()
                    .map(|(_, t)| self.resolve_type(program, t))
                    .collect();
                self.try_register_product(field_tys)
                    .unwrap_or(LlvmType::Ptr)
            }
            IrType::Fun { .. }
            | IrType::Var(_)
            | IrType::App { .. }
            | IrType::Forall { .. }
            | IrType::Exists { .. } => LlvmType::Ptr,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "classifies nominal ADT into Product, OptionTag, TaggedUniform, TaggedPacked, or boxed Ptr"
    )]
    fn try_unbox_nominal(
        &mut self,
        program: &Program,
        module: &str,
        name: &str,
        args: &[TypeRef],
    ) -> Option<LlvmType> {
        let decl = find_type_decl(program, module, name)?;
        if decl.constructors.is_empty() || decl.params.len() != args.len() {
            return None;
        }
        if decl
            .constructors
            .iter()
            .any(|c| !c.existentials.is_empty() || !c.constraints.is_empty())
        {
            return None;
        }
        if decl.constructors.iter().all(|c| c.fields.is_empty()) {
            return Some(LlvmType::I32);
        }

        let subst = build_subst(&decl.params, args);
        let mut ctor_field_tys: Vec<(u32, Vec<LlvmType>)> =
            Vec::with_capacity(decl.constructors.len());
        for (idx, ctor) in decl.constructors.iter().enumerate() {
            let tag = u32::try_from(idx).ok()?;
            let mut ftys = Vec::with_capacity(ctor.fields.len());
            for f in &ctor.fields {
                let inst = substitute_type(f, &subst);
                ftys.push(self.resolve_type(program, &inst));
            }
            ctor_field_tys.push((tag, ftys));
        }

        // 1. Single-constructor product ADT (`MkPair Int String`, etc.): no tag needed.
        if ctor_field_tys.len() == 1 {
            let (_, fields) = ctor_field_tys.pop()?;
            if fields.is_empty() {
                return Some(LlvmType::I32);
            }
            if fields.len() > MAX_UNBOXED_FIELDS {
                return None;
            }
            return self.try_register_product(fields);
        }

        // 2. Two-variant Option-like sum (`None | Some T`): `{ i1, T }`.
        if ctor_field_tys.len() == 2 {
            let (t0, f0) = &ctor_field_tys[0];
            let (t1, f1) = &ctor_field_tys[1];
            let option_shape = if f0.is_empty() && f1.len() == 1 {
                Some((*t0, *t1, f1[0]))
            } else if f1.is_empty() && f0.len() == 1 {
                Some((*t1, *t0, f0[0]))
            } else {
                None
            };
            if let Some((nullary_tag, payload_tag, payload_ty)) = option_shape {
                let fields = vec![LlvmType::I1, payload_ty];
                let bytes = self.struct_byte_size(&fields);
                if bytes <= MAX_UNBOXED_BYTES {
                    let id = self.register(
                        AggKind::OptionTag {
                            nullary_tag,
                            payload_tag,
                            payload_ty,
                        },
                        fields,
                        bytes,
                    );
                    return Some(LlvmType::Agg(id));
                }
                return None;
            }
        }

        // 3. Multi-constructor uniform slots (`Step = Add Int Int | Scale Int Int`, `Result Int Int`):
        // `{ i32 tag, F0, F1, ... }`.
        let max_arity = ctor_field_tys
            .iter()
            .map(|(_, f)| f.len())
            .max()
            .unwrap_or(0);
        if max_arity <= MAX_UNBOXED_FIELDS {
            let mut slot_tys: Vec<Option<LlvmType>> = vec![None; max_arity];
            let mut uniform = true;
            for (_, ftys) in &ctor_field_tys {
                for (pos, &ft) in ftys.iter().enumerate() {
                    match slot_tys[pos] {
                        None => slot_tys[pos] = Some(ft),
                        Some(prev) if prev == ft => {}
                        Some(_) => {
                            uniform = false;
                            break;
                        }
                    }
                }
                if !uniform {
                    break;
                }
            }
            if uniform {
                let mut fields = Vec::with_capacity(1 + max_arity);
                fields.push(LlvmType::I32);
                for slot in slot_tys {
                    fields.push(slot.unwrap_or(LlvmType::I32));
                }
                let bytes = self.struct_byte_size(&fields);
                if bytes <= MAX_UNBOXED_BYTES {
                    let ctor_arities: BTreeMap<u32, usize> = ctor_field_tys
                        .iter()
                        .map(|(tag, ftys)| (*tag, ftys.len()))
                        .collect();
                    let id = self.register(AggKind::TaggedUniform { ctor_arities }, fields, bytes);
                    return Some(LlvmType::Agg(id));
                }
            }
        }

        // 4. Multi-constructor pure-scalar heterogeneous sum packed into `{ i32, i64, ... }`.
        let all_scalar = ctor_field_tys
            .iter()
            .all(|(_, ftys)| ftys.iter().all(|t| t.is_scalar()));
        if all_scalar && max_arity <= MAX_PACKED_WORDS {
            let mut fields = Vec::with_capacity(1 + max_arity);
            fields.push(LlvmType::I32);
            for _ in 0..max_arity {
                fields.push(LlvmType::I64);
            }
            let bytes = self.struct_byte_size(&fields);
            if bytes <= MAX_UNBOXED_BYTES {
                let ctor_fields: BTreeMap<u32, Vec<LlvmType>> =
                    ctor_field_tys.into_iter().collect();
                let id = self.register(AggKind::TaggedPacked { ctor_fields }, fields, bytes);
                return Some(LlvmType::Agg(id));
            }
        }

        None
    }

    fn try_register_product(&mut self, fields: Vec<LlvmType>) -> Option<LlvmType> {
        let bytes = self.struct_byte_size(&fields);
        if bytes > MAX_UNBOXED_BYTES {
            return None;
        }
        let id = self.register(AggKind::Product, fields, bytes);
        Some(LlvmType::Agg(id))
    }

    fn register(&mut self, kind: AggKind, fields: Vec<LlvmType>, byte_size: u32) -> AggId {
        let key = AggKey {
            kind: kind.clone(),
            fields: fields.clone(),
        };
        if let Some(&id) = self.by_key.get(&key) {
            return id;
        }
        let id = AggId(u32::try_from(self.layouts.len()).unwrap_or(u32::MAX));
        let has_ptr = fields.iter().any(|&f| self.is_managed(f));
        self.layouts.push(AggLayout {
            id,
            kind,
            fields,
            has_ptr,
            byte_size,
        });
        self.by_key.insert(key, id);
        id
    }

    fn struct_byte_size(&self, fields: &[LlvmType]) -> u32 {
        let mut offset = 0u32;
        let mut max_align = 1u32;
        for &ft in fields {
            let align = self.align_of(ft).max(1);
            max_align = max_align.max(align);
            offset = (offset + align - 1) & !(align - 1);
            offset = offset.saturating_add(self.byte_size(ft));
        }
        (offset + max_align - 1) & !(max_align - 1)
    }
}
