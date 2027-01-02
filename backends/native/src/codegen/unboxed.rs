//! Unboxed small-aggregate representation catalog and LLVM SSA struct lowering (`#2534`).

use flick_ir::{Constructor, IrType, Program, TypeRef, cmp_utf16};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::ptr;
use std::rc::Rc;

use super::program_index::ProgramIndex;
use super::target::TargetProfile;
use super::types::{AggId, LlvmType};
use super::unboxed_util::{
    build_subst, find_recursive_nominal_types, is_monomorphic, resolve_primitive_fast,
    substitute_type, type_cache_key,
};

pub use super::unboxed_coerce::emit_coerce_agg;
pub use super::unboxed_emit::{
    emit_box_value, emit_construct_unboxed, emit_extract_unboxed_field, emit_test_unboxed_tag,
    emit_unbox_value,
};
pub use super::unboxed_eq::emit_unboxed_eq;

/// Max payload fields, byte footprint, and packed scalar words for unboxed aggregates.
pub const MAX_UNBOXED_FIELDS: usize = 4;
pub const MAX_UNBOXED_BYTES: u32 = 32;
pub const MAX_PACKED_WORDS: usize = 3;
const MAX_ALIAS_DEPTH: u8 = 16;

/// Structural encoding of one `%flick_agg_<id>` LLVM struct type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum AggKind {
    Product,
    OptionTag {
        nullary_tag: u32,
        payload_tag: u32,
        payload_ty: LlvmType,
    },
    TaggedUniform {
        ctor_arities: BTreeMap<u32, usize>,
    },
    TaggedPacked {
        ctor_fields: BTreeMap<u32, Vec<LlvmType>>,
    },
}

/// Complete layout descriptor for one `%flick_agg_<id>` value type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AggLayout {
    pub id: AggId,
    pub kind: AggKind,
    pub fields: Vec<LlvmType>,
    pub has_ptr: bool,
    pub byte_size: u32,
    pub record_labels: Option<Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct AggKey {
    kind: AggKind,
    fields: Vec<LlvmType>,
    record_labels: Option<Vec<String>>,
}

/// Deterministic catalog of unboxed aggregate types for one compilation unit.
#[derive(Debug, Clone)]
pub struct UnboxedCatalog {
    pointer_bits: u8,
    recursive_nominal: Rc<BTreeSet<(String, String)>>,
    pub(crate) index: Rc<ProgramIndex>,
    layouts: Vec<AggLayout>,
    by_key: BTreeMap<AggKey, AggId>,
    type_cache: HashMap<String, LlvmType>,
    ptr_cache: HashMap<usize, (TypeRef, LlvmType)>,
    pub(crate) adapt_cache: HashMap<(usize, bool), (TypeRef, bool)>,
    resolving: BTreeSet<String>,
}

impl UnboxedCatalog {
    #[must_use]
    pub fn build(program: &Program, profile: TargetProfile) -> Self {
        let recursive_nominal = Rc::new(find_recursive_nominal_types(program));
        let index = Rc::new(ProgramIndex::build(program));
        Self {
            pointer_bits: profile.pointer_bits,
            recursive_nominal,
            index,
            layouts: Vec::new(),
            by_key: BTreeMap::new(),
            type_cache: HashMap::new(),
            ptr_cache: HashMap::new(),
            adapt_cache: HashMap::new(),
            resolving: BTreeSet::new(),
        }
    }

    pub fn force_boxed(&mut self, module: &str, name: &str) {
        Rc::make_mut(&mut self.recursive_nominal).insert((module.to_owned(), name.to_owned()));
        self.type_cache.clear();
        self.ptr_cache.clear();
        self.adapt_cache.clear();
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

    pub fn resolve_type(&mut self, program: &Program, ty: &TypeRef) -> LlvmType {
        if let Some(fast) = resolve_primitive_fast(program, ty) {
            return fast;
        }
        let ptr_key = ptr::from_ref::<IrType>(&**ty) as usize;
        if let Some(&(_, cached)) = self.ptr_cache.get(&ptr_key) {
            return cached;
        }
        let key = type_cache_key(ty);
        if let Some(&cached) = self.type_cache.get(&key) {
            self.ptr_cache.insert(ptr_key, (ty.clone(), cached));
            return cached;
        }
        if !self.resolving.insert(key.clone()) {
            return LlvmType::Ptr;
        }
        let resolved = self.resolve_type_uncached(program, ty, 0);
        self.resolving.remove(&key);
        self.type_cache.insert(key, resolved);
        self.ptr_cache.insert(ptr_key, (ty.clone(), resolved));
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
        let Some(decl) = self.index.find_type_decl(program, &ctor.module, &ctor.ty) else {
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
        self.format_type_defs_from(0)
    }

    pub fn format_type_defs_from(&self, start: usize) -> String {
        let mut out = String::new();
        for layout in self.layouts.get(start..).unwrap_or_default() {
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
        if let Some(fast) = resolve_primitive_fast(program, ty) {
            return fast;
        }
        match &**ty {
            IrType::Named { module, name, args } => {
                if let Some(decl) = self.index.find_type_decl(program, module, name)
                    && let Some(alias_body) = &decl.alias
                    && decl.params.len() == args.len()
                    && alias_depth < MAX_ALIAS_DEPTH
                {
                    let subst = build_subst(&decl.params, args);
                    let expanded = substitute_type(alias_body, &subst);
                    return self.resolve_type_uncached(program, &expanded, alias_depth + 1);
                }
                if args.is_empty() && self.index.is_payload_free_enum(module, name) {
                    return LlvmType::I32;
                }
                if args.is_empty() && self.index.is_string_literal_enum(module, name) {
                    return LlvmType::Ptr;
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
                self.try_register_product(field_tys, None)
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
                let labels: Vec<String> = sorted.iter().map(|(l, _)| (*l).clone()).collect();
                let field_tys: Vec<LlvmType> = sorted
                    .into_iter()
                    .map(|(_, t)| self.resolve_type(program, t))
                    .collect();
                self.try_register_product(field_tys, Some(labels))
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
        let decl = self.index.find_type_decl(program, module, name)?;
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
            return self.try_register_product(fields, None);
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

    pub(super) fn try_register_product(
        &mut self,
        fields: Vec<LlvmType>,
        record_labels: Option<Vec<String>>,
    ) -> Option<LlvmType> {
        let bytes = self.struct_byte_size(&fields);
        if bytes > MAX_UNBOXED_BYTES {
            return None;
        }
        let id = self.register_with_labels(AggKind::Product, fields, bytes, record_labels);
        Some(LlvmType::Agg(id))
    }

    pub(super) fn register(
        &mut self,
        kind: AggKind,
        fields: Vec<LlvmType>,
        byte_size: u32,
    ) -> AggId {
        self.register_with_labels(kind, fields, byte_size, None)
    }

    fn register_with_labels(
        &mut self,
        kind: AggKind,
        fields: Vec<LlvmType>,
        byte_size: u32,
        record_labels: Option<Vec<String>>,
    ) -> AggId {
        let key = AggKey {
            kind: kind.clone(),
            fields: fields.clone(),
            record_labels: record_labels.clone(),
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
            record_labels,
        });
        self.by_key.insert(key, id);
        id
    }

    pub fn reset_to_len(&mut self, base_len: usize) {
        if self.layouts.len() == base_len {
            return;
        }
        for layout in self.layouts.drain(base_len..) {
            self.by_key.remove(&AggKey {
                kind: layout.kind,
                fields: layout.fields,
                record_labels: layout.record_labels,
            });
        }
        let limit = u32::try_from(base_len).unwrap_or(u32::MAX);
        self.type_cache
            .retain(|_, ty| !matches!(*ty, LlvmType::Agg(id) if id.0 >= limit));
        self.ptr_cache
            .retain(|_, (_, ty)| !matches!(*ty, LlvmType::Agg(id) if id.0 >= limit));
    }

    pub(super) fn struct_byte_size(&self, fields: &[LlvmType]) -> u32 {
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
