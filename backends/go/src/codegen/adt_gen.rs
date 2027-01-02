//! Eligibility, layout selection, and expression emission for closed ADTs
//! (by-value structs for nonrecursive ADTs, typed Go pointers for recursive ADTs).

use std::collections::{BTreeMap, HashSet};

use flick_backend_support::Known;
use flick_backend_support::names as js_names;
use flick_ir::{Constructor, IrType, Lang, Rep, TypeDecl, TypeInterner, TypeRef};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::adt::{AdtField, AdtOps, AdtRepr, AdtShape, AdtSlot, AdtVariant, struct_size_align};
use super::adt_ptr::{concrete_type_hash, select_ptr_repr};
use super::go_type::{GoType, MAX_LAYOUT_DEPTH, TypeDecls, Typed, Want, unfold_head};
use super::layout::{Code, list};
use super::own;
use super::tuple::is_ordering_type;

/// Maximum number of constructors supported by a `uint8` discriminant.
const MAX_ADT_VARIANTS: usize = 255;

/// Maximum estimated 64-bit Go struct size (in bytes) for passing an ADT by value;
/// larger non-recursive closed ADTs promote to `AdtRepr::PtrTagged`.
const MAX_ADT_BYTES: usize = 128;

fn check_template<'a>(
    lang: &Known,
    decls: &'a TypeDecls<'_>,
    module: &str,
    name: &str,
) -> Option<(&'a TypeDecl, Option<&'a str>, bool, bool)> {
    if lang.is(Lang::Option, module, name)
        || is_ordering_type(lang, module, name)
        || lang.is(Lang::Errors, module, name)
        || lang.is(Lang::ServiceImpl, module, name)
        || lang.is(Lang::Field, module, name)
    {
        return None;
    }
    let is_result = lang.is(Lang::Result, module, name);
    let info = decls.get(&(module, name))?;
    if !is_result && (info.native_repr || !own::is_owned_adt_type(info.own, module, name)) {
        return None;
    }
    let decl = info.decl;
    if decl.alias.is_some()
        || decl.error
        || decl.constructors.is_empty()
        || decl.constructors.len() > MAX_ADT_VARIANTS
    {
        return None;
    }
    for ctor in &decl.constructors {
        if ctor.rep != Rep::Tagged
            || !ctor.constraints.is_empty()
            || !ctor.existentials.is_empty()
            || ctor.result_args.is_some()
        {
            return None;
        }
    }
    let is_recursive = is_recursive_decl(decls, module, name);
    Some((decl, info.package, is_result, is_recursive))
}

/// Checks whether `(start_mod, start_name)` reaches itself through constructor
/// field types in `decls` (direct or mutual recursion across modules).
pub(super) fn is_recursive_decl(decls: &TypeDecls, start_mod: &str, start_name: &str) -> bool {
    decls.cached_is_recursive(start_mod, start_name, || {
        is_recursive_decl_uncached(decls, start_mod, start_name)
    })
}

fn is_recursive_decl_uncached(decls: &TypeDecls, start_mod: &str, start_name: &str) -> bool {
    fn walk_type(
        decls: &TypeDecls<'_>,
        ty: &IrType,
        target: (&str, &str),
        seen: &mut HashSet<(String, String)>,
    ) -> bool {
        match ty {
            IrType::Named { module, name, args } => {
                if module == target.0 && name == target.1 {
                    return true;
                }
                if args.iter().any(|a| walk_type(decls, a, target, seen)) {
                    return true;
                }
                if let Some(info) = decls.get(&(module.as_str(), name.as_str()))
                    && seen.insert((module.clone(), name.clone()))
                {
                    if let Some(alias) = &info.decl.alias
                        && walk_type(decls, alias, target, seen)
                    {
                        return true;
                    }
                    for ctor in &info.decl.constructors {
                        if ctor
                            .fields
                            .iter()
                            .any(|f| walk_type(decls, f, target, seen))
                        {
                            return true;
                        }
                    }
                }
                false
            }
            IrType::Var(_) => false,
            IrType::App { head, args } => {
                walk_type(decls, head, target, seen)
                    || args.iter().any(|a| walk_type(decls, a, target, seen))
            }
            IrType::Fun { param, result, .. } => {
                walk_type(decls, param, target, seen) || walk_type(decls, result, target, seen)
            }
            IrType::Tuple(items) => items.iter().any(|t| walk_type(decls, t, target, seen)),
            IrType::Record { fields, .. } => fields
                .iter()
                .any(|(_, t)| walk_type(decls, t, target, seen)),
            IrType::Forall { body, .. } => walk_type(decls, body, target, seen),
            IrType::Exists { contract, body, .. } => {
                walk_type(decls, contract, target, seen) || walk_type(decls, body, target, seen)
            }
        }
    }

    let Some(start) = decls.get(&(start_mod, start_name)) else {
        return false;
    };
    let mut seen = HashSet::new();
    for ctor in &start.decl.constructors {
        if ctor
            .fields
            .iter()
            .any(|f| walk_type(decls, f, (start_mod, start_name), &mut seen))
        {
            return true;
        }
    }
    false
}

/// Whether `ty` is ground and agreement-invariant as a concrete ADT type argument.
fn is_concrete_arg(lang: &Known, decls: &TypeDecls, ty: &IrType, depth: usize) -> bool {
    if depth > MAX_LAYOUT_DEPTH {
        return false;
    }
    let Ok(unfolded) = unfold_head(decls, ty) else {
        return false;
    };
    match &*unfolded {
        IrType::Var(_) | IrType::App { .. } | IrType::Exists { .. } | IrType::Forall { .. } => {
            false
        }
        IrType::Fun { param, result, .. } => {
            is_concrete_arg(lang, decls, param, depth + 1)
                && is_concrete_arg(lang, decls, result, depth + 1)
        }
        IrType::Tuple(items) => items
            .iter()
            .all(|t| is_concrete_arg(lang, decls, t, depth + 1)),
        IrType::Record { fields, tail } => {
            tail.is_none()
                && fields
                    .iter()
                    .all(|(_, t)| is_concrete_arg(lang, decls, t, depth + 1))
        }
        IrType::Named { module, name, args } => {
            if lang.is(Lang::Errors, module, name)
                || lang.is(Lang::ServiceImpl, module, name)
                || lang.is(Lang::Field, module, name)
            {
                return false;
            }
            args.iter()
                .all(|a| is_concrete_arg(lang, decls, a, depth + 1))
        }
    }
}

fn variant_tag(
    lang: &Known,
    module: &str,
    ty: &str,
    ctor_name: &str,
    package: Option<&str>,
    is_result: bool,
) -> String {
    if is_result {
        if lang.is(Lang::Ok, module, ctor_name) {
            return "Success".to_owned();
        }
        if lang.is(Lang::Err, module, ctor_name) {
            return "Failure".to_owned();
        }
    }
    let dummy = Constructor {
        module: module.to_owned(),
        ty: ty.to_owned(),
        name: ctor_name.to_owned(),
        arity: 0,
        rep: Rep::Tagged,
        dicts: 0,
        fields: Vec::new(),
        type_args: Vec::new(),
    };
    js_names::tag(&dummy, package)
}

impl AdtShape {
    /// Whether `ty` names a parameterized eligible ADT template that could
    /// instantiate to a closed `AdtShape` under some type substitution.
    pub(super) fn could_be_adt_under_subst(lang: &Known, decls: &TypeDecls, ty: &IrType) -> bool {
        let Ok(unfolded) = unfold_head(decls, ty) else {
            return true;
        };
        let IrType::Named { module, name, .. } = &*unfolded else {
            return false;
        };
        let Some((decl, _, _, _)) = check_template(lang, decls, module, name) else {
            return false;
        };
        !decl.params.is_empty()
    }

    /// Whether `ty` names a parameterized recursive eligible ADT template that
    /// could instantiate to a pointer `AdtShape` under some type substitution.
    pub(super) fn could_be_ptr_adt_under_subst(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
    ) -> bool {
        let Ok(unfolded) = unfold_head(decls, ty) else {
            return true;
        };
        let IrType::Named { module, name, .. } = &*unfolded else {
            return false;
        };
        let Some((decl, _, _, is_recursive)) = check_template(lang, decls, module, name) else {
            return false;
        };
        is_recursive && !decl.params.is_empty()
    }

    /// Computes the closed ADT representation for `ty` when eligible.
    ///
    /// Substitution-invariant: every type argument and every constructor field
    /// is concrete and agreement-invariant, so `of(σ(T)) == of(T)` whenever
    /// `of(T)` is `Some`.
    pub(super) fn of(lang: &Known, decls: &TypeDecls, ty: Option<&IrType>) -> Option<AdtShape> {
        Self::of_depth(lang, decls, ty, 0)
    }

    pub(super) fn of_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: Option<&IrType>,
        depth: usize,
    ) -> Option<AdtShape> {
        let raw_ty = ty?;
        decls.cached_adt(raw_ty, depth, || {
            Self::of_depth_uncached(lang, decls, raw_ty, depth)
        })
    }

    fn of_depth_uncached(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
        depth: usize,
    ) -> Option<AdtShape> {
        if depth > MAX_LAYOUT_DEPTH {
            return None;
        }
        let unfolded = unfold_head(decls, ty).ok()?;
        let IrType::Named { module, name, args } = &*unfolded else {
            return None;
        };
        let (decl, package, is_result, is_recursive) = check_template(lang, decls, module, name)?;
        if args.len() != decl.params.len() {
            return None;
        }
        if !args
            .iter()
            .all(|a| is_concrete_arg(lang, decls, a, depth + 1))
        {
            return None;
        }

        if !is_recursive {
            let (variants, slots) = Self::build_variants(
                lang, decls, module, name, decl, package, is_result, args, depth,
            )?;
            let has_disc = variants.len() > 1;
            let (size, _) = struct_size_align(&slots, has_disc);
            let repr = if size <= MAX_ADT_BYTES {
                AdtRepr::Value
            } else {
                AdtRepr::PtrTagged {
                    type_hash: concrete_type_hash(decls, module, name, args),
                }
            };
            return Some(AdtShape {
                module: module.clone(),
                name: name.clone(),
                parameterized: !decl.params.is_empty(),
                is_result,
                repr,
                variants,
                slots,
                group: None,
                group_index: 0,
            });
        }

        let type_hash = concrete_type_hash(decls, module, name, args);
        let repr = select_ptr_repr(decl, type_hash);
        Self::of_ptr_depth(
            lang, decls, module, name, decl, package, is_result, &repr, args, depth, type_hash,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "constructs variants and pooled slots from unpacked declaration metadata"
    )]
    pub(super) fn build_variants(
        lang: &Known,
        decls: &TypeDecls,
        module: &str,
        name: &str,
        decl: &TypeDecl,
        package: Option<&str>,
        is_result: bool,
        args: &[TypeRef],
        depth: usize,
    ) -> Option<(Vec<AdtVariant>, Vec<AdtSlot>)> {
        let subst: Vec<(&str, &TypeRef)> = decl
            .params
            .iter()
            .map(String::as_str)
            .zip(args.iter())
            .collect();
        let mut interner = TypeInterner::new();
        let mut raw_variants: Vec<(String, String, Vec<AdtSlot>)> =
            Vec::with_capacity(decl.constructors.len());

        for ctor in &decl.constructors {
            let mut field_slots = Vec::with_capacity(ctor.fields.len());
            for fty in &ctor.fields {
                let resolved = if subst.is_empty() {
                    fty.clone()
                } else {
                    fty.substitute(&subst, &mut interner)
                };
                field_slots.push(AdtSlot::of_depth(lang, decls, &resolved, depth + 1)?);
            }
            let tag = variant_tag(lang, module, name, &ctor.name, package, is_result);
            raw_variants.push((ctor.name.clone(), tag, field_slots));
        }

        let slots = pool_adt_slots(&raw_variants);

        let mut variants = Vec::with_capacity(raw_variants.len());
        for (vname, tag, fslots) in raw_variants {
            let mut used = vec![false; slots.len()];
            let mut fields = Vec::with_capacity(fslots.len());
            for slot in fslots {
                let pool = if matches!(slot, AdtSlot::Unit) {
                    None
                } else {
                    let idx = slots
                        .iter()
                        .enumerate()
                        .position(|(i, s)| !used[i] && *s == slot)
                        .expect("slot pooled by max multiplicity");
                    used[idx] = true;
                    Some(idx)
                };
                fields.push(AdtField { slot, pool });
            }
            variants.push(AdtVariant {
                name: vname,
                tag,
                fields,
            });
        }

        Some((variants, slots))
    }
}

fn pool_adt_slots(raw_variants: &[(String, String, Vec<AdtSlot>)]) -> Vec<AdtSlot> {
    let mut max_counts: BTreeMap<AdtSlot, usize> = BTreeMap::new();
    for (_, _, fslots) in raw_variants {
        let mut per_variant: BTreeMap<AdtSlot, usize> = BTreeMap::new();
        for s in fslots {
            if !matches!(s, AdtSlot::Unit) {
                *per_variant.entry(s.clone()).or_insert(0) += 1;
            }
        }
        for (s, count) in per_variant {
            let entry = max_counts.entry(s).or_insert(0);
            *entry = (*entry).max(count);
        }
    }
    let mut slots: Vec<AdtSlot> = Vec::new();
    for (slot, count) in max_counts {
        for _ in 0..count {
            slots.push(slot.clone());
        }
    }
    slots.sort_by(|a, b| a.layout_rank().cmp(&b.layout_rank()).then_with(|| a.cmp(b)));
    slots
}

impl<'a> Gen<'a> {
    pub(super) fn adt_shape_of(&self, ty: Option<&IrType>) -> Option<AdtShape> {
        let decls = self.decls?;
        AdtShape::of(self.input.lang, decls, ty)
    }

    pub(super) fn register_adt(&mut self, shape: &AdtShape) {
        super::order::merge_adt_shape(&mut self.adt_shapes, shape, AdtOps::default());
    }

    pub(super) fn register_adt_ops(&mut self, shape: &AdtShape, ops: AdtOps) {
        super::order::merge_adt_shape(&mut self.adt_shapes, shape, ops);
    }

    /// Resolves the target `AdtShape` and variant index for constructing `c`
    /// under `want` and expression type `ty`. Returns `None` for `Want::Value`
    /// so erased sites build `*T_...` / `*flickrt.Data` directly.
    pub(super) fn adt_con_target(
        &self,
        c: &Constructor,
        ty: Option<&IrType>,
        want: Want<'_>,
    ) -> Option<(AdtShape, usize)> {
        if c.rep != Rep::Tagged || c.dicts > 0 {
            return None;
        }
        let shape = match want {
            Want::Exact(GoType::Adt(s)) => s.clone(),
            Want::Any => self.adt_shape_of(ty)?,
            Want::Value | Want::Exact(_) => return None,
        };
        let vi = shape.variant_index(c)?;
        Some((shape, vi))
    }

    /// Emits a saturated closed ADT constructor as a Go value struct or typed pointer.
    pub(super) fn adt_con_call(
        &mut self,
        shape: &AdtShape,
        vi: usize,
        all: &[Code<'a>],
    ) -> Typed<'a> {
        let a = self.a;
        self.register_adt(shape);
        if shape.is_nil_variant(vi) {
            let nil = a.alloc_str(&shape.nil_literal());
            return Typed {
                code: Code::leaf(a, nil),
                ty: Some(GoType::Adt(shape.clone())),
            };
        }
        let stem = a.alloc_str(&shape.go_type_stem());
        let variant = &shape.variants[vi];
        let mut items: Vec<Document<'a>> = Vec::with_capacity(variant.fields.len() + 1);
        if shape.has_discriminant() && (vi != 0 || !variant.fields.is_empty()) {
            items.push(docvec![a, "Tag: ", vi]);
        }
        let has_side_unit = variant
            .fields
            .iter()
            .zip(all)
            .any(|(f, code)| f.pool.is_none() && !code.atomic);
        let mut resolved: Vec<Code<'a>> = all.to_vec();
        if has_side_unit {
            let last_unit = variant
                .fields
                .iter()
                .zip(all)
                .rposition(|(f, code)| f.pool.is_none() && !code.atomic)
                .unwrap_or(0);
            for (field, code) in variant
                .fields
                .iter()
                .zip(resolved.iter_mut())
                .take(last_unit + 1)
            {
                if field.pool.is_none() {
                    self.discard_code(*code);
                } else if !code.atomic {
                    let t = self.temp();
                    let fty = shape.slot_go_type(&field.slot);
                    if let Some(gt) = &fty {
                        self.register_go_type(gt);
                    }
                    let go_ty = self.go_type_name(fty.as_ref());
                    self.emit(docvec![a, "var ", t, " ", go_ty, " = ", *code]);
                    self.emit_guard(t);
                    *code = self.code(t);
                }
            }
        }
        for (field, code) in variant.fields.iter().zip(resolved) {
            if let Some(pool) = field.pool {
                items.push(docvec![a, "F", pool, ": ", code.doc]);
            }
        }
        if matches!(shape.repr, AdtRepr::PtrTagged { .. }) && variant.fields.is_empty() {
            let singleton = a.alloc_str(&shape.singleton_name(vi));
            return Typed {
                code: Code::leaf(a, singleton),
                ty: Some(GoType::Adt(shape.clone())),
            };
        }
        let prefix = if shape.is_pointer() { "&" } else { "" };
        let doc = if items.is_empty() {
            docvec![a, prefix, stem, "{}"]
        } else {
            list(a, docvec![a, prefix, stem, "{"], items, "}")
        };
        Typed {
            code: doc.into(),
            ty: Some(GoType::Adt(shape.clone())),
        }
    }
}
