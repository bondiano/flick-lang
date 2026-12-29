//! Pairs WIT Canonical ABI types with `backends/native` LLVM value layouts (`#2542`).

use std::collections::BTreeMap;
use std::rc::Rc;

use flick_backend_support::Known;
use flick_ir::{IrType, Lang, Program, TypeRef, cmp_utf16};
use flick_wit::{Names, field_name, is_bytes};
use wit_parser::{
    Function as WitFunction, Int, Resolve, SizeAlign, Tuple, Type, TypeDefKind, TypeId, WorldId,
};

use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;
use super::unboxed_util::{build_subst, find_type_decl, substitute_type};

pub use super::wit_types::{WitCallShape, WitCase, WitKind, WitMember, WitShape};

/// Builder pairing WIT types with Flick `IrType` and `UnboxedCatalog` layouts.
pub struct WitShapeBuilder<'a> {
    pub resolve: &'a Resolve,
    pub program: &'a Program,
    pub catalog: &'a mut UnboxedCatalog,
    lang: Known<'a>,
    sizes: SizeAlign,
    names: Names,
    cache: BTreeMap<(Type, TypeRef), Rc<WitShape>>,
}

struct ExpectedCase {
    name: String,
    ty: Option<Type>,
    unit_field: bool,
}

fn word(size: usize) -> Result<u32, String> {
    u32::try_from(size).map_err(|_| "WIT value exceeds the wasm32 address space".to_owned())
}

const fn tag_width(tag: Int) -> u32 {
    match tag {
        Int::U8 => 1,
        Int::U16 => 2,
        Int::U32 => 4,
        Int::U64 => 8,
    }
}

impl<'a> WitShapeBuilder<'a> {
    pub fn new(
        resolve: &'a Resolve,
        world: WorldId,
        program: &'a Program,
        catalog: &'a mut UnboxedCatalog,
    ) -> Result<Self, String> {
        let mut sizes = SizeAlign::default();
        sizes.fill(resolve).map_err(|e| e.to_string())?;
        Ok(Self {
            resolve,
            program,
            catalog,
            lang: Known::of(&program.lang),
            sizes,
            names: Names::for_world(resolve, world),
            cache: BTreeMap::new(),
        })
    }

    /// Pairs a WIT function with its monomorphic Flick function type.
    pub fn pair_call(
        &mut self,
        func: &WitFunction,
        mut ty: &TypeRef,
    ) -> Result<WitCallShape, String> {
        let mut params = Vec::new();
        if func.params.is_empty() {
            let (param, result) = arrow(ty)?;
            self.expect_unit(param)?;
            ty = result;
        }
        for param in &func.params {
            let (arg, result) = arrow(ty)?;
            params.push(
                self.shape(param.ty, arg)
                    .map_err(|e| format!("parameter {}: {e}", param.name))?,
            );
            ty = result;
        }
        let result = if let Some(res) = func.result {
            Some(self.shape(res, ty).map_err(|e| format!("result: {e}"))?)
        } else {
            self.expect_unit(ty)?;
            None
        };
        Ok(WitCallShape { params, result })
    }

    pub fn expect_unit(&self, ty: &TypeRef) -> Result<(), String> {
        let expanded = self.expand_alias(ty);
        if matches!(&*expanded, IrType::Named { module, name, args } if args.is_empty() && self.lang.is(Lang::Unit, module, name))
        {
            Ok(())
        } else {
            Err(format!(
                "expected Flick Unit for an empty WIT value, found {ty}"
            ))
        }
    }

    pub fn shape(&mut self, wit: Type, ty: &TypeRef) -> Result<Rc<WitShape>, String> {
        let expanded = self.expand_alias(ty);
        let key = (wit, expanded.clone());
        if let Some(cached) = self.cache.get(&key) {
            return Ok(Rc::clone(cached));
        }
        let llvm_ty = self.catalog.resolve_type(self.program, &expanded);
        let definition = match wit {
            Type::Id(id) => self.resolve.types[id].name.as_deref(),
            _ => None,
        };
        let kind = self.kind(wit, &expanded).map_err(|e| {
            format!(
                "WIT {} and Flick {ty}: {e}",
                definition.map_or_else(|| format!("{wit:?}"), str::to_owned)
            )
        })?;
        let shape = Rc::new(WitShape {
            size: word(self.sizes.size(&wit).size_wasm32())?,
            align: word(self.sizes.align(&wit).align_wasm32())?,
            llvm_ty,
            flick_ty: expanded,
            kind,
        });
        self.cache.insert(key, Rc::clone(&shape));
        Ok(shape)
    }

    fn expand_alias(&self, ty: &TypeRef) -> TypeRef {
        let mut cur = ty.clone();
        for _ in 0..16 {
            let IrType::Named { module, name, args } = &*cur else {
                break;
            };
            let Some(decl) = find_type_decl(self.program, module, name) else {
                break;
            };
            let Some(alias) = &decl.alias else {
                break;
            };
            if decl.params.len() != args.len() {
                break;
            }
            let subst = build_subst(&decl.params, args);
            cur = substitute_type(alias, &subst);
        }
        cur
    }

    fn kind(&mut self, wit: Type, ty: &TypeRef) -> Result<WitKind, String> {
        let role = match wit {
            Type::Bool => Lang::Bool,
            Type::S8 => Lang::Int8,
            Type::U8 => Lang::UInt8,
            Type::S16 => Lang::Int16,
            Type::U16 => Lang::UInt16,
            Type::S32 => Lang::Int,
            Type::U32 | Type::Char => Lang::UInt32,
            Type::S64 => Lang::Int64,
            Type::U64 => Lang::UInt64,
            Type::F32 => Lang::Float32,
            Type::F64 => Lang::Float,
            Type::String => Lang::String,
            Type::Id(id) => return self.defined(id, ty),
            Type::ErrorContext => return Err("unsupported WIT error-context".into()),
        };
        self.expect_lang_zero_args(ty, role)?;
        Ok(if wit == Type::String {
            WitKind::String
        } else {
            WitKind::Scalar(wit)
        })
    }

    fn defined(&mut self, id: TypeId, ty: &TypeRef) -> Result<WitKind, String> {
        let def = &self.resolve.types[id];
        match &def.kind {
            TypeDefKind::Type(target) => self.kind(*target, ty),
            kind if is_bytes(self.resolve, kind) => {
                self.expect_lang_zero_args(ty, Lang::Bytes)?;
                Ok(WitKind::Bytes)
            }
            TypeDefKind::List(item) => {
                let args = self.lang_args(ty, Lang::List)?;
                let [element] = args else {
                    return Err("expected one Flick list element type".into());
                };
                let elem = self.shape(*item, element)?;
                let (storage_ty, elem_size, elem_kind) = super::collections::collection_elem_layout(
                    self.program,
                    self.catalog,
                    Some(element),
                    32,
                );
                Ok(WitKind::List {
                    elem,
                    storage_ty,
                    elem_size,
                    elem_kind,
                })
            }
            TypeDefKind::Record(r) => self.record(r, ty),
            TypeDefKind::Tuple(tuple) => self.tuple(tuple, ty),
            TypeDefKind::Flags(flags) => self.flags(flags, ty),
            TypeDefKind::Enum(e) => {
                let cases = e
                    .cases
                    .iter()
                    .map(|c| self.expected(id, &c.name, None))
                    .collect::<Result<Vec<_>, _>>()?;
                self.variant(ty, e.tag(), &cases)
            }
            TypeDefKind::Variant(v) => {
                let cases = v
                    .cases
                    .iter()
                    .map(|c| self.expected(id, &c.name, c.ty))
                    .collect::<Result<Vec<_>, _>>()?;
                self.variant(ty, v.tag(), &cases)
            }
            TypeDefKind::Option(item) => {
                let _ = self.lang_args(ty, Lang::Option)?;
                let cases = [
                    self.role_case(Lang::None, None, false)?,
                    self.role_case(Lang::Some, Some(*item), false)?,
                ];
                self.variant(ty, Int::U8, &cases)
            }
            TypeDefKind::Result(r) => {
                let _ = self.lang_args(ty, Lang::Result)?;
                let cases = [
                    self.role_case(Lang::Ok, r.ok, r.ok.is_none())?,
                    self.role_case(Lang::Err, r.err, r.err.is_none())?,
                ];
                self.variant(ty, Int::U8, &cases)
            }
            other => Err(format!("unsupported WIT {}", other.as_str())),
        }
    }

    fn record(&mut self, r: &wit_parser::Record, ty: &TypeRef) -> Result<WitKind, String> {
        let flick_fields = Self::sorted_closed_record_fields(ty, r.fields.len())?;
        let flick_slot_tys: Vec<LlvmType> = flick_fields
            .iter()
            .map(|(_, fty)| self.catalog.resolve_type(self.program, fty))
            .collect();
        let offsets = self.sizes.field_offsets(r.fields.iter().map(|f| &f.ty));
        let mut members = Vec::with_capacity(r.fields.len());
        for (field, (at, _)) in r.fields.iter().zip(offsets) {
            let label = field_name(&field.name);
            let (flick_index, (_, fty)) = flick_fields
                .iter()
                .enumerate()
                .find(|(_, (fl, _))| *fl == label)
                .ok_or_else(|| format!("missing Flick record label {label}"))?;
            let shape = self
                .shape(field.ty, fty)
                .map_err(|e| format!("field {}: {e}", field.name))?;
            members.push(WitMember {
                canonical_offset: word(at.size_wasm32())?,
                flick_index,
                shape,
            });
        }
        Ok(WitKind::Product {
            members,
            flick_slot_tys,
        })
    }

    fn tuple(&mut self, tuple: &Tuple, ty: &TypeRef) -> Result<WitKind, String> {
        match tuple.types.as_slice() {
            [] => {
                self.expect_unit(ty)?;
                return Ok(WitKind::Unit);
            }
            [one] => return Ok(WitKind::Identity(self.shape(*one, ty)?)),
            _ => {}
        }
        let IrType::Tuple(elems) = &**ty else {
            return Err("expected Flick tuple".into());
        };
        if elems.len() != tuple.types.len() {
            return Err("tuple lengths differ".into());
        }
        let flick_slot_tys: Vec<LlvmType> = elems
            .iter()
            .map(|et| self.catalog.resolve_type(self.program, et))
            .collect();
        let mut members = Vec::with_capacity(elems.len());
        for (idx, ((offset, wit), fty)) in self
            .sizes
            .field_offsets(&tuple.types)
            .into_iter()
            .zip(elems)
            .enumerate()
        {
            members.push(WitMember {
                canonical_offset: word(offset.size_wasm32())?,
                flick_index: idx,
                shape: self.shape(*wit, fty)?,
            });
        }
        Ok(WitKind::Product {
            members,
            flick_slot_tys,
        })
    }

    fn flags(&mut self, flags: &wit_parser::Flags, ty: &TypeRef) -> Result<WitKind, String> {
        let flick_fields = Self::sorted_closed_record_fields(ty, flags.flags.len())?;
        let mut bit_to_flick_slot = Vec::with_capacity(flags.flags.len());
        for flag in &flags.flags {
            let label = field_name(&flag.name);
            let (idx, (_, fty)) = flick_fields
                .iter()
                .enumerate()
                .find(|(_, (fl, _))| *fl == label)
                .ok_or_else(|| format!("missing Flick flag label {label}"))?;
            self.shape(Type::Bool, fty)?;
            bit_to_flick_slot.push(idx);
        }
        Ok(WitKind::Flags {
            bit_to_flick_slot,
            flick_slot_count: flick_fields.len(),
        })
    }

    fn variant(
        &mut self,
        ty: &TypeRef,
        tag: Int,
        expected_cases: &[ExpectedCase],
    ) -> Result<WitKind, String> {
        let IrType::Named { module, name, args } = &**ty else {
            return Err("expected a Flick algebraic data type".into());
        };
        let decl = find_type_decl(self.program, module, name)
            .ok_or_else(|| format!("unknown Flick ADT `{module}.{name}`"))?;
        if decl.constructors.len() != expected_cases.len() {
            return Err("variant case counts differ".into());
        }
        if decl.params.len() != args.len() {
            return Err("ADT type argument count mismatch".into());
        }
        let subst = build_subst(&decl.params, args);
        let at = self
            .sizes
            .payload_offset(tag, expected_cases.iter().map(|c| c.ty.as_ref()));
        let canonical_payload = word(at.size_wasm32())?;
        let mut cases = Vec::with_capacity(expected_cases.len());
        for exp in expected_cases {
            let (ctor_idx, ctor) = decl
                .constructors
                .iter()
                .enumerate()
                .find(|(_, c)| c.name == exp.name)
                .ok_or_else(|| format!("missing Flick constructor {}", exp.name))?;
            let concrete_fields: Vec<TypeRef> = ctor
                .fields
                .iter()
                .map(|f| substitute_type(f, &subst))
                .collect();
            let flick_field_tys: Vec<LlvmType> = if !decl.params.is_empty() && !decl.error {
                vec![LlvmType::Ptr; concrete_fields.len()]
            } else {
                concrete_fields
                    .iter()
                    .map(|f| self.catalog.resolve_type(self.program, f))
                    .collect()
            };
            let payload = match (exp.ty, exp.unit_field, concrete_fields.as_slice()) {
                (Some(wit), false, [field_ty]) => Some(WitMember {
                    canonical_offset: canonical_payload,
                    flick_index: 0,
                    shape: self.shape(wit, field_ty)?,
                }),
                (None, true, [field_ty]) => {
                    self.expect_unit(field_ty)?;
                    None
                }
                (None, false, []) => None,
                _ => {
                    return Err(format!("constructor {} has a different payload", exp.name));
                }
            };
            cases.push(WitCase {
                flick_tag: u32::try_from(ctor_idx).unwrap_or(0),
                payload,
                unit_field: exp.unit_field,
                flick_field_tys,
            });
        }
        Ok(WitKind::Variant {
            width: tag_width(tag),
            cases,
        })
    }

    fn sorted_closed_record_fields(
        ty: &TypeRef,
        expected_count: usize,
    ) -> Result<Vec<(String, TypeRef)>, String> {
        let IrType::Record { fields, tail } = &**ty else {
            return Err("expected a Flick structural record".into());
        };
        if tail.is_some() {
            return Err("expected a closed Flick structural record".into());
        }
        if fields.len() != expected_count {
            return Err("record field counts differ".into());
        }
        let mut sorted: Vec<(String, TypeRef)> = fields.clone();
        sorted.sort_by(|a, b| cmp_utf16(&a.0, &b.0));
        Ok(sorted)
    }

    fn expected(&self, id: TypeId, name: &str, ty: Option<Type>) -> Result<ExpectedCase, String> {
        let ctor = self
            .names
            .constructor(id, name)
            .ok_or_else(|| format!("no generated constructor for WIT case {name}"))?;
        Ok(ExpectedCase {
            name: ctor.into(),
            ty,
            unit_field: false,
        })
    }

    fn role_case(
        &self,
        role: Lang,
        ty: Option<Type>,
        unit_field: bool,
    ) -> Result<ExpectedCase, String> {
        let (_, name) = self
            .lang
            .get(role)
            .ok_or_else(|| format!("missing Flick constructor role {}", role.name()))?;
        Ok(ExpectedCase {
            name: name.into(),
            ty,
            unit_field,
        })
    }

    fn expect_lang_zero_args(&self, ty: &TypeRef, role: Lang) -> Result<(), String> {
        if let IrType::Named { module, name, args } = &**ty
            && args.is_empty()
            && self.lang.is(role, module, name)
        {
            return Ok(());
        }
        Err(format!("expected Flick {} type", role.name()))
    }

    fn lang_args<'t>(&self, ty: &'t TypeRef, role: Lang) -> Result<&'t [TypeRef], String> {
        if let IrType::Named { module, name, args } = &**ty
            && self.lang.is(role, module, name)
        {
            return Ok(args);
        }
        Err(format!("expected Flick {} type", role.name()))
    }
}

fn arrow(ty: &TypeRef) -> Result<(&TypeRef, &TypeRef), String> {
    let IrType::Fun { param, result, .. } = &**ty else {
        return Err(format!("expected a Flick function, found {ty}"));
    };
    Ok((param, result))
}
