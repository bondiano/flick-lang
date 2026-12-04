//! Pair canonical wasm32 memory placements with the seed's concrete Flick layouts.

use std::collections::BTreeMap;
use std::rc::Rc;
use std::result;

use flick_backend_support::Known;
use flick_backend_support::layout::{
    DataLayout, FieldLayout, LayoutEngine, Primitive, PrimitiveTable, RecordLayout, TypeLayout,
    TypeRepr,
};
use flick_ir::{IrType, Lang, Program, TypeRef};
use flick_wit::{Names, field_name, is_bytes};
use wit_parser::{Int, Resolve, SizeAlign, Tuple, Type, TypeDefKind, TypeId, WorldId};

#[cfg(test)]
mod tests;

#[derive(Debug)]
pub(super) struct Shape {
    pub size: u32,
    pub align: u32,
    pub flick: TypeLayout,
    pub kind: Kind,
}

impl Shape {
    pub fn owns_storage(&self) -> bool {
        match &self.kind {
            Kind::Scalar(_) | Kind::Unit => false,
            Kind::Identity(inner) => inner.owns_storage(),
            Kind::String
            | Kind::Bytes
            | Kind::List(_)
            | Kind::Product(_)
            | Kind::Flags(_)
            | Kind::Variant { .. } => true,
        }
    }
}

#[derive(Debug)]
pub(super) enum Kind {
    Scalar(Type),
    String,
    Bytes,
    List(Rc<Shape>),
    Product(Vec<Member>),
    Flags(Vec<FieldLayout>),
    Variant { width: u32, cases: Vec<Case> },
    Unit,
    Identity(Rc<Shape>),
}

#[derive(Debug)]
pub(super) struct Member {
    /// Byte offset from the canonical enclosing value's start.
    pub canonical: u32,
    pub flick: FieldLayout,
    pub shape: Rc<Shape>,
}

#[derive(Debug)]
pub(super) struct Case {
    /// Index in the active Flick data layout's variants, independent of WIT tag order.
    pub index: usize,
    pub field: Option<Member>,
}

pub(super) struct ShapeBuilder<'a> {
    resolve: &'a Resolve,
    layout: LayoutEngine<'a>,
    lang: Known<'a>,
    sizes: SizeAlign,
    names: Names,
    cache: BTreeMap<(Type, TypeRef), Rc<Shape>>,
}

type Result<T> = result::Result<T, String>;

fn word(size: usize) -> Result<u32> {
    u32::try_from(size).map_err(|_| "WIT value exceeds the wasm32 address space".to_owned())
}

fn tag_width(tag: Int) -> u32 {
    match tag {
        Int::U8 => 1,
        Int::U16 => 2,
        Int::U32 => 4,
        Int::U64 => 8,
    }
}

struct ExpectedCase {
    name: String,
    ty: Option<Type>,
    /// Flick represents an omitted result-arm payload by Unit, whereas its
    /// Option.None and named payload-free cases have zero fields.
    unit_field: bool,
}

impl<'a> ShapeBuilder<'a> {
    pub fn new(resolve: &'a Resolve, world: WorldId, program: &'a Program) -> Result<Self> {
        let mut sizes = SizeAlign::default();
        sizes.fill(resolve).map_err(|e| e.to_string())?;
        let layout =
            LayoutEngine::new(program, PrimitiveTable::target_32()).map_err(|e| e.to_string())?;
        Ok(Self {
            resolve,
            layout,
            lang: Known::of(&program.lang),
            sizes,
            names: Names::for_world(resolve, world),
            cache: BTreeMap::new(),
        })
    }

    /// The zero-WIT-parameter or absent-result representation on the Flick side.
    pub fn unit(&mut self, ty: &TypeRef) -> Result<Rc<Shape>> {
        let flick = self.layout.layout(ty).map_err(|e| e.to_string())?;
        if flick.repr != TypeRepr::Primitive(Primitive::Unit) {
            return Err(format!(
                "expected Flick Unit for an empty WIT value, found {ty}"
            ));
        }
        Ok(Rc::new(Shape {
            size: 0,
            align: 1,
            flick,
            kind: Kind::Unit,
        }))
    }

    pub fn shape(&mut self, wit: Type, ty: &TypeRef) -> Result<Rc<Shape>> {
        let key = (wit, ty.clone());
        if let Some(shape) = self.cache.get(&key) {
            return Ok(Rc::clone(shape));
        }
        let flick = self.layout.layout(ty).map_err(|e| e.to_string())?;
        let definition = match wit {
            Type::Id(id) => self.resolve.types[id].name.as_deref(),
            _ => None,
        };
        let kind = self.kind(wit, ty, &flick).map_err(|e| {
            format!(
                "WIT {} and Flick {ty}: {e}",
                definition.map_or_else(|| format!("{wit:?}"), str::to_owned)
            )
        })?;
        let value = Rc::new(Shape {
            size: word(self.sizes.size(&wit).size_wasm32())?,
            align: word(self.sizes.align(&wit).align_wasm32())?,
            flick,
            kind,
        });
        self.cache.insert(key, Rc::clone(&value));
        Ok(value)
    }

    fn kind(&mut self, wit: Type, ty: &TypeRef, flick: &TypeLayout) -> Result<Kind> {
        let expected = match wit {
            Type::Bool => Primitive::Bool,
            Type::S8 => Primitive::Int8,
            Type::U8 => Primitive::UInt8,
            Type::S16 => Primitive::Int16,
            Type::U16 => Primitive::UInt16,
            Type::S32 => Primitive::Int,
            Type::U32 | Type::Char => Primitive::UInt32,
            Type::S64 => Primitive::Int64,
            Type::U64 => Primitive::UInt64,
            Type::F32 => Primitive::Float32,
            Type::F64 => Primitive::Float,
            Type::String => Primitive::String,
            Type::Id(id) => return self.defined(id, ty, flick),
            Type::ErrorContext => return Err("unsupported WIT error-context".into()),
        };
        if flick.repr != TypeRepr::Primitive(expected) {
            return Err(format!("expected {expected:?}"));
        }
        Ok(if wit == Type::String {
            Kind::String
        } else {
            Kind::Scalar(wit)
        })
    }

    fn defined(&mut self, id: TypeId, ty: &TypeRef, flick: &TypeLayout) -> Result<Kind> {
        let def = &self.resolve.types[id];
        match &def.kind {
            TypeDefKind::Type(target) => self.kind(*target, ty, flick),
            kind if is_bytes(self.resolve, kind) => {
                if flick.repr != TypeRepr::Primitive(Primitive::Bytes) {
                    return Err("expected packed Flick Bytes".into());
                }
                Ok(Kind::Bytes)
            }
            TypeDefKind::List(item) => {
                let args = self.lang_args(ty, Lang::List)?;
                let [element] = args else {
                    return Err("expected one Flick list element type".into());
                };
                Ok(Kind::List(self.shape(*item, element)?))
            }
            TypeDefKind::Record(r) => {
                let record = record(flick, r.fields.len())?;
                let offsets = self.sizes.field_offsets(r.fields.iter().map(|f| &f.ty));
                let members = r
                    .fields
                    .iter()
                    .zip(offsets)
                    .map(|(field, (at, _))| {
                        let target = record_field(record, &field.name)?;
                        self.member(word(at.size_wasm32())?, field.ty, target)
                            .map_err(|e| format!("field {}: {e}", field.name))
                    })
                    .collect::<Result<_>>()?;
                Ok(Kind::Product(members))
            }
            TypeDefKind::Tuple(tuple) => self.tuple(tuple, ty, flick),
            TypeDefKind::Flags(flags) => {
                let layout = record(flick, flags.flags.len())?;
                let fields = flags
                    .flags
                    .iter()
                    .map(|flag| {
                        let field = record_field(layout, &flag.name)?;
                        self.shape(Type::Bool, &field.ty)?;
                        Ok(field.clone())
                    })
                    .collect::<Result<_>>()?;
                Ok(Kind::Flags(fields))
            }
            TypeDefKind::Enum(e) => {
                let cases = e
                    .cases
                    .iter()
                    .map(|c| self.expected(id, &c.name, None))
                    .collect::<Result<Vec<_>>>()?;
                self.variant(flick, e.tag(), &cases)
            }
            TypeDefKind::Variant(v) => {
                let cases = v
                    .cases
                    .iter()
                    .map(|c| self.expected(id, &c.name, c.ty))
                    .collect::<Result<Vec<_>>>()?;
                self.variant(flick, v.tag(), &cases)
            }
            TypeDefKind::Option(item) => {
                self.lang_args(ty, Lang::Option)?;
                let cases = [
                    self.role_case(Lang::None, None, false)?,
                    self.role_case(Lang::Some, Some(*item), false)?,
                ];
                self.variant(flick, Int::U8, &cases)
            }
            TypeDefKind::Result(r) => {
                self.lang_args(ty, Lang::Result)?;
                let cases = [
                    self.role_case(Lang::Ok, r.ok, r.ok.is_none())?,
                    self.role_case(Lang::Err, r.err, r.err.is_none())?,
                ];
                self.variant(flick, Int::U8, &cases)
            }
            other => Err(format!("unsupported WIT {}", other.as_str())),
        }
    }

    fn expected(&self, id: TypeId, name: &str, ty: Option<Type>) -> Result<ExpectedCase> {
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

    fn role_case(&self, role: Lang, ty: Option<Type>, unit_field: bool) -> Result<ExpectedCase> {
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

    fn lang_args<'t>(&self, ty: &'t TypeRef, role: Lang) -> Result<&'t [TypeRef]> {
        if let IrType::Named { module, name, args } = &**ty
            && self.lang.is(role, module, name)
        {
            return Ok(args);
        }
        Err(format!("expected Flick {} type", role.name()))
    }

    fn member(&mut self, canonical: u32, wit: Type, field: &FieldLayout) -> Result<Member> {
        Ok(Member {
            canonical,
            shape: self.shape(wit, &field.ty)?,
            flick: field.clone(),
        })
    }

    fn tuple(&mut self, tuple: &Tuple, ty: &TypeRef, flick: &TypeLayout) -> Result<Kind> {
        match tuple.types.as_slice() {
            [] => {
                self.unit(ty)?;
                return Ok(Kind::Unit);
            }
            [one] => return Ok(Kind::Identity(self.shape(*one, ty)?)),
            _ => {}
        }
        let TypeRepr::Tuple(layout) = &flick.repr else {
            return Err("expected Flick tuple".into());
        };
        if layout.fields.len() != tuple.types.len() {
            return Err("tuple lengths differ".into());
        }
        let members = self
            .sizes
            .field_offsets(&tuple.types)
            .into_iter()
            .zip(&layout.fields)
            .map(|((offset, wit), field)| self.member(word(offset.size_wasm32())?, *wit, field))
            .collect::<Result<_>>()?;
        Ok(Kind::Product(members))
    }

    fn variant(&mut self, flick: &TypeLayout, tag: Int, cases: &[ExpectedCase]) -> Result<Kind> {
        let TypeRepr::Data(layout) = &flick.repr else {
            return Err("expected a Flick algebraic data type".into());
        };
        if layout.variants.len() != cases.len() {
            return Err("variant case counts differ".into());
        }
        let at = self
            .sizes
            .payload_offset(tag, cases.iter().map(|c| c.ty.as_ref()));
        let payload = word(at.size_wasm32())?;
        let cases = cases
            .iter()
            .map(|case| self.case(layout, payload, case))
            .collect::<Result<_>>()?;
        Ok(Kind::Variant {
            width: tag_width(tag),
            cases,
        })
    }

    fn case(&mut self, layout: &DataLayout, canonical: u32, case: &ExpectedCase) -> Result<Case> {
        let (index, variant) = layout
            .variants
            .iter()
            .enumerate()
            .find(|(_, v)| v.name == case.name)
            .ok_or_else(|| format!("missing Flick constructor {}", case.name))?;
        if !variant.dicts.is_empty() {
            return Err(format!(
                "constructor {} carries class dictionaries",
                case.name
            ));
        }
        let field = match (case.ty, case.unit_field, variant.fields.as_slice()) {
            (Some(wit), false, [field]) => Some(self.member(canonical, wit, field)?),
            (None, true, [field]) => {
                self.unit(&field.ty)?;
                None
            }
            (None, false, []) => None,
            _ => return Err(format!("constructor {} has a different payload", case.name)),
        };
        Ok(Case { index, field })
    }
}

fn record(layout: &TypeLayout, count: usize) -> Result<&RecordLayout> {
    let TypeRepr::Record(r) = &layout.repr else {
        return Err("expected a Flick structural record".into());
    };
    if r.fields.len() != count {
        return Err("record field counts differ".into());
    }
    Ok(r)
}

fn record_field<'a>(layout: &'a RecordLayout, name: &str) -> Result<&'a FieldLayout> {
    let label = field_name(name);
    layout
        .fields
        .iter()
        .find(|f| f.label == label)
        .map(|f| &f.field)
        .ok_or_else(|| format!("missing Flick record label {label}"))
}
