//! The C layouts of a VM program's plain-data `@c "struct"` types, which a
//! target may store as C bytes (`ValueRep::CStruct`).

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::IrType;
use flick_ir::memory::{CField, CStructForm, CStructLayout, CStructRepr, CType, Name, ValueRep};

use super::c_abi::{CAbiResolver, CDir, CTypeCatalog};
use super::scalar_context::ScalarContext;

/// The layout of each plain-data struct type, while it builds the table.
#[derive(Default)]
pub(super) struct CStructs {
    layouts: Vec<CStructLayout>,
    by_type: BTreeMap<Name, u32>,
}

impl CStructs {
    /// Lays out every declared `@c "struct"` whose fields are all plain data:
    /// fixed-width numbers, `Bool` and such structs, nested inline. A struct
    /// with a counted field (strings, bytes, handles, pointers, callbacks)
    /// keeps the ordinary heap cell. Only native VM code (`enabled`) has C
    /// structs. Returns the lookup and the program's layout table.
    pub(super) fn plan(
        enabled: bool,
        catalog: &CTypeCatalog<'_>,
        declarations: Option<&ScalarContext<'_>>,
        module_dirs: &BTreeMap<String, String>,
    ) -> (Self, Vec<CStructLayout>) {
        let mut out = Self::default();
        if !enabled {
            return (out, Vec::new());
        }
        let mut resolver = CAbiResolver {
            catalog,
            declarations,
            module_dirs,
            visited: BTreeSet::new(),
        };
        let structs: Vec<Name> = catalog
            .type_names()
            .filter(|name| resolver.is_c_struct(&name.module, &name.name))
            .cloned()
            .collect();
        for name in structs {
            let ty = IrType::Named {
                module: name.module,
                name: name.name,
                args: Vec::new(),
            };
            if let Ok(c_ty) = resolver.resolve_type(&ty, CDir::In, 0) {
                out.add(&c_ty);
            }
        }
        let layouts = out.layouts.clone();
        (out, layouts)
    }

    /// The rep of a value of type `module.ty`, if that value is the C
    /// struct: not for a tagged record, whose value is a constructor cell
    /// around the C record.
    pub(super) fn value_rep(&self, module: &str, ty: &str) -> Option<ValueRep> {
        self.rep_where(module, ty, |form| {
            !matches!(form, CStructForm::TaggedRecord { .. })
        })
    }

    /// The rep of the record that constructor type `module.ty` is built
    /// from, if that record is the C struct.
    pub(super) fn record_rep(&self, module: &str, ty: &str) -> Option<ValueRep> {
        self.rep_where(module, ty, |form| {
            !matches!(form, CStructForm::Tagged { .. })
        })
    }

    fn rep_where(
        &self,
        module: &str,
        ty: &str,
        fits: impl Fn(&CStructForm) -> bool,
    ) -> Option<ValueRep> {
        let index = *self.by_type.get(&Name::new(module, ty))?;
        let layout = self.layouts.get(usize::try_from(index).ok()?)?;
        fits(&layout.form).then_some(ValueRep::CStruct(index))
    }

    /// The layout index of `ty`, adding it and the structs it nests; `None`
    /// for a struct with no heap object or a field that is not plain data.
    fn add(&mut self, ty: &CType) -> Option<u32> {
        let CType::Struct {
            type_module,
            type_name,
            repr,
            fields,
        } = ty
        else {
            return None;
        };
        let name = Name::new(type_module, type_name);
        if let Some(&index) = self.by_type.get(&name) {
            return Some(index);
        }
        let (form, order) = match repr {
            CStructRepr::Unboxed => return None,
            CStructRepr::Tagged { tag } => (
                CStructForm::Tagged { tag: tag.clone() },
                (0..fields.len()).collect(),
            ),
            CStructRepr::TaggedRecord { tag, record_labels } => {
                let (labels, order) = canonical(record_labels);
                (
                    CStructForm::TaggedRecord {
                        tag: tag.clone(),
                        labels,
                    },
                    order,
                )
            }
            CStructRepr::UnboxedRecord { record_labels } => {
                let (labels, order) = canonical(record_labels);
                (
                    CStructForm::Record {
                        name: format!("{type_module}.{type_name}"),
                        labels,
                    },
                    order,
                )
            }
        };
        let mut placed = Vec::with_capacity(fields.len());
        for (index, field) in order.into_iter().zip(fields) {
            placed.push((index, self.field(field)?));
        }
        let layout = CStructLayout::natural(form, &placed, &self.layouts)?;
        let index = u32::try_from(self.layouts.len()).ok()?;
        self.layouts.push(layout);
        self.by_type.insert(name, index);
        Some(index)
    }

    fn field(&mut self, ty: &CType) -> Option<CField> {
        Some(match ty {
            CType::Bool => CField::Bool,
            CType::Int8 => CField::Int8,
            CType::Int16 => CField::Int16,
            CType::Int32 => CField::Int32,
            CType::Int64 => CField::Int64,
            CType::UInt8 => CField::UInt8,
            CType::UInt16 => CField::UInt16,
            CType::UInt32 => CField::UInt32,
            CType::UInt64 => CField::UInt64,
            CType::Float32 => CField::Float32,
            CType::Float64 => CField::Float64,
            // an unboxed one-field struct is its field, in C and in Flick
            CType::Struct {
                repr: CStructRepr::Unboxed,
                fields,
                ..
            } => match fields.as_slice() {
                [only] => self.field(only)?,
                _ => return None,
            },
            CType::Struct { .. } => CField::Struct(self.add(ty)?),
            _ => return None,
        })
    }
}

/// Record labels in Flick's canonical order, and the canonical position of
/// each label in written order.
fn canonical(written: &[String]) -> (Vec<String>, Vec<usize>) {
    let mut labels = written.to_vec();
    flick_ir::sort_by_utf16(&mut labels, String::as_str);
    let order = written
        .iter()
        .map(|label| labels.iter().position(|l| l == label).unwrap_or(0))
        .collect();
    (labels, order)
}
