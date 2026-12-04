//! An inline copy owns the pointers stored in its active fields. It can
//! outlive the source container, including when that source is an interior view.
use std::slice;

use flick_backend_support::layout::{FieldLayout, TypeLayout, TypeRepr};
use flick_ir::Span;
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::Result;
use super::body::Body;
use super::module::Generator;
use super::ownership::Kind;

impl Body {
    pub(super) fn link_stored(
        &mut self,
        genr: &mut Generator<'_>,
        parent: u32,
        layout: &TypeLayout,
        indirect: bool,
        value: u32,
        span: Span,
    ) -> Result<()> {
        if indirect {
            self.link_value(genr, parent, value, Kind::Pointer);
            return Ok(());
        }
        match &layout.repr {
            TypeRepr::Primitive(_) => self.link_value(genr, parent, value, Kind::of(layout)),
            TypeRepr::Tuple(tuple) => {
                self.link_fields(genr, parent, value, &tuple.fields, span)?;
            }
            TypeRepr::Record(record) => {
                for field in &record.fields {
                    self.link_fields(genr, parent, value, slice::from_ref(&field.field), span)?;
                }
            }
            TypeRepr::Data(data) => {
                for variant in data.variants.iter().filter(|v| !v.fields.is_empty()) {
                    if data.variants.len() > 1 {
                        self.tag_matches(value, data, variant.tag);
                        self.op(I::If(BlockType::Empty));
                    }
                    self.link_fields(genr, parent, value, &variant.fields, span)?;
                    if data.variants.len() > 1 {
                        self.op(I::End);
                    }
                }
            }
        }
        Ok(())
    }

    fn link_fields(
        &mut self,
        genr: &mut Generator<'_>,
        parent: u32,
        value: u32,
        fields: &[FieldLayout],
        span: Span,
    ) -> Result<()> {
        for field in fields {
            let layout = genr.layout(&field.ty)?;
            if field.is_pointer() || Kind::of(&layout) != Kind::Immediate {
                self.ops([I::LocalGet(value), I::I32WrapI64]);
                self.load_value(&layout, field.is_pointer(), field.offset, span)?;
                let child = self.save(ValType::I64);
                self.link_stored(genr, parent, &layout, field.is_pointer(), child, span)?;
            }
        }
        Ok(())
    }
}
