use flick_backend_support::layout::{DataLayout, Discriminant, TypeRepr, VariantLayout};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::shape::Case;
use super::{Body, Heap, Ids, Result, Shape, mem};

impl Body {
    pub(super) fn lift_variant(
        &mut self,
        shape: &Shape,
        width: u32,
        cases: &[Case],
        ids: Ids<'_>,
        heap: Heap,
    ) -> Result<()> {
        let data = data_layout(shape)?;
        self.extend([I::LocalGet(0), load_canonical_tag(width)?]);
        let tag = self.save(ValType::I32);
        let output = self.alloc_layout(&shape.flick, heap)?;
        for (index, case) in cases.iter().enumerate() {
            let variant = data
                .variants
                .get(case.index)
                .ok_or("missing Flick variant")?;
            self.extend([
                I::LocalGet(tag),
                I::I32Const(
                    u32::try_from(index)
                        .map_err(|_| "too many WIT cases")?
                        .cast_signed(),
                ),
                I::I32Eq,
                I::If(BlockType::Empty),
            ]);
            if let Some(value) = variant.tag {
                let (offset, width) =
                    tag_storage(&data.discriminant).ok_or("missing Flick tag storage")?;
                self.extend([
                    I::LocalGet(output),
                    I::I64Const(value.cast_signed()),
                    store_bits(offset, width)?,
                ]);
            }
            if let Some(field) = &case.field {
                self.lift_member(field, 0, output, ids, heap)?;
            }
            self.extend([I::LocalGet(output), I::Return, I::End]);
        }
        self.emit(I::Unreachable);
        Ok(())
    }

    pub(super) fn lower_variant(
        &mut self,
        shape: &Shape,
        width: u32,
        cases: &[Case],
        ids: Ids<'_>,
    ) -> Result<()> {
        let data = data_layout(shape)?;
        self.check_layout(0, &shape.flick)?;
        for (index, case) in cases.iter().enumerate() {
            let variant = data
                .variants
                .get(case.index)
                .ok_or("missing Flick variant")?;
            self.is_variant(&data.discriminant, variant)?;
            self.extend([
                I::If(BlockType::Empty),
                I::LocalGet(1),
                I::I32Const(
                    u32::try_from(index)
                        .map_err(|_| "too many WIT cases")?
                        .cast_signed(),
                ),
                store_canonical_tag(width)?,
            ]);
            if let Some(field) = &case.field {
                self.lower_member(field, 0, 1, ids)?;
            }
            self.extend([I::Return, I::End]);
        }
        self.emit(I::Unreachable);
        Ok(())
    }

    fn is_variant(&mut self, discriminant: &Discriminant, variant: &VariantLayout) -> Result<()> {
        let Some((offset, width)) = tag_storage(discriminant) else {
            self.emit(I::I32Const(1));
            return Ok(());
        };
        self.extend([I::LocalGet(0), load_bits(offset, width)?]);
        if let Some(tag) = variant.tag {
            self.extend([I::I64Const(tag.cast_signed()), I::I64Eq]);
        } else if let Discriminant::Niche {
            niche_start,
            niche_end,
            ..
        } = discriminant
        {
            self.extend([
                I::I64Const(niche_start.cast_signed()),
                I::I64Sub,
                I::I64Const((niche_end - niche_start).cast_signed()),
                I::I64GtU,
            ]);
        } else {
            return Err("missing Flick discriminant value".into());
        }
        Ok(())
    }
}

fn data_layout(shape: &Shape) -> Result<&DataLayout> {
    match &shape.flick.repr {
        TypeRepr::Data(layout) => Ok(layout),
        _ => Err("WIT variant needs a Flick data layout".into()),
    }
}

fn tag_storage(discriminant: &Discriminant) -> Option<(u64, u64)> {
    match discriminant {
        Discriminant::None => None,
        Discriminant::Tag { offset, width } | Discriminant::Niche { offset, width, .. } => {
            Some((*offset, *width))
        }
    }
}

fn load_canonical_tag(width: u32) -> Result<I<'static>> {
    Ok(match width {
        1 => I::I32Load8U(mem(0, 0)),
        2 => I::I32Load16U(mem(0, 1)),
        4 => I::I32Load(mem(0, 2)),
        _ => return Err(format!("invalid WIT discriminant width {width}")),
    })
}

fn store_canonical_tag(width: u32) -> Result<I<'static>> {
    Ok(match width {
        1 => I::I32Store8(mem(0, 0)),
        2 => I::I32Store16(mem(0, 1)),
        4 => I::I32Store(mem(0, 2)),
        _ => return Err(format!("invalid WIT discriminant width {width}")),
    })
}

fn load_bits(offset: u64, width: u64) -> Result<I<'static>> {
    Ok(match width {
        1 => I::I64Load8U(mem(offset, 0)),
        2 => I::I64Load16U(mem(offset, 1)),
        4 => I::I64Load32U(mem(offset, 2)),
        8 => I::I64Load(mem(offset, 3)),
        _ => return Err(format!("invalid Flick discriminant width {width}")),
    })
}

fn store_bits(offset: u64, width: u64) -> Result<I<'static>> {
    Ok(match width {
        1 => I::I64Store8(mem(offset, 0)),
        2 => I::I64Store16(mem(offset, 1)),
        4 => I::I64Store32(mem(offset, 2)),
        8 => I::I64Store(mem(offset, 3)),
        _ => return Err(format!("invalid Flick discriminant width {width}")),
    })
}
