//! `match Bytes.get i bytes with` whose arms take the `Option` apart: they
//! test the bound and the byte, and no `Option` is built.

use flick_backend_support::layout::TypeRepr;
use flick_backend_support::specialize::{SpecArm, SpecExpr, SpecExprKind as E, SpecPat};
use flick_ir::{Lang, Span, Stage, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::Result;
use super::aggregate::typed;
use super::body::{Body, mem};
use super::intrinsic::Intrinsic;
use super::module::Generator;
use super::pattern::binders;

/// A byte read for the arms of a match.
pub(super) struct ByteRead {
    /// Whether the index is one of the bytes.
    found: u32,
    /// The byte; zero when there is none.
    byte: u32,
    ty: TypeRef,
}

impl Body {
    /// Reads the byte `value` asks for when `arms` only take it apart.
    /// `None`, with nothing emitted, for every other match.
    pub(super) fn byte_read(
        &mut self,
        g: &mut Generator<'_>,
        value: &SpecExpr,
        arms: &[SpecArm],
    ) -> Result<Option<ByteRead>> {
        let Some(stages) = byte_get(g, value) else {
            return Ok(None);
        };
        let TypeRepr::Data(option) = g.layout(typed(value)?)?.repr else {
            return Ok(None);
        };
        let some = g.role(Lang::Some, value.span)?;
        let Some([item]) = (option.variants.iter())
            .find(|variant| variant.name == some)
            .map(|variant| variant.fields.as_slice())
        else {
            return Ok(None);
        };
        if !arms.iter().all(|arm| takes_apart(&arm.pat)) {
            return Ok(None);
        }
        let mark = self.checkpoint();
        let arguments = self.arguments(g, &stages)?;
        let (index, bytes) = (arguments[0], arguments[1]);
        self.op(I::LocalGet(index));
        self.length(bytes);
        self.op(I::I64LtU);
        let found = self.save(ValType::I32);
        self.ops([I::LocalGet(found), I::If(BlockType::Result(ValType::I64))]);
        self.index(bytes, index, 1);
        self.ops([I::I64Load8U(mem(0, 0)), I::Else, I::I64Const(0), I::End]);
        let byte = self.save(ValType::I64);
        // the bytes are released here, as a call of `Bytes.get` does
        self.clean(g, mark);
        Ok(Some(ByteRead {
            found,
            byte,
            ty: item.ty.clone(),
        }))
    }

    /// Leaves whether `pat`, which [`takes_apart`] the `Option`, matches.
    pub(super) fn byte_pattern(
        &mut self,
        g: &mut Generator<'_>,
        pat: &SpecPat,
        read: &ByteRead,
        span: Span,
    ) -> Result<()> {
        match pat {
            SpecPat::Con { args, .. } => {
                let Some(item) = args.first() else {
                    self.ops([I::LocalGet(read.found), I::I32Eqz]);
                    return Ok(());
                };
                self.start_pattern();
                self.ops([I::I32Const(0), I::LocalGet(read.found)]);
                self.require_match();
                self.subpattern(g, item, read.byte, Some(&read.ty), span)?;
                self.end_pattern();
            }
            SpecPat::Or(alternatives) => {
                self.op(I::Block(BlockType::Result(ValType::I32)));
                for alternative in alternatives {
                    self.op(I::I32Const(1));
                    self.byte_pattern(g, alternative, read, span)?;
                    self.ops([I::BrIf(0), I::Drop]);
                }
                self.ops([I::I32Const(0), I::End]);
            }
            _ => self.op(I::I32Const(1)),
        }
        Ok(())
    }
}

/// The arguments of a full call of `Bytes.get`, the last one first.
fn byte_get<'e>(g: &Generator<'_>, value: &'e SpecExpr) -> Option<[(&'e SpecExpr, bool); 2]> {
    let (outer, bytes) = pure_call(value)?;
    let (get, index) = pure_call(outer)?;
    let E::CallForeign { target, dicts, .. } = &get.kind else {
        return None;
    };
    (dicts.is_empty() && g.intrinsics.get(target) == Some(&Intrinsic::ByteGet))
        .then_some([bytes, index])
}

fn pure_call(call: &SpecExpr) -> Option<(&SpecExpr, (&SpecExpr, bool))> {
    match &call.kind {
        E::App {
            func,
            arg,
            arg_first,
            stage: Stage::Pure,
        } => Some((func, (arg, *arg_first))),
        _ => None,
    }
}

/// Whether `pat` tells a byte from none and names nothing but the byte.
fn takes_apart(pat: &SpecPat) -> bool {
    match pat {
        SpecPat::Wild | SpecPat::Con { .. } => true,
        // a name bound by several alternatives needs a slot of its own
        SpecPat::Or(alternatives) => alternatives.iter().all(|alternative| {
            let mut names = vec![];
            binders(alternative, &mut names);
            names.is_empty() && takes_apart(alternative)
        }),
        _ => false,
    }
}
