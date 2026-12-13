//! Synchronous typed failures. A failing call transfers one owned error to
//! its caller. No callback or host code runs between the raise and the catch.
//! A handler takes the token before executing its arms, so they can fail too.

use flick_backend_support::layout::TypeRepr;
use flick_backend_support::specialize::{SpecHandler, SpecPat};
use flick_ir::{IrType, Lang, Span, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::body::{Body, mem};
use super::module::Generator;
use super::ownership::Kind;
use super::runtime::FAILURE;
use super::{CodegenError, Result};

impl Body {
    pub(super) fn unwrap_result(
        &mut self,
        g: &mut Generator<'_>,
        arg: u32,
        result: &TypeRef,
        span: Span,
    ) -> Result<()> {
        let invalid = || CodegenError::at(span, "invalid synchronous Result layout");
        let TypeRepr::Data(layout) = g.layout(result)?.repr else {
            return Err(invalid());
        };
        let variant = |role| {
            let name = g.role(role, span)?;
            layout
                .variants
                .iter()
                .find(|v| v.name == name && v.fields.len() == 1)
                .ok_or_else(invalid)
        };
        let err = variant(Lang::Err)?;
        let ok = variant(Lang::Ok)?;
        self.tag_matches(arg, &layout, err.tag);
        self.op(I::If(BlockType::Result(ValType::I64)));
        self.read_field(g, arg, &err.fields[0], span)?;
        self.retain_top(g, Kind::Pointer);
        self.ops([
            I::I32WrapI64,
            I::GlobalSet(FAILURE),
            I::I64Const(0),
            I::Else,
        ]);
        self.read_field(g, arg, &ok.fields[0], span)?;
        self.op(I::End);
        Ok(())
    }

    pub(super) fn propagate(&mut self, g: &Generator<'_>) {
        if let Some((depth, mark)) = self.handler {
            self.clean_branch(g, mark);
            self.op(I::Br(self.depth - depth));
        } else {
            self.clean_tail(g);
            self.ops([I::I64Const(0), I::Return]);
        }
    }

    pub(super) fn handle_failure(
        &mut self,
        g: &mut Generator<'_>,
        handler: &SpecHandler,
        span: Span,
        tail: bool,
    ) -> Result<()> {
        if !handler.effects.is_empty() || handler.ret.is_some() || handler.errors.is_empty() {
            return Err(CodegenError::at(
                span,
                "unsupported Wasm seed expression: handler",
            ));
        }
        self.ops([
            I::Block(BlockType::Result(ValType::I64)),
            I::Block(BlockType::Empty),
        ]);
        let mark = self.checkpoint();
        let outer_handler = self.handler.replace((self.depth, mark));
        self.expr(g, &handler.body, false)?;
        self.handler = outer_handler;
        self.ops([I::Br(1), I::End]);
        self.ops([
            I::GlobalGet(FAILURE),
            I::I64ExtendI32U,
            I::I32Const(0),
            I::GlobalSet(FAILURE),
        ]);
        let error = self.save(ValType::I64);
        self.own(error, Kind::Pointer);
        for arm in &handler.errors {
            let outer = self.names.clone();
            self.shadow_pattern(&arm.pat);
            // The error row is erased. Test its concrete type before loading
            // any variant or field from the payload.
            let ty = match &arm.pat {
                SpecPat::Con { ctor, .. } => Some(TypeRef::new(IrType::Named {
                    module: ctor.module.clone(),
                    name: ctor.ty.clone(),
                    args: ctor.type_args.clone(),
                })),
                SpecPat::Wild | SpecPat::Bind(_) => None,
                _ => return Err(CodegenError::at(span, "unsupported Wasm error pattern")),
            };
            self.op(I::Block(BlockType::Empty));
            if let Some(ty) = &ty {
                let tag = g.layout_tag(ty)?;
                self.ops([
                    I::LocalGet(error),
                    I::I32WrapI64,
                    I::I32Const(4),
                    I::I32Sub,
                    I::I32Load(mem(0, 2)),
                    I::I32Const(tag),
                    I::I32Ne,
                    I::BrIf(0),
                ]);
            }
            self.pattern(g, &arm.pat, error, ty.as_ref(), span)?;
            self.ops([I::I32Eqz, I::BrIf(0)]);
            if let Some(guard) = &arm.guard {
                self.expr(g, guard, false)?;
                self.ops([I::I64Eqz, I::BrIf(0)]);
            }
            self.expr(g, &arm.body, tail)?;
            self.ops([I::Br(1), I::End]);
            self.names = outer;
        }
        // Unmatched errors move to the enclosing handler. Clear the local
        // before unwinding so it cannot also release the transferred token.
        self.ops([
            I::LocalGet(error),
            I::I32WrapI64,
            I::GlobalSet(FAILURE),
            I::I64Const(0),
            I::LocalSet(error),
        ]);
        self.propagate(g);
        self.op(I::End);
        Ok(())
    }
}
