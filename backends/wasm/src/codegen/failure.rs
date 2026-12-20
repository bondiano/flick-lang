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

impl Generator<'_> {
    fn error_type(&self, ty: &TypeRef) -> bool {
        let IrType::Named { module, name, .. } = &**ty else {
            return false;
        };
        self.program
            .modules
            .iter()
            .find(|m| m.name == *module)
            .is_some_and(|m| m.types.iter().any(|d| d.error && d.name == *name))
    }
}

impl Body {
    // A concrete error can flow into an erased Errors parameter on the next
    // call. An interior view of a packed list or record has no layout header.
    // Give borrowed errors their own tagged cell before the type is erased.
    pub(super) fn own_borrowed(
        &mut self,
        g: &mut Generator<'_>,
        kind: Kind,
        ty: Option<&TypeRef>,
        span: Span,
    ) -> Result<()> {
        let Some(ty) = ty.filter(|ty| kind == Kind::Pointer && g.error_type(ty)) else {
            self.retain_top(g, kind);
            return Ok(());
        };
        let value = self.save(ValType::I64);
        let layout = g.layout(ty)?;
        let tag = g.layout_tag(ty)?;
        let (ptr, _) = self.rebuild_cell(g, None, &layout, tag, span)?;
        self.link_stored(g, ptr, &layout, false, value, span)?;
        self.store_value(&layout, false, 0, ptr, value, span)?;
        self.ops([I::LocalGet(ptr), I::I64ExtendI32U]);
        Ok(())
    }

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
        self.own_borrowed(g, Kind::Pointer, Some(&err.fields[0].ty), span)?;
        self.ops([
            I::I32WrapI64,
            I::GlobalSet(FAILURE),
            I::I64Const(0),
            I::Else,
        ]);
        self.read_field(g, arg, &ok.fields[0], span)?;
        let ty = &ok.fields[0].ty;
        let kind = g.kind(ty)?;
        self.own_borrowed(g, kind, Some(ty), span)?;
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
            self.op(I::Block(BlockType::Empty));
            self.error_pattern(g, &arm.pat, error, span)?;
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

    /// Tests an error-handler pattern against an erased error pointer,
    /// verifying each constructor's concrete layout tag before loading fields.
    fn error_pattern(
        &mut self,
        g: &mut Generator<'_>,
        pat: &SpecPat,
        error: u32,
        span: Span,
    ) -> Result<()> {
        match pat {
            SpecPat::Con { ctor, .. } => {
                let ty = TypeRef::new(IrType::Named {
                    module: ctor.module.clone(),
                    name: ctor.ty.clone(),
                    args: ctor.type_args.clone(),
                });
                let tag = g.layout_tag(&ty)?;
                self.ops([
                    I::LocalGet(error),
                    I::I32WrapI64,
                    I::I32Const(4),
                    I::I32Sub,
                    I::I32Load(mem(0, 2)),
                    I::I32Const(tag),
                    I::I32Eq,
                    I::If(BlockType::Result(ValType::I32)),
                ]);
                self.pattern(g, pat, error, Some(&ty), span)?;
                self.ops([I::Else, I::I32Const(0), I::End]);
                Ok(())
            }
            SpecPat::Wild | SpecPat::Bind(_) => self.pattern(g, pat, error, None, span),
            SpecPat::Or(alternatives) => {
                self.op(I::Block(BlockType::Result(ValType::I32)));
                let mut names = Vec::new();
                if let Some(first) = alternatives.first() {
                    super::pattern::binders(first, &mut names);
                }
                for name in names {
                    let slot = self.temp(ValType::I64);
                    self.names.insert(name.into(), slot);
                }
                for alt in alternatives {
                    self.op(I::I32Const(1));
                    self.error_pattern(g, alt, error, span)?;
                    self.ops([I::BrIf(0), I::Drop]);
                }
                self.ops([I::I32Const(0), I::End]);
                Ok(())
            }
            SpecPat::As(inner, name) => {
                self.error_pattern(g, inner, error, span)?;
                let local = *self.names.entry(name.clone()).or_insert_with(|| error);
                self.ownership.kinds.insert(local, self.local_kind(error));
                if local != error {
                    self.ops([I::LocalGet(error), I::LocalSet(local)]);
                }
                Ok(())
            }
            _ => Err(CodegenError::at(span, "unsupported Wasm error pattern")),
        }
    }
}
