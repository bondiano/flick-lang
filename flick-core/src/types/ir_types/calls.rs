//! A type-level call in a type the IR is given: what it reduces to, or the
//! hidden type parameter that stands for it while it waits.

use std::fmt::Write;

use flick_ir::{IrType, TypeRef};

use super::IrTypeLower;
use crate::types::ty::{Fun, Index, Type};
use crate::types::type_let::waits;

impl IrTypeLower<'_, '_> {
    /// A type-level call: what it reduces to, or, while it waits, the
    /// hidden type parameter it stands for, named after the call; index
    /// data carries no layout.
    pub(super) fn convert_call(&mut self, ty: &Type, depth: u8) -> Option<TypeRef> {
        let reduced = self.checker.reduce_calls(ty);
        if !matches!(reduced, Type::Index(_)) {
            return self.convert(&reduced, depth + 1);
        }
        if !waits(&reduced) {
            return None;
        }
        let name = self.call_name(&reduced, depth);
        self.waiting.insert(name.clone());
        Some(self.interner.var(name))
    }

    /// The name of the hidden parameter for a call that waits: the call
    /// with its arguments lowered, so a rigid variable and the variable of
    /// the scheme it stands for give one name.
    pub(super) fn call_name(&mut self, call: &Type, depth: u8) -> String {
        let Type::Index(index) = call else {
            return self.checker.show(call);
        };
        let Index::Apply {
            fun: Fun::Let { module, name },
            args,
        } = &**index
        else {
            return self.checker.show(call);
        };
        let mut out = format!("{module}.{name}");
        for arg in args {
            let part = match self.convert(arg, depth + 1) {
                Some(lowered) => lowered.to_string(),
                None => self.checker.show(&self.checker.spelled_out(arg)),
            };
            if part.contains(' ') {
                write!(out, " ({part})").ok();
            } else {
                write!(out, " {part}").ok();
            }
        }
        out
    }

    /// The names of the hidden parameters of the declared type `ty`, applied
    /// to variables: the calls its fields wait on, lowered.
    pub(in crate::types) fn hidden_names(&mut self, ty: &Type) -> Vec<String> {
        let calls = self.checker.waits_of(ty).unwrap_or_default();
        (calls.iter())
            .filter_map(|call| match &*self.convert(call, 0)? {
                IrType::Var(name) => Some(name.clone()),
                _ => None,
            })
            .collect()
    }
}
