//! Local bindings with a signature.

use super::{Checker, LetParts, Local, Node, Type};
use crate::types::Elided;
use crate::types::effects::clear_written;
use crate::types::mutation::Binding;

impl Checker<'_> {
    pub(super) fn local_signed_let(
        &mut self,
        decl: &Node,
        parts: &LetParts,
        name: &str,
        at: u32,
        scheme: Type,
        explicit: bool,
    ) {
        #[cfg(not(target_arch = "wasm32"))]
        self.typing
            .pending_local_schemes
            .push((decl.range(), scheme.clone()));
        self.record_ir_local_scheme(decl.range(), &scheme);
        self.note_region_binders(&scheme);
        // what a local holds is inferred: its signature need not name the regions,
        // except a bare pure outer arrow whose later stage keeps its own bound
        let captures = self.infers_local_captures(&scheme).then(|| self.fresh());
        let rec = parts.rec.then(|| {
            let rec = (!explicit).then(|| self.new_rec(name));
            // its own body sees it with that qualifier, not as a bare function,
            // which could hold storage only its owner may use
            let ty = match &captures {
                Some(captures) => Type::Captured {
                    ty: Box::new(scheme.clone()),
                    captures: Box::new(captures.clone()),
                    value: false,
                    elided: Elided::default(),
                },
                None => scheme.clone(),
            };
            self.cx.locals.push(Local {
                name: name.to_owned(),
                at: Some(at),
                generated: at >= self.generated,
                ty,
                rec,
                binding: Binding::Other,
            });
            rec
        });
        let mark = self.cx.locals.len();
        let runtime = self.check_signed(decl, parts, &scheme, rec.flatten(), captures.as_ref());
        self.cx.locals.truncate(mark - usize::from(rec.is_some()));
        if let Some(Some(rec)) = rec {
            self.finish_recs(&[rec]);
        }
        self.polymorphic_signature(name, &scheme, runtime, decl, parts);
        let mut scheme_head = &scheme;
        while let Type::Forall { body, .. }
        | Type::Captured { ty: body, .. }
        | Type::Bounded { ty: body, .. } = scheme_head
        {
            scheme_head = body;
        }
        let is_function_scheme = parts.is_function() || matches!(scheme_head, Type::Fun { .. });
        let local_scheme = if is_function_scheme {
            clear_written(&scheme)
        } else {
            scheme
        };
        let ty = match captures {
            Some(captures) => self.inferred_captures(local_scheme, captures, self.span(decl)),
            None => local_scheme,
        };
        let alias = self.let_alias(parts);
        self.push_local(name, at, ty);
        self.proof_alias(at, alias);
        if let Some(local) = self.cx.locals.last_mut()
            && !parts.is_function()
            && !parts.rec
        {
            local.binding = Binding::Let;
        }
    }

    /// Whether a local binding with signature `scheme` gets an inferred outer
    /// capture qualifier (`docs/formal/regions.md#local-signatures-infer-only-the-outer-qualifier`).
    /// An explicit outer qualifier written on a local callable is respected as written.
    fn infers_local_captures(&self, scheme: &Type) -> bool {
        !matches!(self.qualified_head(scheme), Type::Captured { ty, .. } if self.is_callable(&ty))
    }
}
