//! CST signature arrow helpers for pure-stage diagnostics and safe fixes.

use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::bindings::let_parts;
use crate::types::convert::is_type;
use crate::types::ty::{Effects, Shape, Type, Written};

impl Checker<'_> {
    /// Finds the `K::ArrowType` in `sig` corresponding to the last parameter of
    /// the function binding `node` (for `let f a b = ...`, the 2nd outer arrow).
    pub(in crate::types) fn binding_stage_arrow<'n>(
        &self,
        sig: &'n Node,
        node: &Node,
    ) -> Option<&'n Node> {
        let count = let_parts(node, self.text).params.len();
        if count == 0 {
            return None;
        }
        let mut cur = sig.nodes().find(|n| is_type(n.kind))?;
        let mut found = None;
        for _ in 0..count {
            loop {
                match cur.kind {
                    K::ParenType | K::ForallType | K::ConstrainedType => {
                        cur = cur.nodes().filter(|n| is_type(n.kind)).last()?;
                    }
                    K::CaptureType => {
                        cur = cur.nodes().find(|n| is_type(n.kind))?;
                    }
                    _ => break,
                }
            }
            if cur.kind != K::ArrowType {
                return None;
            }
            found = Some(cur);
            cur = cur.nodes().skip(1).find(|n| is_type(n.kind))?;
        }
        found
    }

    /// Editable location inside an explicit empty `K::EffectAnnot` (`->{}` or
    /// `->{none}` / `->{none; none}`).
    pub(super) fn empty_annot_written(&self, annot: &Node) -> Written {
        if let Some(row) = annot.nodes().find(|n| n.kind == K::Row)
            && let Some(none_node) = row
                .nodes()
                .find(|n| n.kind == K::NameType && n.has_token(K::NoneKw))
        {
            return Written::some(self.span(none_node), Shape::NoneInBraces);
        }
        self.row_written(annot)
    }

    /// Finds the final outer `K::ArrowType` of a signature `sig`, used when
    /// attaching `Async` to a legacy `foreign async` declaration whose arrow
    /// was written as `->{}` or `->`.
    pub(in crate::types) fn signature_final_arrow_edit(
        &self,
        span: Span,
        service: &str,
    ) -> Option<(Span, String)> {
        let sig = self.signature_around(span)?;
        let mut cur = sig.nodes().find(|n| is_type(n.kind))?;
        let mut last_arrow = None;
        loop {
            match cur.kind {
                K::ParenType | K::ForallType | K::ConstrainedType => {
                    cur = cur.nodes().filter(|n| is_type(n.kind)).last()?;
                }
                K::CaptureType => {
                    cur = cur.nodes().find(|n| is_type(n.kind))?;
                }
                K::ArrowType => {
                    last_arrow = Some(cur);
                    cur = cur.nodes().skip(1).find(|n| is_type(n.kind))?;
                }
                _ => break,
            }
        }
        let arrow = last_arrow?;
        if let Some(annot) = arrow.nodes().find(|n| n.kind == K::EffectAnnot) {
            return self.empty_annot_written(annot).adding(service, self.text);
        }
        let tok = arrow.child_tokens().find(|t| t.kind == K::Arrow)?;
        Some((self.token_span(tok), format!("->{{{service}}}")))
    }

    /// Where a fix adds to the services of `effects`: where the row they
    /// stand for is written, as `Handlers none` writes the `r` of
    /// `->{r;}`, else where the arrow's row is, when that place belongs to the
    /// declaration containing `at`.
    pub(super) fn row_place_at(&self, effects: &Effects, at: Span) -> Written {
        let own = self.local_place_at(&effects.services, at);
        if own.0.is_some() {
            own
        } else {
            self.editable_place(effects.written.clone(), at)
        }
    }

    /// Where `row` is written in this module, its tail's place first: in
    /// `{RouteContext | r}` with `r` given as `none` here, that `none`.
    pub(in crate::types) fn local_place(&self, row: &Type) -> Written {
        match self.store.resolve(row) {
            Type::Row(r) => {
                let tail = r.tail.as_ref().map_or_default(|t| self.local_place(t));
                if tail.0.is_some() {
                    tail
                } else {
                    self.local(r.written.clone())
                }
            }
            _ => Written::default(),
        }
    }

    /// [`Self::local_place`] restricted to places editable for a diagnostic at `at`.
    pub(in crate::types) fn local_place_at(&self, row: &Type, at: Span) -> Written {
        match self.store.resolve(row) {
            Type::Row(r) => {
                let tail = r
                    .tail
                    .as_ref()
                    .map_or_default(|t| self.local_place_at(t, at));
                if tail.0.is_some() {
                    tail
                } else {
                    self.editable_place(r.written.clone(), at)
                }
            }
            _ => Written::default(),
        }
    }

    /// `place` when it is in this module, which a fix may edit.
    pub(in crate::types) fn local(&self, place: Written) -> Written {
        Written(place.0.filter(|b| b.0.file == self.file))
    }

    /// `place` when it is in this module and belongs to the same declaration as
    /// `at`, so a diagnostic in one binding never suggests editing another
    /// binding's signature.
    pub(in crate::types) fn editable_place(&self, place: Written, at: Span) -> Written {
        Written(place.0.filter(|b| {
            b.0.file == self.file
                && self
                    .owner_of(b.0)
                    .is_some_and(|owner| Some(owner) == self.owner_of(at))
        }))
    }
}
