//! The parts of an arrow that need a word of their own: `-> {r; e} B`, whose
//! space makes `{r; e}` a row applied to `B` rather than the effect
//! annotation `->{r; e}` it is usually meant as, and a suspended parameter
//! `~(Eff r e a)`, which is its `Eff` to the type (`docs/formal/lazy.md` §7).

use super::Free;
use crate::diagnostics::{Diagnostic, Edit, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::convert::is_type;
use crate::types::kinds::Kind;
use crate::types::report::uncaptured;
use crate::types::ty::{ParamName, Type};

impl Checker<'_> {
    /// When `erased` is bound as a type variable in scope (e.g.
    /// `forall (erased : Type -> Type). erased Int`), re-interprets an
    /// `ErasedType` CST node as an application of that variable.
    fn erased_var_application(&mut self, node: &Node, free: Free) -> Option<(Type, Kind)> {
        let var = self.cx.tyvars.iter().rev().find(|v| v.name == "erased")?;
        let mut ty = var.ty.clone();
        let mut kind = var.kind.clone();
        let inner = node.nodes().next()?;
        let args: Vec<&Node> = if inner.kind == K::AppType {
            inner.nodes().collect()
        } else {
            vec![inner]
        };
        for arg in args {
            let (param, result) = match self.kinds.resolve(&kind) {
                Kind::Arrow(p, r) | Kind::Fun(p, r) => (*p, *r),
                Kind::Meta(_) => {
                    let (p, r) = (self.kinds.fresh(), self.kinds.fresh());
                    let _ = self.kinds.unify(&kind, &Kind::arrow(p.clone(), r.clone()));
                    (p, r)
                }
                other => {
                    self.error(
                        codes::T002,
                        self.span(arg),
                        format!("`erased` has kind {other} and takes no more type arguments"),
                    );
                    return Some((Type::Error, Kind::Type));
                }
            };
            ty = Type::app(ty, self.ty(arg, &param, free));
            kind = result;
        }
        Some((ty, kind))
    }

    /// Extracts `(param_name, inner_type_node)` from a `NamedParamType` node,
    /// or `(ParamName::none(), Some(node))` for an unnamed parameter node.
    fn named_param<'n>(&self, node: &'n Node) -> (ParamName, Option<&'n Node>) {
        if node.kind != K::NamedParamType {
            return (ParamName::none(), Some(node));
        }
        let name = node
            .child_tokens()
            .find(|t| t.kind == K::Ident)
            .map(|t| t.text(self.text).to_owned());
        let inner = node.nodes().find(|n| is_type(n.kind));
        (ParamName(name.map(String::into_boxed_str)), inner)
    }

    /// The parameter `node` of an arrow, along with its optional documentation
    /// name. `~T` is `T`, which must be an `Eff` (`FLICK-T076` otherwise).
    /// `erased T` wraps an eligible user-defined witness type on a pure arrow
    /// (`FLICK-T111` otherwise).
    pub(super) fn parameter(
        &mut self,
        node: &Node,
        effectful: bool,
        free: Free,
    ) -> (ParamName, Type) {
        if node.kind == K::ErasedType {
            if let Some((ty, kind)) = self.erased_var_application(node, free) {
                if !self.expect_kind(&kind, &Kind::Type, node) {
                    return (ParamName::none(), Type::Error);
                }
                return (ParamName::none(), ty);
            }
            let Some(inner) = node.nodes().next() else {
                return (ParamName::none(), Type::Error);
            };
            let (name, Some(ty_node)) = self.named_param(inner) else {
                return (ParamName::none(), Type::Error);
            };
            if effectful {
                self.error(
                    codes::T111,
                    self.span(node),
                    "an `erased` witness parameter requires a pure arrow `->`, not an effectful arrow",
                );
            }
            let ty = self.ty(ty_node, &Kind::Type, free);
            self.validate_erased_witness_type(&ty, self.span(ty_node));
            return (name, Type::Erased(Box::new(ty)));
        }
        if node.kind == K::SuspendedType {
            let Some(inner) = node.nodes().next() else {
                return (ParamName::none(), Type::Error);
            };
            let (name, Some(ty_node)) = self.named_param(inner) else {
                return (ParamName::none(), Type::Error);
            };
            let ty = self.ty(ty_node, &Kind::Type, free);
            if ty != Type::Error && self.eff_parts(&uncaptured(&ty)).is_none() {
                let shown = self.text_of(ty_node);
                let message = format!(
                    "`~` marks a parameter that takes a computation, `~(Eff r e a)`, but `{shown}` is no `Eff`"
                );
                self.error(codes::T076, self.span(node), message);
            }
            return (name, ty);
        }
        let (name, Some(ty_node)) = self.named_param(node) else {
            return (ParamName::none(), Type::Error);
        };
        (name, self.ty(ty_node, &Kind::Type, free))
    }

    /// `(name : T)` other than as the parameter of an arrow: `FLICK-T002`, and `T`.
    pub(super) fn misplaced_named_param(
        &mut self,
        node: &Node,
        expected: &Kind,
        free: Free,
    ) -> (Type, Kind) {
        let message =
            "a named parameter `(name : T)` is only allowed left of a function arrow `->`";
        self.error(codes::T002, self.span(node), message);
        match node.nodes().find(|n| is_type(n.kind)) {
            Some(inner) => (self.ty(inner, expected, free), expected.clone()),
            None => (Type::Error, Kind::Type),
        }
    }

    /// `erased T` other than as the parameter of a pure arrow: `FLICK-T111`.
    pub(super) fn misplaced_erased(
        &mut self,
        node: &Node,
        expected: &Kind,
        free: Free,
    ) -> (Type, Kind) {
        if let Some((ty, kind)) = self.erased_var_application(node, free) {
            return (ty, kind);
        }
        let message = "`erased` marks a witness parameter of a pure function, left of its `->`";
        self.error(codes::T111, self.span(node), message);
        match node.nodes().next() {
            Some(inner) => (self.ty(inner, expected, free), expected.clone()),
            None => (Type::Error, Kind::Type),
        }
    }

    /// `~T` other than as the parameter of an arrow: `FLICK-T076`, and `T`.
    pub(super) fn misplaced_suspension(
        &mut self,
        node: &Node,
        expected: &Kind,
        free: Free,
    ) -> (Type, Kind) {
        let message = "`~` marks the parameter of a function, left of its `->`";
        self.error(codes::T076, self.span(node), message);
        match node.nodes().next() {
            Some(inner) => (self.ty(inner, expected, free), expected.clone()),
            None => (Type::Error, Kind::Type),
        }
    }

    /// Whether `result`, the result of the arrow `node`, is a row in braces
    /// applied to a type; reported with a fix that joins the brace to its
    /// arrow when only spaces part them.
    pub(super) fn spaced_effect_arrow(&mut self, node: &Node, result: &Node) -> bool {
        let row = (result.kind == K::AppType)
            .then(|| result.nodes().next())
            .flatten()
            .filter(|head| head.kind == K::RowType);
        let arrow = node.child_tokens().find(|t| t.kind == K::Arrow);
        let (Some(row), Some(arrow)) = (row, arrow) else {
            return false;
        };
        let span = self.span(row);
        let text = self.text_of(row);
        let message = format!(
            "`-> {text}` with a space applies the row `{text}` to a type; an effect annotation touches its arrow: `->{text}`"
        );
        let mut diagnostic = Diagnostic::error(codes::T002, message, span);
        let gap = &self.text[arrow.end as usize..span.start as usize];
        if gap.chars().all(|c| c == ' ') {
            let join = Edit {
                span: Span::new(span.file, arrow.end, span.start),
                replacement: String::new(),
            };
            diagnostic = diagnostic.with_safe_fix(|| (format!("write `->{text}`"), vec![join]));
        }
        self.diagnostics.push(diagnostic);
        true
    }
}

#[cfg(test)]
mod tests {
    use crate::types::lint_tests::assert_fix;

    /// The fix joins the brace to its arrow, and the signature then means
    /// the effect annotation it was written as.
    #[test]
    fn a_spaced_effect_arrow_is_fixed_to_its_annotation() {
        let head = "service Log =\n  info : String ->{} Unit\n\n";
        assert_fix(
            &format!("{head}f : Int -> {{Log}} Int\nlet f n = n\n"),
            "FLICK-T002",
            &format!("{head}f : Int ->{{Log}} Int\nlet f n = n\n"),
        );
    }

    /// A record touching its arrow gets the space that makes it a record.
    #[test]
    fn a_record_touching_its_arrow_is_fixed_to_a_record() {
        assert_fix(
            "f : Int ->{ x : Int }\nlet f n = { x = n }\n",
            "FLICK-S007",
            "f : Int -> { x : Int }\nlet f n = { x = n }\n",
        );
    }
}
