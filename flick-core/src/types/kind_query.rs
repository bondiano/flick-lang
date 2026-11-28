use super::{
    Builtins, ForeignBackendSpec, Kind, Limits, Options, StaticContext, Thresholds, Watched,
    builtin_env, builtins, checker_in, convert,
};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::Interface;
use crate::resolve::{Module, ModuleSyntax};
use crate::source::{FileId, Span};
use crate::syntax::cst::Token;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::syntax::parse_type_at;

/// Parses `text` as a Flick type expression via [`crate::syntax::parse_type_at`]
/// and infers its [`Kind`] through [`KindStore`] in an environment with
/// `syntax`'s imports, `imported` module interfaces, and `builtins`.
pub fn infer_type_kind(
    text: &str,
    file: FileId,
    module_name: &str,
    syntax: &ModuleSyntax,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &[Interface],
) -> Result<Kind, Vec<Diagnostic>> {
    let (raw, mut diagnostics) = lex(text, file);
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(diagnostics);
    }
    let tokens: Vec<Token> = raw
        .iter()
        .filter(|t| t.kind != K::Eof)
        .map(|t| Token {
            kind: t.kind,
            start: t.start,
            end: t.end,
        })
        .collect();
    let Some(fragment) = parse_type_at(text, file, &tokens, &[]) else {
        let len = u32::try_from(text.len()).unwrap_or(0);
        return Err(vec![Diagnostic::error(
            codes::S007,
            "expected a type expression",
            Span::new(file, 0, len),
        )]);
    };
    diagnostics.extend(fragment.diagnostics);
    if let Some(trailing) = tokens
        .iter()
        .find(|t| t.start >= fragment.end && !t.kind.is_trivia())
    {
        diagnostics.push(Diagnostic::error(
            codes::S007,
            format!("unexpected `{}` after type expression", trailing.text(text)),
            Span::new(file, trailing.start, trailing.end),
        ));
    }
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(diagnostics);
    }

    let owned;
    let builtins_env = if let Some(by_class) = builtins::are_builtins(builtins) {
        builtin_env(by_class)
    } else {
        owned = Builtins::new(builtins);
        &owned
    };
    let module = Module {
        name: module_name,
        file,
        text,
        generated: u32::MAX,
        tree: &fragment.tree,
        syntax,
    };
    let watched = Watched::default();
    let foreign_backend = ForeignBackendSpec::default();
    let options = Options {
        local: &|_| true,
        limits: Limits::default(),
        no_let_assert: false,
        thresholds: Thresholds::default(),
        watched: &watched,
        stages_by_class: false,
        foreign_backend: &foreign_backend,
        validate_foreign_metadata: false,
        native_overrides: None,
        plugin_attributes: &[],
    };
    let mut checker = checker_in(
        &module,
        imported,
        builtins_env,
        options,
        StaticContext::default(),
    );
    let mut node = &fragment.tree;
    while node.kind == K::ParenType {
        let Some(inner) = node.nodes().next() else {
            break;
        };
        node = inner;
    }
    let kind = if node.kind == K::NameType && !node.has_token(K::NoneKw) {
        checker
            .type_name(node, convert::Free::Quantify)
            .map_or(Kind::Type, |(_, k)| k)
    } else {
        let expected = checker.kinds.fresh();
        let _ = checker.ty(node, &expected, convert::Free::Quantify);
        expected
    };
    let resolved = checker.kinds.zonk(&kind, true);
    diagnostics.extend(checker.diagnostics);
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        Err(diagnostics)
    } else {
        Ok(resolved)
    }
}
