//! Clickable `:doc` link spans inside rendered REPL inspection outputs and
//! type signatures.

use super::Session;
use super::inspect::ResolvedSymbol;

use crate::iface::Decl;
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::types::{Form, TypeDef};

/// Kind of symbol or module targeted by a [`DocLink`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DocLinkKind {
    Type,
    Class,
    Service,
    Effect,
    Constructor,
    Value,
    Module,
}

impl DocLinkKind {
    /// Wire label for JSON serialization.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Type => "type",
            Self::Class => "class",
            Self::Service => "service",
            Self::Effect => "effect",
            Self::Constructor => "constructor",
            Self::Value => "value",
            Self::Module => "module",
        }
    }
}

/// A UTF-8 byte range inside a rendered REPL string that resolves to a `:doc`
/// query target in the current [`Session`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocLink {
    pub start: u32,
    pub end: u32,
    pub target: String,
    pub kind: DocLinkKind,
}

impl Session {
    /// Extracts clickable `:doc` link spans for resolvable type, class,
    /// service/effect, constructor, and module names appearing in `text`.
    #[must_use]
    pub fn doc_links_for(&self, text: &str) -> Vec<DocLink> {
        let (tokens, _) = lex(text, FileId::new(0));
        let mut links = Vec::new();
        let mut i = 0;

        while i < tokens.len() {
            let tok = tokens[i];
            if tok.kind != K::Con {
                i += 1;
                continue;
            }
            // Collect a contiguous qualified chain `A.B.C` (without intervening whitespace).
            let start = tok.start;
            let mut end = tok.end;
            let mut j = i + 1;
            while j + 1 < tokens.len()
                && tokens[j].kind == K::Dot
                && tokens[j].start == end
                && matches!(tokens[j + 1].kind, K::Con | K::Ident)
                && tokens[j + 1].start == tokens[j].end
            {
                end = tokens[j + 1].end;
                j += 2;
            }
            let slice = &text[start as usize..end as usize];
            if let Some(kind) = self.classify_doc_target(slice) {
                links.push(DocLink {
                    start,
                    end,
                    target: slice.to_owned(),
                    kind,
                });
                i = j;
                continue;
            }
            // If a longer dotted path didn't resolve as a whole (for example
            // `Type.field`), try the leading constructor/module prefix.
            if j > i + 1 {
                let head = &text[tok.start as usize..tok.end as usize];
                if let Some(kind) = self.classify_doc_target(head) {
                    links.push(DocLink {
                        start: tok.start,
                        end: tok.end,
                        target: head.to_owned(),
                        kind,
                    });
                }
            }
            i += 1;
        }

        links
    }

    fn classify_doc_target(&self, query: &str) -> Option<DocLinkKind> {
        if let Some(resolved) = self.resolve_symbol(query) {
            return Some(match resolved {
                ResolvedSymbol::Operation { .. } => DocLinkKind::Value,
                ResolvedSymbol::Exports { entries, .. } => {
                    let first = entries.first()?;
                    match first.export.decl {
                        Decl::Class => DocLinkKind::Class,
                        Decl::Service => match first.export.definition.as_deref() {
                            Some(TypeDef {
                                form: Form::Service { effect: true, .. },
                                ..
                            }) => DocLinkKind::Effect,
                            _ => DocLinkKind::Service,
                        },
                        Decl::Constructor => DocLinkKind::Constructor,
                        Decl::Let | Decl::Foreign | Decl::Blocked | Decl::Method => {
                            DocLinkKind::Value
                        }
                        Decl::Adt
                        | Decl::Alias
                        | Decl::Opaque
                        | Decl::Abstract
                        | Decl::Error
                        | Decl::Kind
                        | Decl::KindMember
                        | Decl::TypeLet
                        | Decl::ModuleType => DocLinkKind::Type,
                    }
                }
            });
        }
        let resolved_mod = self.resolve_module_name(query);
        if self.find_module_interface(&resolved_mod).is_some() {
            return Some(DocLinkKind::Module);
        }
        None
    }
}
