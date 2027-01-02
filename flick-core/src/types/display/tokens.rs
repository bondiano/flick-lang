//! Structured token emission for source-syntax types and kinds, powering
//! cross-linked API signatures without drifting from [`super::show_signature`].

use serde::Serialize;

use super::{Naming, Prec, Printer};
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::regions::{has_live, strip_elided, strip_live};
use crate::types::shown::short_form;
use crate::types::ty::Type;
use crate::types::unify::Store;

/// One syntax-colored and optionally cross-linked fragment of a rendered
/// Flick type or kind signature.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TypeToken {
    Text {
        text: String,
    },
    Keyword {
        text: String,
    },
    Punct {
        text: String,
    },
    Var {
        text: String,
    },
    Literal {
        text: String,
    },
    /// Reference to a declared type, class, service, effect, kind, or
    /// type-level function in `module`.
    Ref {
        text: String,
        module: String,
        name: String,
    },
}

impl TypeToken {
    #[must_use]
    pub fn text(&self) -> &str {
        match self {
            Self::Text { text }
            | Self::Keyword { text }
            | Self::Punct { text }
            | Self::Var { text }
            | Self::Literal { text }
            | Self::Ref { text, .. } => text,
        }
    }
}

/// Sink shared by plain-text (`String`) and structured (`TokenBuf`) type printers.
pub(super) trait TypeSink {
    fn push_str(&mut self, s: &str);
    fn push_char(&mut self, c: char);

    fn push_keyword(&mut self, s: &str) {
        self.push_str(s);
    }

    fn push_punct(&mut self, s: &str) {
        self.push_str(s);
    }

    fn push_var(&mut self, s: &str) {
        self.push_str(s);
    }

    fn push_literal(&mut self, s: &str) {
        self.push_str(s);
    }

    fn push_ref(&mut self, text: &str, _module: &str, _name: &str) {
        self.push_str(text);
    }
}

impl TypeSink for String {
    #[inline]
    fn push_str(&mut self, s: &str) {
        String::push_str(self, s);
    }

    #[inline]
    fn push_char(&mut self, c: char) {
        String::push(self, c);
    }
}

#[derive(Default)]
struct TokenBuf(Vec<TypeToken>);

impl TokenBuf {
    fn push_text(&mut self, s: &str) {
        if s.is_empty() {
            return;
        }
        if let Some(TypeToken::Text { text }) = self.0.last_mut() {
            text.push_str(s);
        } else {
            self.0.push(TypeToken::Text { text: s.to_owned() });
        }
    }
}

impl TypeSink for TokenBuf {
    fn push_str(&mut self, s: &str) {
        self.push_text(s);
    }

    fn push_char(&mut self, c: char) {
        let mut buf = [0u8; 4];
        let s = c.encode_utf8(&mut buf);
        if matches!(
            c,
            '(' | ')' | '{' | '}' | '[' | ']' | ',' | ';' | '^' | '|' | '.' | ':' | '-' | '+'
        ) {
            self.push_punct(s);
        } else {
            self.push_text(s);
        }
    }

    fn push_keyword(&mut self, s: &str) {
        if !s.is_empty() {
            self.0.push(TypeToken::Keyword { text: s.to_owned() });
        }
    }

    fn push_punct(&mut self, s: &str) {
        if s.is_empty() {
            return;
        }
        if let Some(TypeToken::Punct { text }) = self.0.last_mut() {
            text.push_str(s);
        } else {
            self.0.push(TypeToken::Punct { text: s.to_owned() });
        }
    }

    fn push_var(&mut self, s: &str) {
        if !s.is_empty() {
            self.0.push(TypeToken::Var { text: s.to_owned() });
        }
    }

    fn push_literal(&mut self, s: &str) {
        if !s.is_empty() {
            self.0.push(TypeToken::Literal { text: s.to_owned() });
        }
    }

    fn push_ref(&mut self, text: &str, module: &str, name: &str) {
        if text.is_empty() {
            return;
        }
        if module.is_empty() {
            self.push_text(text);
        } else {
            self.0.push(TypeToken::Ref {
                text: text.to_owned(),
                module: module.to_owned(),
                name: name.to_owned(),
            });
        }
    }
}

/// Tokenized form of [`super::show_type`]: concatenating every token's text
/// reproduces [`super::show_type`] exactly.
#[must_use]
pub fn show_type_tokens(t: &Type) -> Vec<TypeToken> {
    let t = &strip_elided(t);
    let stripped;
    let t = if has_live(t) {
        stripped = strip_live(t);
        &stripped
    } else {
        t
    };
    let store = Store::default();
    let mut out = TokenBuf::default();
    Printer {
        store: &store,
        naming: Naming::Short,
        zero: false,
    }
    .print(t, Prec::Top, &mut out);
    out.0
}

/// Tokenized form of [`super::show_signature`]: concatenating every token's
/// text reproduces [`super::show_signature`] exactly.
#[must_use]
pub fn show_signature_tokens(t: &Type) -> Vec<TypeToken> {
    let t = &strip_elided(t);
    let stripped;
    let t = if has_live(t) {
        stripped = strip_live(t);
        &stripped
    } else {
        t
    };
    let store = Store::default();
    let mut out = TokenBuf::default();
    Printer {
        store: &store,
        naming: Naming::Short,
        zero: true,
    }
    .print(&short_form(t, &store), Prec::Top, &mut out);
    out.0
}

/// Tokenized form of [`Kind`]'s `Display` output.
#[must_use]
pub fn show_kind_tokens(kind: &Kind) -> Vec<TypeToken> {
    let mut out = TokenBuf::default();
    write_kind(kind, &mut out);
    out.0
}

fn write_kind_atom(kind: &Kind, out: &mut TokenBuf) {
    if matches!(
        kind,
        Kind::Arrow(..) | Kind::Fun(..) | Kind::Row(_) | Kind::List(_) | Kind::App(..)
    ) {
        out.push_punct("(");
        write_kind(kind, out);
        out.push_punct(")");
    } else {
        write_kind(kind, out);
    }
}

fn write_kind(kind: &Kind, out: &mut TokenBuf) {
    match kind {
        Kind::Type => out.push_keyword("Type"),
        Kind::Module => out.push_keyword("Module"),
        Kind::ServiceRow => out.push_keyword("ServiceRow"),
        Kind::ErrorRow => out.push_keyword("ErrorRow"),
        Kind::CaptureRow => out.push_keyword("CaptureRow"),
        Kind::Symbol => out.push_keyword("Symbol"),
        Kind::Region => out.push_keyword("Region"),
        Kind::Constraint => out.push_keyword("Constraint"),
        Kind::Service => out.push_keyword("Service"),
        Kind::Nat => out.push_keyword("Nat"),
        Kind::Int => out.push_keyword("Int"),
        Kind::Char => out.push_keyword("Char"),
        Kind::Row(inner) => {
            out.push_keyword("Row");
            out.push_str(" ");
            if matches!(**inner, Kind::Arrow(..)) {
                out.push_punct("(");
                write_kind(inner, out);
                out.push_punct(")");
            } else {
                write_kind(inner, out);
            }
        }
        Kind::Named { module, name } if lang::is(Lang::RowFieldType, module, name) => {
            out.push_ref("Option", module, name);
        }
        Kind::Named { module, name } => out.push_ref(name, module, name),
        Kind::Var(name) => out.push_var(name),
        Kind::Arrow(a, b) | Kind::Fun(a, b) => {
            if matches!(**a, Kind::Arrow(..) | Kind::Fun(..)) {
                out.push_punct("(");
                write_kind(a, out);
                out.push_punct(")");
            } else {
                write_kind(a, out);
            }
            out.push_punct(" -> ");
            write_kind(b, out);
        }
        Kind::List(inner) => {
            out.push_keyword("List");
            out.push_str(" ");
            write_kind_atom(inner, out);
        }
        Kind::Tuple(items) => {
            out.push_punct("(");
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_punct(", ");
                }
                write_kind(item, out);
            }
            out.push_punct(")");
        }
        Kind::App(head, arg) => {
            write_kind(head, out);
            out.push_str(" ");
            write_kind_atom(arg, out);
        }
        Kind::Meta(_) => out.push_punct("_"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::tests::check_text;
    use crate::types::{show_signature, show_type};

    fn join_tokens(tokens: &[TypeToken]) -> String {
        tokens.iter().map(TypeToken::text).collect()
    }

    #[test]
    fn tokenized_signatures_match_plain_display_and_preserve_refs() {
        let source = r"module Api exposing (..)

type Box a = Box a
type error Boom = Boom String
service Log =
  write : String -> Unit
class Named a =
  label : a -> String

transform : (Named a) => Box a ->{Log; Boom} Option (List String)
let transform (Box x) =
  Log.write (label x)
  Some [label x]
";
        let (_, interface) = check_text("Api", source).expect("checked");
        let export = interface
            .exports
            .iter()
            .find(|e| e.entity.name == "transform")
            .expect("transform export");
        let scheme = export.scheme.as_ref().expect("scheme");
        let tokens = show_signature_tokens(scheme);
        assert_eq!(join_tokens(&tokens), show_signature(scheme));
        assert_eq!(join_tokens(&show_type_tokens(scheme)), show_type(scheme));

        let refs: Vec<(&str, &str)> = tokens
            .iter()
            .filter_map(|t| match t {
                TypeToken::Ref { module, name, .. } => Some((module.as_str(), name.as_str())),
                _ => None,
            })
            .collect();
        assert!(refs.contains(&("Api", "Named")), "{refs:?}");
        assert!(refs.contains(&("Api", "Box")), "{refs:?}");
        assert!(refs.contains(&("Api", "Log")), "{refs:?}");
        assert!(refs.contains(&("Api", "Boom")), "{refs:?}");
        assert!(refs.contains(&("Prelude", "Option")), "{refs:?}");
        assert!(refs.contains(&("Prelude", "List")), "{refs:?}");
        assert!(refs.contains(&("Prelude", "String")), "{refs:?}");
    }

    #[test]
    fn tokenized_kinds_match_display() {
        let kinds = [
            Kind::Type,
            Kind::arrow(Kind::Type, Kind::Type),
            Kind::arrow(Kind::arrow(Kind::Type, Kind::Type), Kind::Constraint),
            Kind::Row(Box::new(Kind::Type)),
            Kind::List(Box::new(Kind::Nat)),
            Kind::App(
                Box::new(Kind::Named {
                    module: "Row".to_owned(),
                    name: "Truth".to_owned(),
                }),
                Box::new(Kind::Symbol),
            ),
        ];
        for kind in &kinds {
            assert_eq!(join_tokens(&show_kind_tokens(kind)), kind.to_string());
        }
    }
}
