//! The arguments and result of `run --code` as Flick literals. Arguments
//! are numbers, `true` and `false`, strings, `()`, and lists and tuples of
//! them, read by the type the code expects; a result prints in the same
//! syntax, records and variants included.

use std::fmt::{self, Write as _};

use flick_core::source::FileId;
use flick_core::syntax::kind::SyntaxKind as K;
use flick_core::syntax::lexer::lex;
use flick_core::syntax::literal::{integer_value, number_value, string_value};
use flick_core::types::{Type, show_type};
use flick_vm::embed::EmbedValue;

/// The value `text` spells as a Flick literal of type `ty`.
pub(super) fn read(text: &str, ty: &Type) -> Result<EmbedValue, String> {
    let (tokens, errors) = lex(text, FileId::default());
    let mut reader = Reader {
        tokens: (tokens.iter())
            .filter(|token| !token.kind.is_trivia())
            .map(|token| (token.kind, &text[token.start as usize..token.end as usize]))
            .collect(),
        at: 0,
    };
    let value = if errors.is_empty() {
        reader.value(ty)
    } else {
        Err(String::new())
    };
    match value {
        Ok(value) if reader.at == reader.tokens.len() => Ok(value),
        Err(reason) if !reason.is_empty() => Err(reason),
        _ => Err(format!("`{text}` is no `{}`", show_type(ty))),
    }
}

struct Reader<'t> {
    tokens: Vec<(K, &'t str)>,
    at: usize,
}

impl<'t> Reader<'t> {
    fn next(&mut self) -> Option<(K, &'t str)> {
        let token = self.tokens.get(self.at).copied();
        self.at += 1;
        token
    }

    fn eat(&mut self, kind: K) -> bool {
        let found = self.tokens.get(self.at).is_some_and(|&(k, _)| k == kind);
        self.at += usize::from(found);
        found
    }

    /// The value of type `ty` the tokens start with; an empty reason when
    /// they spell none.
    fn value(&mut self, ty: &Type) -> Result<EmbedValue, String> {
        let none = String::new;
        if let Type::Tuple(items) = ty {
            return self
                .sequence(K::LParen, K::RParen, items.len(), |reader, i| {
                    reader.value(&items[i])
                })
                .map(EmbedValue::Tuple);
        }
        let (Type::Con { module, name }, args) = ty.spine() else {
            return Err(unsupported(ty));
        };
        if module != "Prelude" {
            return Err(unsupported(ty));
        }
        match (name.as_str(), args.as_slice()) {
            ("Unit", []) if self.eat(K::LParen) && self.eat(K::RParen) => Ok(EmbedValue::Unit),
            ("Bool", []) => match self.next() {
                Some((K::TrueKw, _)) => Ok(EmbedValue::Bool(true)),
                Some((K::FalseKw, _)) => Ok(EmbedValue::Bool(false)),
                _ => Err(none()),
            },
            ("Int", []) => (self.integer())
                .and_then(|n| i32::try_from(n).ok())
                .map(EmbedValue::Int)
                .ok_or_else(none),
            ("Int64", []) => (self.integer())
                .and_then(|n| i64::try_from(n).ok())
                .map(EmbedValue::Int64)
                .ok_or_else(none),
            ("Float", []) => {
                let negative = self.eat(K::Minus);
                match self.next() {
                    Some((K::Number, text)) => number_value(text)
                        .map(|f| EmbedValue::Float(if negative { -f } else { f }))
                        .ok_or_else(none),
                    _ => Err(none()),
                }
            }
            ("String", []) => match self.next() {
                Some((K::String, text)) => Ok(EmbedValue::String(string_value(text))),
                _ => Err(none()),
            },
            ("List", [item]) => self
                .sequence(K::LBracket, K::RBracket, usize::MAX, |reader, _| {
                    reader.value(item)
                })
                .map(EmbedValue::List),
            ("Unit", []) => Err(none()),
            _ => Err(unsupported(ty)),
        }
    }

    fn integer(&mut self) -> Option<i128> {
        let negative = self.eat(K::Minus);
        match self.next()? {
            (K::Number, text) => integer_value(text).map(|n| if negative { -n } else { n }),
            _ => None,
        }
    }

    /// `count` comma-separated items between `open` and `close`, or any
    /// number of them when `count` is `usize::MAX`.
    fn sequence(
        &mut self,
        open: K,
        close: K,
        count: usize,
        mut item: impl FnMut(&mut Self, usize) -> Result<EmbedValue, String>,
    ) -> Result<Vec<EmbedValue>, String> {
        if !self.eat(open) {
            return Err(String::new());
        }
        let mut items = Vec::new();
        while !self.eat(close) {
            if !items.is_empty() && !self.eat(K::Comma) || items.len() == count {
                return Err(String::new());
            }
            items.push(item(self, items.len())?);
        }
        if count != usize::MAX && items.len() != count {
            return Err(String::new());
        }
        Ok(items)
    }
}

fn unsupported(ty: &Type) -> String {
    format!(
        "`--code` reads arguments of type `Int`, `Int64`, `Float`, `Bool`, `String`, `Unit`, \
         and lists and tuples of them; not `{}`",
        show_type(ty)
    )
}

/// `value` as a Flick literal.
pub(super) fn show(value: &EmbedValue) -> String {
    let mut out = String::new();
    let _ = write(&mut out, value, false);
    out
}

fn write(out: &mut String, value: &EmbedValue, nested: bool) -> fmt::Result {
    let items = |out: &mut String, items: &[EmbedValue], open, close| {
        out.push_str(open);
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            write(out, item, false)?;
        }
        out.push_str(close);
        Ok(())
    };
    match value {
        EmbedValue::Unit => out.push_str("()"),
        EmbedValue::Bool(b) => write!(out, "{b}")?,
        EmbedValue::Int(n) => write!(out, "{n}")?,
        EmbedValue::Int64(n) => write!(out, "{n}")?,
        EmbedValue::Float(f) => write!(out, "{f:?}")?,
        EmbedValue::String(s) => write!(out, "{s:?}")?,
        EmbedValue::Bytes(bytes) => write!(out, "{bytes:?}")?,
        EmbedValue::List(list) => items(out, list, "[", "]")?,
        EmbedValue::Tuple(tuple) => items(out, tuple, "(", ")")?,
        EmbedValue::Record(fields) => {
            out.push('{');
            for (i, (name, field)) in fields.iter().enumerate() {
                out.push_str(if i == 0 { " " } else { ", " });
                write!(out, "{name} = ")?;
                write(out, field, false)?;
            }
            out.push_str(if fields.is_empty() { "}" } else { " }" });
        }
        EmbedValue::Variant { tag, fields } => {
            let parens = nested && !fields.is_empty();
            out.push_str(if parens { "(" } else { "" });
            out.push_str(tag);
            for field in fields {
                out.push(' ');
                write(out, field, true)?;
            }
            out.push_str(if parens { ")" } else { "" });
        }
        EmbedValue::Lease(_) => out.push_str("<lease>"),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prelude(name: &str) -> Type {
        Type::Con {
            module: "Prelude".into(),
            name: name.into(),
        }
    }

    fn list(item: Type) -> Type {
        Type::App {
            head: Box::new(prelude("List")),
            arg: Box::new(item),
        }
    }

    #[test]
    fn arguments_read_as_the_literals_of_their_type() {
        let int = prelude("Int");
        let pair = Type::Tuple(vec![prelude("String"), prelude("Bool")]);
        let cases = [
            ("-42", int.clone(), EmbedValue::Int(-42)),
            ("0x10", int.clone(), EmbedValue::Int(16)),
            (
                "9000000000",
                prelude("Int64"),
                EmbedValue::Int64(9_000_000_000),
            ),
            ("-1.5", prelude("Float"), EmbedValue::Float(-1.5)),
            ("()", prelude("Unit"), EmbedValue::Unit),
            (
                "[1, 2]",
                list(int.clone()),
                EmbedValue::List(vec![EmbedValue::Int(1), EmbedValue::Int(2)]),
            ),
            ("[]", list(int.clone()), EmbedValue::List(Vec::new())),
            (
                r#"("a\n", true)"#,
                pair.clone(),
                EmbedValue::Tuple(vec![
                    EmbedValue::String("a\n".to_owned()),
                    EmbedValue::Bool(true),
                ]),
            ),
        ];
        for (text, ty, expected) in cases {
            assert_eq!(read(text, &ty), Ok(expected), "{text}");
        }
        for (text, ty) in [
            ("9000000000", int.clone()),
            ("1 2", int.clone()),
            ("1.5", int.clone()),
            ("[1,", list(int.clone())),
            ("[1 2]", list(int.clone())),
            ("(\"a\")", pair.clone()),
            ("(\"a\", true, false)", pair),
            ("\"open", prelude("String")),
        ] {
            let error = read(text, &ty).expect_err(text);
            assert!(error.starts_with(&format!("`{text}` is no `")), "{error}");
        }
        let error = read("1", &prelude("Char")).expect_err("no reader");
        assert!(error.ends_with("not `Char`"), "{error}");
    }

    #[test]
    fn a_result_prints_as_a_literal() {
        let value = EmbedValue::List(vec![
            EmbedValue::Variant {
                tag: "Some".to_owned(),
                fields: vec![EmbedValue::Variant {
                    tag: "Ok".to_owned(),
                    fields: vec![EmbedValue::String("hi \"x\"".to_owned())],
                }],
            },
            EmbedValue::Variant {
                tag: "None".to_owned(),
                fields: Vec::new(),
            },
        ]);
        assert_eq!(show(&value), r#"[Some (Ok "hi \"x\""), None]"#);
        let record = EmbedValue::record([("x", EmbedValue::Float(1.0)), ("y", EmbedValue::Unit)]);
        assert_eq!(show(&record), "{ x = 1.0, y = () }");
        assert_eq!(
            show(&EmbedValue::Tuple(vec![
                EmbedValue::Bool(false),
                EmbedValue::Int64(-3)
            ])),
            "(false, -3)"
        );
    }
}
