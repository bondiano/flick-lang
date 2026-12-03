//! Kinds as written in type parameters and kind signatures: `Type`,
//! `Type -> Type`, `Row Type`, the built-in row kinds, the index kinds
//! `Nat`, `Int`, `Char`, `List k` and tuples, the kinds of `kind`
//! declarations applied to their arguments, and kind variables in scope.

use crate::diagnostics::codes;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::type_let::is_index_expression;

/// Whether a syntax node is a type rather than a row or annotation part.
pub fn is_type(kind: K) -> bool {
    ((K::NameType..=K::CaptureType).contains(&kind) || is_index_expression(kind))
        && !matches!(
            kind,
            K::EffectAnnot | K::Row | K::RowTail | K::RowSpread | K::RowOmit | K::RecordTypeField
        )
}

/// `a Type`, `an ErrorRow`.
pub(super) fn with_article(kind: &Kind) -> String {
    let text = kind.to_string();
    let vowel = text.starts_with(['A', 'E', 'I', 'O', 'U']);
    format!("{} {text}", if vowel { "an" } else { "a" })
}

impl Checker<'_> {
    /// A kind written in a type parameter or a `forall`-free position.
    pub fn kind(&mut self, node: &Node) -> Kind {
        let children: Vec<&Node> = node.nodes().collect();
        match node.kind {
            K::ParenType => self.kind(children[0]),
            K::ArrowType => {
                let result = children.iter().skip(1).find(|c| is_type(c.kind));
                let result = result.map_or(Kind::Type, |r| self.kind(r));
                Kind::arrow(self.kind(children[0]), result)
            }
            K::AppType
                if children.len() == 2
                    && children[0].kind == K::NameType
                    && matches!(self.text_of(children[0]).as_str(), "Row" | "List") =>
            {
                let inner = Box::new(self.kind(children[1]));
                match self.text_of(children[0]).as_str() {
                    "Row" => Kind::Row(inner),
                    _ => Kind::List(inner),
                }
            }
            K::AppType if children[0].kind == K::NameType => {
                let args = children[1..].iter().map(|c| self.kind(c)).collect();
                self.declared_kind(children[0], args)
            }
            K::TupleType => Kind::Tuple(children.iter().map(|c| self.kind(c)).collect()),
            K::NameType => {
                let tokens: Vec<_> = node.child_tokens().filter(|t| t.kind != K::Dot).collect();
                if let [token] = tokens[..]
                    && token.kind == K::Ident
                {
                    let name = token.text(self.text);
                    if self.kind_vars.iter().any(|v| v == name) {
                        return Kind::Var(name.to_owned());
                    }
                    self.error(
                        codes::T002,
                        self.span(node),
                        format!(
                            "unknown kind variable `{name}`: a kind signature binds it with `forall {name}.`, a `kind` as a parameter"
                        ),
                    );
                    return Kind::Type;
                }
                let parts: Vec<&str> = tokens.iter().map(|t| t.text(self.text)).collect();
                if let [name] = parts[..]
                    && let Some(kind) = Kind::builtin(name)
                {
                    return kind;
                }
                self.declared_kind(node, Vec::new())
            }
            K::ForallType => {
                self.error(
                    codes::T002,
                    self.span(node),
                    "a kind quantifies its variables only at the start of a kind signature",
                );
                Kind::Type
            }
            _ => {
                let text = self.text_of(node);
                self.error(
                    codes::T002,
                    self.span(node),
                    format!("`{text}` is not a kind"),
                );
                Kind::Type
            }
        }
    }

    /// Symbol lists can be represented as checked indices in ordinary types.
    /// A nonempty string literal list also fixes a polymorphic element kind.
    pub(super) fn symbol_list(&mut self, expected: &Kind, items: &[&Node]) -> bool {
        let list = Kind::List(Box::new(Kind::Symbol));
        self.kinds.resolve_deep(expected) == list
            || (!items.is_empty()
                && items
                    .iter()
                    .all(|n| n.kind == K::NameType && n.has_token(K::String))
                && self.kinds.unify(expected, &list).is_ok())
    }

    /// The kind a `kind` declaration names, applied to `args`, one for each
    /// of its parameters.
    fn declared_kind(&mut self, node: &Node, args: Vec<Kind>) -> Kind {
        let tokens: Vec<_> = node.child_tokens().filter(|t| t.kind != K::Dot).collect();
        let parts: Vec<&str> = tokens.iter().map(|t| t.text(self.text)).collect();
        let Some((name, qualifier)) = parts.split_last() else {
            return Kind::Type;
        };
        let Some((module, def)) = self.find_type(node, &qualifier.join("."), name) else {
            return Kind::Type;
        };
        self.typing.type_names.insert(
            (node.range().0, node.range().1),
            (module.clone(), (*name).to_owned()),
        );
        if args.is_empty() && lang::is(Lang::RowKeys, &module, name) {
            return Kind::List(Box::new(Kind::Symbol));
        }
        if let [element] = args.as_slice() {
            if lang::is(Lang::List, &module, name) {
                return Kind::List(Box::new(element.clone()));
            }
            if *element == Kind::Type && lang::is(Lang::Option, &module, name) {
                let item = lang::item(Lang::RowFieldType);
                return Kind::Named {
                    module: item.module.clone(),
                    name: item.name.clone(),
                };
            }
        }
        let Form::Kind { params, .. } = def.form else {
            self.error(
                codes::T002,
                self.span(node),
                format!("`{name}` is a type, not a kind"),
            );
            return Kind::Type;
        };
        if params.len() != args.len() {
            self.error(
                codes::T002,
                self.span(node),
                format!(
                    "the kind `{name}` takes {} argument(s), but {} are given",
                    params.len(),
                    args.len()
                ),
            );
            return Kind::Type;
        }
        args.into_iter().fold(def.kind, |head, arg| {
            Kind::App(Box::new(head), Box::new(arg))
        })
    }
}
