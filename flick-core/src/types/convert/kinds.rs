//! Kinds as written in type parameters: `Type`, `Type -> Type`, `Row Type`,
//! the built-in row kinds and the finite kinds of `kind` declarations.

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
                    && self.text_of(children[0]) == "Row" =>
            {
                Kind::Row(Box::new(self.kind(children[1])))
            }
            K::AppType if children.len() == 2 && children[0].kind == K::NameType => {
                let Some((head, _)) = self.type_name(children[0], super::Free::Reject) else {
                    return Kind::Type;
                };
                let arg = self.kind(children[1]);
                let role = if head.is_lang(Lang::List) && arg == Kind::Symbol {
                    Some(Lang::RowKeys)
                } else if head.is_lang(Lang::Option) && arg == Kind::Type {
                    Some(Lang::RowFieldType)
                } else {
                    None
                };
                if let Some(item) = role.and_then(|role| lang::table().find(role)) {
                    Kind::Named {
                        module: item.module.clone(),
                        name: item.name.clone(),
                    }
                } else {
                    let text = self.text_of(node);
                    self.error(
                        codes::T002,
                        self.span(node),
                        format!("`{text}` is not a kind"),
                    );
                    Kind::Type
                }
            }
            K::NameType => {
                let tokens: Vec<_> = node.child_tokens().filter(|t| t.kind != K::Dot).collect();
                let parts: Vec<&str> = tokens.iter().map(|t| t.text(self.text)).collect();
                if let [name] = parts[..]
                    && let Some(kind) = Kind::builtin(name)
                {
                    return kind;
                }
                let Some((name, qualifier)) = parts.split_last() else {
                    return Kind::Type;
                };
                match self.find_type(node, &qualifier.join("."), name) {
                    Some((module, def)) if def.form == Form::Kind => {
                        self.typing.type_names.insert(
                            (node.range().0, node.range().1),
                            (module, (*name).to_owned()),
                        );
                        def.kind
                    }
                    Some(_) => {
                        self.error(
                            codes::T002,
                            self.span(node),
                            format!("`{name}` is a type, not a kind"),
                        );
                        Kind::Type
                    }
                    None => Kind::Type,
                }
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
}
