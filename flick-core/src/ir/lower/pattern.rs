//! Patterns. The alternatives of an or-pattern bind the same names, so they
//! share the unique names the first alternative binds.

use super::Lower;
use super::literals::number;
use crate::ir::{Lit, Pat};
use crate::numeric::Num;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::handle::failed_pattern;
use crate::types::{Ref, dict_local};

impl Lower<'_> {
    pub(super) fn pattern(&mut self, node: &Node) -> Pat {
        let children: Vec<&Node> = node.nodes().collect();
        match node.kind {
            K::VarPat => {
                let name = self.token_text(node, K::Ident).unwrap_or_default();
                let fresh = self.reuse.is_none();
                let unique = self.binder(&name, node.range().0);
                if fresh {
                    self.record_pat_binder_type(&unique, node.range());
                }
                Pat::Bind(unique)
            }
            K::ParenPat | K::AnnotPat => self.pattern(children[0]),
            K::LitPat => {
                let tokens: Vec<_> = node.child_tokens().collect();
                let Some(last) = tokens.last() else {
                    return Pat::Wild;
                };
                let negative = tokens.len() > 1;
                let text = last.text(self.text);
                Pat::Lit(match last.kind {
                    K::TrueKw => Lit::Bool(true),
                    K::FalseKw => Lit::Bool(false),
                    K::String => Lit::String(literal::string_value(text)),
                    K::BigInt => number(Some(Num::BigInt), text, negative),
                    K::Char => return Pat::Wild,
                    _ => number(
                        self.typing.numeric.get(&node.range()).copied(),
                        text,
                        negative,
                    ),
                })
            }
            K::UnitPat => Pat::Lit(Lit::Unit),
            K::TuplePat => Pat::Tuple(children.iter().map(|c| self.pattern(c)).collect()),
            K::ListPat => {
                let (rest, items): (Vec<&Node>, Vec<&Node>) =
                    children.iter().partition(|c| c.kind == K::RestPat);
                Pat::List(
                    items.iter().map(|c| self.pattern(c)).collect(),
                    rest.first()
                        .and_then(|r| r.nodes().next())
                        .map(|r| Box::new(self.pattern(r))),
                )
            }
            K::RecordPat => Pat::Record(
                node.nodes()
                    .filter(|n| n.kind == K::RecordPatField)
                    .filter_map(|field| {
                        let label = self.token_text(field, K::Ident)?;
                        let pat = if let Some(p) = field.nodes().next() {
                            self.pattern(p)
                        } else {
                            let fresh = self.reuse.is_none();
                            let unique = self.binder(&label, field.range().0);
                            if fresh {
                                self.record_pat_binder_type(&unique, field.range());
                            }
                            Pat::Bind(unique)
                        };
                        Some((label, pat))
                    })
                    .collect(),
            ),
            K::AsPat => self.as_pattern(&children),
            K::OrPat => self.or_pattern(&children),
            K::ConPat => {
                if let Some(inner) = failed_pattern(node, self.text) {
                    return self.pattern(inner);
                }
                let Some(Ref::Constructor(c)) = self.typing.names.get(&node.range()) else {
                    panic!("the checker resolved the constructor pattern");
                };
                let mut c = c.clone();
                if let Some(fields) = self.ir_con_fields(node.range()) {
                    c.fields = fields;
                }
                let type_args = self.ir_type_args(node.range());
                if !type_args.is_empty() {
                    c.type_args = type_args;
                }
                let mut args: Vec<Pat> = children.iter().map(|p| self.pattern(p)).collect();
                // the dictionaries the value holds, after its fields
                let start = node.range().0;
                args.extend((0..c.dicts).map(|i| Pat::Bind(dict_local(start, i))));
                Pat::Con(c, args)
            }
            _ => Pat::Wild,
        }
    }

    fn as_pattern(&mut self, children: &[&Node]) -> Pat {
        let inner = self.pattern(children[0]);
        let alias = children[1];
        let name = self.token_text(alias, K::Ident).unwrap_or_default();
        let fresh = self.reuse.is_none();
        let unique = self.binder(&name, alias.range().0);
        if fresh {
            self.record_pat_binder_type(&unique, alias.range());
        }
        Pat::As(Box::new(inner), unique)
    }

    fn or_pattern(&mut self, children: &[&Node]) -> Pat {
        let mark = self.scope.len();
        let mut alternatives = Vec::new();
        let mut iter = children.iter();
        if let Some(first) = iter.next() {
            alternatives.push(self.pattern(first));
        }
        let mut bound = self.reuse.clone().unwrap_or_default();
        bound.extend_from_slice(&self.scope[mark..]);
        let saved = self.reuse.replace(bound);
        alternatives.extend(iter.map(|alt| self.pattern(alt)));
        self.reuse = saved;
        Pat::Or(alternatives)
    }

    /// A name a pattern binds: fresh, or the first alternative's.
    fn binder(&mut self, name: &str, at: u32) -> String {
        if let Some(reuse) = &self.reuse
            && let Some((_, _, unique)) = reuse.iter().find(|(n, _, _)| n == name)
        {
            return unique.clone();
        }
        self.bind(name, at)
    }
}
