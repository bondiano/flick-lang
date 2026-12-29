//! Queries over top-level items: signature spans, value lookup, and
//! unresolved-type checks.

use super::{State, covers, foreign_name, next_non_attr};
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::syntax::cst::{Node, foreign_group_entries, foreign_specializations};
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::bindings::{let_parts, signature_name};
use crate::types::convert::is_type;
use crate::types::kinds::Kind;
use crate::types::ty::Type;

impl<'a> Checker<'a> {
    /// The signature of the top-level declaration around `span`.
    pub(in crate::types) fn signature_around(&self, span: Span) -> Option<&'a Node> {
        self.top.items.iter().find_map(|item| {
            let (start, end) = item.decl.range();
            (start <= span.start && span.end <= end)
                .then_some(item.sig)
                .flatten()
        })
    }

    /// Finds the `K::Signature` paired directly with `node` (`K::LetDecl`):
    /// either the top-level signature for that exact `LetDecl`, or a local
    /// `K::Signature` sibling immediately preceding it in the same block.
    pub(in crate::types) fn signature_for_let(&self, node: &Node) -> Option<&'a Node> {
        fn find_local_sig<'a>(cur: &'a Node, target: (u32, u32)) -> Option<&'a Node> {
            let mut prev_sig: Option<&'a Node> = None;
            for child in cur.nodes() {
                let r = child.range();
                if r == target {
                    return prev_sig;
                }
                if r.0 <= target.0 && target.1 <= r.1 {
                    return find_local_sig(child, target);
                }
                prev_sig = (child.kind == K::Signature).then_some(child);
            }
            None
        }
        let target = node.range();
        let top = self.top.items.iter().find(|item| {
            let (start, end) = item.decl.range();
            start <= target.0 && target.1 <= end
        })?;
        if top.decl.range() == target {
            return top.sig;
        }
        find_local_sig(top.decl, target)
    }

    /// The top-level declaration containing `span`: a paired signature and
    /// definition share one owner, and any other top-level declaration (such
    /// as a `class`, `instance`, or `type` declaration) owns only itself.
    pub(in crate::types) fn owner_of(&self, span: Span) -> Option<(u32, u32)> {
        let within = |node: &Node| {
            let (start, end) = node.range();
            (start <= span.start && span.end <= end)
                || (span.start < self.generated && covers(node, span.start, self.generated))
        };
        if let Some(item) = self
            .top
            .items
            .iter()
            .find(|item| item.sig.is_some_and(within) || within(item.decl))
        {
            return Some(item.decl.range());
        }
        self.root?
            .nodes()
            .find(|node| within(node))
            .map(Node::range)
    }

    /// The top-level declaration whose text holds `span`, if any.
    pub(in crate::types) fn decl_at(&self, span: Span) -> Option<&'a Node> {
        let inside = |d: &Node| d.range().0 <= span.start && span.end <= d.range().1;
        (self.top.items.iter()).map(|i| i.decl).find(|d| inside(d))
    }
}

impl<'a> Checker<'a> {
    /// Where the top-level declaration being checked ends.
    pub fn current_end(&self) -> Option<u32> {
        self.top.current.map(|i| self.top.items[i].decl.range().1)
    }

    /// The definition of a value resolved to this module.
    pub(in crate::types) fn value_decl(&self, name: &str) -> Option<&'a Node> {
        self.top.by_name.get(name).map(|&i| self.top.items[i].decl)
    }

    /// The number of parameters written on the declaration of this
    /// module's top-level value `name`: `let f a b = …` names two, `let f = …`
    /// none.
    pub(in crate::types) fn written_params(&self, name: &str) -> usize {
        let decl = self.value_decl(name);
        let params = decl.and_then(|d| d.nodes().find(|n| n.kind == K::Params));
        params.map_or(0, |p| p.nodes().count())
    }

    /// The type the signature of this module's top-level value `name` gives.
    pub(in crate::types) fn signed_type(&self, name: &str) -> Option<Type> {
        let i = *self.top.by_name.get(name)?;
        self.top.items[i].scheme.as_ref().map(|(s, _)| s.clone())
    }

    /// An implementation without a signature inherits its checked type from
    /// the general declaration, even when it appears first in source order.
    /// A symbol in foreign metadata has no independent source declaration.
    pub(in crate::types) fn install_specialization(&mut self, symbol: &str, scheme: &Type) {
        let live = self.live_scheme(scheme);
        if let Some(&i) = self.top.by_name.get(symbol) {
            self.top.items[i].scheme = Some((live.clone(), true));
        }
        let entity = self.env.entity(Namespace::Value, symbol);
        self.env.set_value(entity, live);
    }

    /// The span of the signature of this module's top-level value `name`.
    pub fn signature_span(&self, name: &str) -> Option<Span> {
        let i = *self.top.by_name.get(name)?;
        self.top.items[i].sig.map(|sig| self.span(sig))
    }

    /// The first runtime arrow along the result of a signature. A server
    /// function runs on its last arrow, independently of any callbacks.
    pub(in crate::types) fn signature_effect(&self, name: &str) -> Option<&Node> {
        let i = *self.top.by_name.get(name)?;
        let mut ty = self.top.items[i].sig?.nodes().find(|n| is_type(n.kind))?;
        while matches!(ty.kind, K::ParenType | K::ArrowType) {
            if let Some(annot) = ty.nodes().find(|n| n.kind == K::EffectAnnot) {
                return Some(annot);
            }
            ty = ty.nodes().last()?;
        }
        None
    }

    /// Checks the top-level value `entity` of this module before a use that
    /// stands above its declaration.
    pub(in crate::types) fn check_below(&mut self, entity: &Entity) {
        if entity.module == self.env.module
            && self.env.value(entity).is_none()
            && let Some(&i) = self.top.by_name.get(&entity.name)
            && self.top.items[i].state == State::Waiting
        {
            self.check_item(i);
        }
    }

    /// The type of a top-level value of this module at a use, along with its
    /// instantiated type arguments.
    pub(in crate::types) fn top_value_args(
        &mut self,
        name: &str,
        span: Span,
    ) -> (Type, Vec<(Kind, Type)>) {
        let entity = self.env.entity(Namespace::Value, name);
        let Some(&i) = self.top.by_name.get(name) else {
            let scheme = self.env.value(&entity).cloned();
            return scheme.map_or((Type::Error, Vec::new()), |s| {
                let live = self.live_scheme(&s);
                self.instantiate_args(&live, span)
            });
        };
        if let Some(current) = self.top.current {
            self.top.edges.push((current, i, span));
        }
        if let Some(rec) = self.top.items[i].rec {
            let scheme = self.env.value(&entity).cloned().unwrap_or(Type::Error);
            // in its own body a value goes through the regions of its signature
            let own = self.top.current == Some(i);
            let (ty, args) = if own {
                let skolems = &self.recs[rec].skolems.clone();
                let (ty, kept) = self.instantiate_args(&self.own_regions(&scheme, skolems), span);
                (ty, self.own_region_args(&scheme, skolems, kept))
            } else {
                self.instantiate_args(&scheme, span)
            };
            self.recs[rec].uses.push((ty.clone(), span, own));
            return (ty, args);
        }
        self.check_below(&entity);
        let scheme = self.env.value(&entity).cloned();
        scheme.map_or((Type::Error, Vec::new()), |s| {
            self.instantiate_args(&s, span)
        })
    }

    /// A top-level value whose type is still not fully known after the
    /// whole module is checked, e.g. a runtime result nothing pins down.
    pub(super) fn unknown_types(&mut self) {
        for i in 0..self.top.items.len() {
            if self.top.items[i].sig.is_some() {
                continue;
            }
            for name in self.top.items[i].names.clone() {
                let entity = self.env.entity(Namespace::Value, &name);
                let Some(ty) = self.env.value(&entity).map(|t| self.zonk(t)) else {
                    continue;
                };
                if ty.contains(&mut |t| matches!(t, Type::Meta(_))) {
                    let shown = self.show(&ty);
                    self.error(
                        codes::T013,
                        self.span(self.top.items[i].decl),
                        format!(
                            "the type of `{name}` is not fully known (`{shown}`) and cannot be generalized; give it a signature"
                        ),
                    );
                }
            }
        }
    }

    pub(super) fn missing_native_signature(&mut self, decl: &Node) {
        let name = let_parts(decl, self.text).name.unwrap_or_default();
        let end = decl
            .nodes()
            .find(|n| n.kind == K::VarPat)
            .map_or_else(|| decl.range().1, |v| v.range().1);
        self.error(
            codes::T004,
            Span::new(self.file, decl.range().0, end),
            format!("function `{name}` with `@native` overrides needs a signature right above it"),
        );
    }

    pub(super) fn paired_signature(&self, decls: &[&'a Node], i: usize) -> Option<&'a Node> {
        let decl = decls[i];
        super::prev_non_attr(decls, i)
            .filter(|s| s.kind == K::Signature && self.pairs(s, decl))
            .or_else(|| self.misplaced(decls, decl))
    }

    /// A signature of `decl` that is not right above it.
    pub(super) fn misplaced(&self, decls: &[&'a Node], decl: &Node) -> Option<&'a Node> {
        decls.iter().enumerate().find_map(|(i, s)| {
            let paired = next_non_attr(decls, i).is_some_and(|d| self.pairs(s, d));
            (s.kind == K::Signature && self.pairs(s, decl) && !paired).then_some(*s)
        })
    }

    /// A signature not followed by its definition; its type still describes
    /// the name for the rest of the module.
    pub(super) fn orphan_signature(&mut self, sig: &Node, decls: &[&Node]) {
        let name = signature_name(sig, self.text)
            .unwrap_or_default()
            .to_owned();
        let elsewhere = decls.iter().any(|d| {
            (d.kind == K::LetDecl && let_parts(d, self.text).name.as_deref() == Some(&name))
                || (d.kind == K::ForeignDecl && foreign_name(d, self.text) == Some(&name))
                || (d.kind == K::ForeignGroup
                    && foreign_group_entries(d).any(|e| foreign_name(e, self.text) == Some(&name)))
        });
        self.lone_signature(sig, elsewhere);
        if !elsewhere && let Some(ty) = sig.nodes().find(|n| is_type(n.kind)) {
            self.env.declare(Namespace::Value, &name);
            let (scheme, _) = self.signature(ty);
            let entity = self.env.entity(Namespace::Value, &name);
            self.env.set_value(entity, scheme);
        }
    }

    pub(super) fn collect_foreign_group(&mut self, group: &'a Node) {
        for entry in foreign_group_entries(group) {
            self.add_item(entry, Some(entry), None, Some(group));
        }
    }

    /// The rows each foreign function passes through and the arguments it
    /// borrows, which an interface checked without bodies carries too.
    pub(super) fn foreign_contracts(&mut self) {
        for i in 0..self.top.items.len() {
            let item = &self.top.items[i];
            if !matches!(item.decl.kind, K::ForeignDecl | K::ForeignEntry) {
                continue;
            }
            let (decl, group, scheme) = (item.decl, item.foreign_group, item.scheme.clone());
            let Some(((scheme, _), name)) = scheme.zip(item.names.first().cloned()) else {
                continue;
            };
            self.foreign_passes(&name, decl, group, &scheme);
            self.foreign_lends(&name, decl, group, &scheme);
            for (attr, _, _) in foreign_specializations(decl, self.text) {
                let Some(helper) = self.typing.specializations.get(&attr.range()).cloned() else {
                    continue;
                };
                let entity = self.env.entity(Namespace::Value, &helper);
                if let Some(scheme) = self.env.value(&entity).cloned() {
                    self.foreign_lends(&helper, decl, group, &scheme);
                }
            }
        }
    }
}
