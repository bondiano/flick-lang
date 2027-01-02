//! A known constructor restricts the first coverage column. Its fields
//! remain wildcards, including when a literal was used to construct it.

use super::{Checker, Ctor, Entity, Form, Namespace, Pat, Type};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::bindings::{LetParts, let_parts};
use crate::types::mutation::Binding;
use crate::types::typing::Ref;
use crate::types::{has_hole, is_indexed};

impl Pat {
    /// An alternative learns only what all its choices establish.
    fn variant(&self) -> Option<Pat> {
        match self {
            Pat::Ctor(c @ Ctor::Variant { .. }, args) => {
                Some(Pat::Ctor(c.clone(), vec![Pat::Wild; args.len()]))
            }
            Pat::Or(parts) => {
                let first = parts.first()?.variant()?;
                parts
                    .iter()
                    .skip(1)
                    .all(|p| p.variant().as_ref() == Some(&first))
                    .then_some(first)
            }
            _ => None,
        }
    }
}

impl Checker<'_> {
    pub(in crate::types) fn remember_let_variant(&mut self, parts: &LetParts, at: u32) {
        if !parts.rec
            && !parts.is_function()
            && let Some(value) = parts.body
            && let Some(local) = self.cx.locals.last()
            && let Some(known) = self.variant_domain(value, &local.ty)
        {
            self.cx.variants.insert(at, known);
        }
    }

    /// Refine the original binding only while the matching branch is active.
    pub(in crate::types) fn enter_variant(
        &mut self,
        child: &Node,
        pat: &Pat,
        subject: Option<u32>,
    ) -> Option<(u32, Option<Pat>)> {
        let known = pat.variant()?;
        self.remember_variant_alias(child, &known);
        let at = subject?;
        Some((at, self.cx.variants.insert(at, known)))
    }

    pub(in crate::types) fn leave_variant(&mut self, saved: Option<(u32, Option<Pat>)>) {
        if let Some((at, previous)) = saved {
            if let Some(previous) = previous {
                self.cx.variants.insert(at, previous);
            } else {
                self.cx.variants.remove(&at);
            }
        }
    }

    pub(in crate::types) fn remember_pattern_alias(&mut self, node: &Node, pat: &Pat) {
        if let Some(known) = pat.variant() {
            self.remember_variant_alias(node, &known);
        }
    }

    /// Record aliases of the whole pattern only. The same name can be
    /// bound to different constructors in separate alternatives.
    fn remember_variant_alias(&mut self, mut node: &Node, known: &Pat) {
        while matches!(node.kind, K::ParenPat | K::AsPat) {
            let mut children = node.nodes();
            let Some(inner) = children.next() else { break };
            if node.kind == K::AsPat
                && let Some(alias) = children.next()
            {
                self.cx.variants.insert(alias.range().0, known.clone());
            }
            node = inner;
        }
    }

    /// A let initializer is always a block, even for a single name. Only
    /// transparent wrappers preserve the identity of the subject, so the
    /// search ends at a block with statements.
    fn variant_source<'n>(&self, mut node: &'n Node) -> Option<&'n Node> {
        loop {
            if self.typing.coercions.contains_key(&node.range()) {
                return None;
            }
            if !matches!(node.kind, K::Block | K::ParenExpr) {
                return Some(node);
            }
            let block = node;
            let mut children = block.nodes();
            node = children.next()?;
            if children.next().is_some() {
                return Some(block);
            }
        }
    }

    pub(in crate::types) fn variant_local(&self, node: &Node) -> Option<u32> {
        let node = self.variant_source(node)?;
        let local = &self.cx.locals[self.direct_local_target(node)?];
        match local.binding {
            Binding::Mut | Binding::Lazy | Binding::LazyMut | Binding::Erased => None,
            _ => local.at,
        }
    }

    /// Use the resolved binder, even if a later `let` shadows it. Calls
    /// through a function value and partial constructors give no evidence.
    fn variant_of(&self, node: &Node) -> Option<Pat> {
        let node = self.variant_source(node)?;
        let mut children = node.nodes();
        let (head, arity) = match node.kind {
            K::IfExpr => {
                let yes = self.variant_of(children.nth(1)?)?;
                return (self.variant_of(children.next()?)? == yes).then_some(yes);
            }
            K::MatchExpr => {
                let mut results = children
                    .filter(|a| a.kind == K::MatchArm)
                    .map(|a| self.variant_of(a.nodes().last()?));
                let first = results.next()??;
                return results.all(|r| r.as_ref() == Some(&first)).then_some(first);
            }
            K::Block => {
                let statements: Vec<&Node> = children.collect();
                let (last, before) = statements.split_last()?;
                let known = self.variant_of(last)?;
                // a `let` that may miss is a match, with a second arm
                let keeps = |statement: &&Node| {
                    let parts = let_parts(statement, self.text);
                    let other = parts.fallback.and_then(|f| self.variant_of(f));
                    !parts.assert && (parts.fallback.is_none() || other.as_ref() == Some(&known))
                };
                let mut lets = before.iter().filter(|s| s.kind == K::LetDecl);
                return lets.all(keeps).then_some(known);
            }
            K::NameExpr => {
                if let Some((at, _)) = self.typing.binders.get(&node.range()) {
                    return self.cx.variants.get(at).cloned();
                }
                (node, 0)
            }
            K::AppExpr if !has_hole(node) => (children.next()?, children.count()),
            _ => return None,
        };
        let Ref::Constructor(c) = self.typing.names.get(&head.range())? else {
            return None;
        };
        if arity != c.arity || c.dicts != 0 {
            return None;
        }
        let ctor = Ctor::Variant {
            module: c.module.clone(),
            ty: c.ty.clone(),
            name: c.name.clone(),
        };
        Some(Pat::Ctor(ctor, vec![Pat::Wild; arity]))
    }

    /// Do not carry a constructor through a coercion to another type or
    /// use it to discharge the distinct obligations of a GADT or error row.
    pub(in crate::types) fn variant_domain(&self, value: &Node, subject: &Type) -> Option<Pat> {
        let pattern = self.variant_of(value)?;
        let Pat::Ctor(Ctor::Variant { module, ty, name }, _) = &pattern else {
            return None;
        };
        let subject = match subject {
            Type::Forall { body, .. } => body.as_ref(),
            _ => subject,
        };
        let resolved = self.whnf(subject);
        if !matches!(resolved.spine().0, Type::Con {module: m, name: n} if m == module && n == ty)
            || !matches!(&self.env.type_def(module, ty)?.form, Form::Adt { constructors, .. } if constructors.len() > 1)
        {
            return None;
        }
        let entity = Entity {
            module: module.clone(),
            namespace: Namespace::Constructor,
            name: name.clone(),
        };
        (!is_indexed(self.env.value(&entity)?, module, ty)).then_some(pattern)
    }
}
