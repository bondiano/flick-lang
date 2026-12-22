//! Match on a block's result or spell out a final wildcard using the
//! constructors still available at that point.

use std::collections::HashSet;
use std::fmt::Write;

use super::super::{Ide, expect::type_of, tree};
use super::orelse::has_error;
use super::{Action, edit, indent_at, to_u32};
use crate::iface::Namespace;
use crate::project::Analyzed;
use crate::resolve::module_syntax;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::{self, Lang};
use crate::types::{Form, Ref, Type, Typing, is_indexed};

impl Ide<'_> {
    pub(super) fn match_on(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        // Use the entire result, even when the cursor is on the callee.
        let block = path.iter().rposition(|n| n.kind == K::Block)?;
        let node = *path.get(block + 1)?;
        if path[block].nodes().last()?.range() != node.range() || has_error(node) {
            return None;
        }
        match node.kind {
            K::NameExpr if matches!(m.typing.names.get(&node.range()), Some(Ref::Local)) => {}
            K::AppExpr | K::FieldExpr | K::IndexExpr | K::ParenExpr | K::BinExpr => {}
            _ => return None,
        }
        let ty = type_of(m, node)?;
        let patterns = self.variant_patterns(m, ty, &HashSet::new())?;
        let (start, end) = node.range();
        let indent = indent_at(text, start);
        let subject = &text[start as usize..end as usize];
        let (title, mut replacement) = if subject.contains('\n') {
            (
                "pattern match on result".to_owned(),
                format!("match ({subject}) with"),
            )
        } else {
            (
                format!("pattern match on `{subject}`"),
                format!("match {subject} with"),
            )
        };
        for pattern in patterns {
            let _ = write!(replacement, "\n{indent}  | {pattern} -> todo");
        }
        self.checked_pattern_action(file, (start, end), title, replacement)
    }

    pub(super) fn expand_wildcard(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let path = tree::path_to(&m.tree, offset);
        let [.., matched, arm, wildcard] = path[..] else {
            return None;
        };
        if matched.kind != K::MatchExpr
            || arm.kind != K::MatchArm
            || wildcard.kind != K::WildcardPat
            || has_error(matched)
            || self.has_error_in(file, matched.range())
        {
            return None;
        }
        let mut children = matched.nodes();
        let subject = children.next()?;
        let ty = type_of(m, subject)?;
        let mut covered = HashSet::new();
        for row in children {
            if row.kind != K::MatchArm || row.nodes().any(|n| n.kind == K::Guard) {
                return None;
            }
            if row.range() == arm.range() {
                break;
            }
            covered_variants(&m.typing, row.nodes().next()?, &mut covered)?;
        }
        if matched.nodes().last()?.range() != arm.range() {
            return None;
        }
        // Replace just the token: body, comments and evaluation count stay intact.
        let patterns = self.variant_patterns(m, ty, &covered)?;
        self.checked_pattern_action(
            file,
            wildcard.range(),
            "expand wildcard pattern".to_owned(),
            patterns.join(" | "),
        )
    }

    fn variant_patterns(
        &self,
        m: &Analyzed,
        ty: &Type,
        covered: &HashSet<String>,
    ) -> Option<Vec<String>> {
        let Type::Con { module, name } = ty.spine().0 else {
            return None;
        };
        let interface = self.interface(module)?;
        let definition = interface.find(Namespace::Type, name)?.definition.as_ref()?;
        let Form::Adt { constructors, .. } = &definition.form else {
            return None;
        };
        let text = self.text(m.file);
        let qualifier = if lang::is(Lang::Option, module, name) {
            self.option_constructor_prefix(m, text, m.file)?.to_owned()
        } else if *module == m.name || module == lang::prelude() {
            String::new()
        } else {
            let syntax = module_syntax(&m.tree, text, m.file);
            let import = syntax.imports.iter().find(|i| i.module == *module);
            format!("{}.", import.map_or(module.as_str(), |i| i.qualifier()))
        };
        let mut patterns = Vec::new();
        let mut visible = 0;
        for member in interface
            .members(name)
            .filter(|e| e.entity.namespace == Namespace::Constructor)
        {
            let scheme = member.scheme.as_ref()?;
            if member.entity.module != *module || is_indexed(scheme, module, name) {
                return None;
            }
            visible += 1;
            if !covered.contains(&member.entity.name) {
                let wild = " _".repeat(arity(scheme));
                patterns.push(format!("{qualifier}{}{wild}", member.entity.name));
            }
        }
        (visible == constructors.len() && !patterns.is_empty()).then_some(patterns)
    }

    fn checked_pattern_action(
        &self,
        file: FileId,
        (start, end): (u32, u32),
        title: String,
        replacement: String,
    ) -> Option<Action> {
        let mut candidate = self.text(file).to_owned();
        candidate.replace_range(start as usize..end as usize, &replacement);
        let range = (start, start + to_u32(replacement.len()));
        self.candidate_checks(file, &candidate, Some(range))
            .then(|| Action {
                title,
                kind: "refactor.rewrite",
                edits: vec![edit(file, start, end, replacement)],
            })
    }
}

/// A constructor with only bindings and discards covers its whole variant.
/// Leave partial payloads to the checker rather than guessing their complement.
fn covered_variants(typing: &Typing, pat: &Node, covered: &mut HashSet<String>) -> Option<()> {
    match pat.kind {
        K::OrPat | K::ParenPat => {
            for part in pat.nodes() {
                covered_variants(typing, part, covered)?;
            }
        }
        K::ConPat
            if pat
                .nodes()
                .all(|arg| matches!(arg.kind, K::VarPat | K::WildcardPat)) =>
        {
            let Ref::Constructor(ctor) = typing.names.get(&pat.range())? else {
                return None;
            };
            covered.insert(ctor.name.clone());
        }
        _ => return None,
    }
    Some(())
}

/// The number of fields of a constructor, by the arrows of its type.
fn arity(t: &Type) -> usize {
    match t {
        Type::Forall { body, .. } => arity(body),
        Type::Fun { result, .. } => 1 + arity(result),
        _ => 0,
    }
}

#[cfg(test)]
mod tests;
