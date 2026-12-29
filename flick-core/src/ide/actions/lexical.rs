//! Lexical-binding preservation checks shared by `extract`, `inline`, and
//! `qualify`/`unqualify` code actions.

use std::collections::HashSet;
use std::ptr;

use super::super::{Ide, locals, tree};
use crate::iface::{Entity, Namespace};
use crate::project::Analyzed;
use crate::resolve::declarations;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns;
use crate::types::OpClass;

/// Context for checking whether moving an expression captures free names.
struct CaptureCtx<'a> {
    ide: &'a Ide<'a>,
    m: &'a Analyzed,
    expr_range: (u32, u32),
    sites: &'a [u32],
    text: &'a str,
}

/// Parameters for checking whether a plugin `open M` block shadows a name.
struct OpenQuery<'a> {
    ide: &'a Ide<'a>,
    m: &'a Analyzed,
    text: &'a str,
    offset: u32,
    outer_range: Option<(u32, u32)>,
    namespace: Namespace,
    name: &'a str,
    allowed_entity: Option<&'a Entity>,
}

/// The enclosing control-handler `MatchArm` range if `offset` sits inside its
/// body (not its guard), where `resume` is lexically bound.
pub(super) fn control_resume_arm(m: &Analyzed, offset: u32) -> Option<(u32, u32)> {
    tree::path_to(&m.tree, offset)
        .windows(2)
        .rev()
        .find_map(|pair| {
            let (arm, body) = (pair[0], pair[1]);
            (arm.kind == K::MatchArm
                && body.kind == K::Block
                && arm.nodes().any(|pattern| {
                    m.typing
                        .handled
                        .get(&pattern.range())
                        .is_some_and(|(class, _, _)| *class == OpClass::Control)
                }))
            .then_some(arm.range())
        })
}

/// The innermost lexical value binding (local binder or control-handler
/// `resume`) for `name` at `offset`.
pub(super) fn value_binding_at(
    m: &Analyzed,
    offset: u32,
    name: &str,
    text: &str,
) -> Option<(u32, u32)> {
    let local = locals::in_scope_with(&m.tree, offset, text, &|range| {
        m.typing.recursive_lets.contains(&range)
    })
    .into_iter()
    .rev()
    .find(|(n, _)| n == name)
    .map(|(_, r)| r);
    if name == "resume"
        && let Some(arm) = control_resume_arm(m, offset)
        && local.is_none_or(|b| !contains(arm, b))
    {
        return Some(arm);
    }
    local
}

/// Whether moving `expr` from its current location to every offset in `sites`
/// would change the lexical resolution of any free value, constructor, type, or
/// module name referenced inside `expr`.
pub(super) fn captures_at_sites(
    ide: &Ide<'_>,
    m: &Analyzed,
    expr: &Node,
    sites: &[u32],
    text: &str,
) -> bool {
    let ctx = CaptureCtx {
        ide,
        m,
        expr_range: expr.range(),
        sites,
        text,
    };
    ctx.visit(expr)
}

impl CaptureCtx<'_> {
    fn visit(&self, node: &Node) -> bool {
        if self.node_captured(node) {
            return true;
        }
        node.nodes().any(|child| self.visit(child))
    }

    fn node_captured(&self, node: &Node) -> bool {
        match node.kind {
            K::NameExpr if !node.has_token(K::Dot) => self.bare_name_captured(node),
            K::NameExpr | K::NameType | K::ConPat if node.has_token(K::Dot) => {
                self.module_head_captured(node)
            }
            K::NameType => self.open_con_captured(node, Namespace::Type),
            K::ConPat => self.open_con_captured(node, Namespace::Constructor),
            K::ModulePath => self.module_head_captured(node),
            _ => false,
        }
    }

    fn bare_name_captured(&self, node: &Node) -> bool {
        let Some(tok) = node
            .child_tokens()
            .find(|t| matches!(t.kind, K::Ident | K::Con))
        else {
            return false;
        };
        let name = tok.text(self.text);
        if tok.kind == K::Con {
            return self.sites.iter().any(|&site| {
                open_shadows(
                    self.ide,
                    self.m,
                    site,
                    Some(self.expr_range),
                    Namespace::Constructor,
                    name,
                    None,
                ) || open_shadows(
                    self.ide,
                    self.m,
                    site,
                    Some(self.expr_range),
                    Namespace::Type,
                    name,
                    None,
                )
            });
        }
        let orig = value_binding_at(self.m, node.range().0, name, self.text);
        if orig.is_some_and(|r| contains(self.expr_range, r)) {
            return false;
        }
        self.sites.iter().any(|&site| {
            value_binding_at(self.m, site, name, self.text) != orig
                || (orig.is_none()
                    && open_shadows(
                        self.ide,
                        self.m,
                        site,
                        Some(self.expr_range),
                        Namespace::Value,
                        name,
                        None,
                    ))
        })
    }

    fn module_head_captured(&self, node: &Node) -> bool {
        let Some(head) = node.child_tokens().find(|t| t.kind == K::Con) else {
            return false;
        };
        let name = head.text(self.text);
        let orig = locals::module_binder(&self.m.tree, node.range().0, name, self.text);
        if orig.is_some_and(|r| contains(self.expr_range, r)) {
            return false;
        }
        self.sites
            .iter()
            .any(|&site| locals::module_binder(&self.m.tree, site, name, self.text) != orig)
    }

    fn open_con_captured(&self, node: &Node, namespace: Namespace) -> bool {
        let Some(tok) = node.child_tokens().find(|t| t.kind == K::Con) else {
            return false;
        };
        let name = tok.text(self.text);
        self.sites.iter().any(|&site| {
            open_shadows(
                self.ide,
                self.m,
                site,
                Some(self.expr_range),
                namespace,
                name,
                None,
            )
        })
    }
}

/// Every lowercase value name that a `let <name> = ...` inserted right before
/// `statement` in `block` must not shadow.
pub(super) fn taken_extract_names(
    ide: &Ide<'_>,
    m: &Analyzed,
    block: &Node,
    statement: &Node,
    start: u32,
    text: &str,
) -> HashSet<String> {
    let mut taken: HashSet<String> = locals::in_scope(&m.tree, start, text)
        .into_iter()
        .map(|(n, _)| n)
        .collect();
    if control_resume_arm(m, statement.range().0).is_some() {
        taken.insert("resume".to_owned());
    }
    for d in declarations(&m.tree, text, m.file)
        .into_iter()
        .chain(m.expansion.iter().flat_map(|e| e.declarations()))
    {
        if d.namespace == Namespace::Value {
            taken.insert(d.name);
        }
    }
    for (name, _) in &ide.in_scope(m).values {
        if !name.contains('.') {
            taken.insert(name.clone());
        }
    }
    collect_inherited_values(ide, m, &mut taken);
    let stmt_start = statement.range().0;
    for stmt in block.nodes().filter(|n| n.range().0 >= stmt_start) {
        collect_subtree_value_names(stmt, text, &mut taken);
    }
    taken
}

/// Picks `base`, then `base2`, `base3`, ... not present in `taken`.
pub(super) fn pick_fresh_name(base: &str, taken: &HashSet<String>) -> String {
    (1..=taken.len() + 1)
        .map(|i| {
            if i == 1 {
                base.to_owned()
            } else {
                format!("{base}{i}")
            }
        })
        .find(|candidate| !taken.contains(candidate))
        .expect("pigeonhole guarantees a fresh name")
}

/// Whether `offset` lies inside a plugin `open M` block (not already wrapping
/// `outer_range`) whose module exports a conflicting binding for `(namespace, name)`.
pub(super) fn open_shadows(
    ide: &Ide<'_>,
    m: &Analyzed,
    offset: u32,
    outer_range: Option<(u32, u32)>,
    namespace: Namespace,
    name: &str,
    allowed_entity: Option<&Entity>,
) -> bool {
    let (root, text) = m
        .expansion
        .as_ref()
        .map_or((&*m.tree, ide.text(m.file)), |e| (&e.tree, e.text.as_str()));
    let query = OpenQuery {
        ide,
        m,
        text,
        offset,
        outer_range,
        namespace,
        name,
        allowed_entity,
    };
    query.walk(root, false)
}

impl OpenQuery<'_> {
    fn walk(&self, node: &Node, shadowed: bool) -> bool {
        let range = node.range();
        if range.0 <= self.offset
            && self.offset <= range.1
            && shadowed
            && node.nodes().next().is_none()
        {
            return true;
        }
        let body = (node.kind == K::OpenExpr)
            .then(|| node.nodes().filter(|n| n.kind != K::NameType).last())
            .flatten();
        let enters_shadow = body.is_some_and(|b| {
            if self
                .outer_range
                .is_some_and(|outer| contains(b.range(), outer))
            {
                return false;
            }
            let module = node
                .child_tokens()
                .filter(|t| t.kind == K::Con)
                .map(|t| t.text(self.text))
                .collect::<Vec<_>>()
                .join(".");
            self.ide
                .opening_interface(self.m, &module)
                .is_none_or(|iface| {
                    iface
                        .find(self.namespace, self.name)
                        .is_some_and(|e| self.allowed_entity != Some(&e.entity))
                })
        });
        node.nodes().any(|child| {
            let child_shadowed =
                shadowed || (enters_shadow && body.is_some_and(|b| ptr::eq(b, child)));
            self.walk(child, child_shadowed)
        })
    }
}

fn collect_inherited_values(ide: &Ide<'_>, m: &Analyzed, out: &mut HashSet<String>) {
    for parent in ide.analysis.modules.iter().filter(|p| {
        p.file == m.file
            && m.name.starts_with(&format!("{}.", p.name))
            && p.tree.range().0 <= m.tree.range().0
            && m.tree.range().1 <= p.tree.range().1
    }) {
        let parent_text = ide.text(parent.file);
        for d in declarations(&parent.tree, parent_text, parent.file)
            .into_iter()
            .chain(parent.expansion.iter().flat_map(|e| e.declarations()))
        {
            if d.namespace == Namespace::Value && d.span.start < m.tree.range().0 {
                out.insert(d.name);
            }
        }
        for (name, _) in &ide.in_scope(parent).values {
            if !name.contains('.') {
                out.insert(name.clone());
            }
        }
    }
}

fn collect_subtree_value_names(node: &Node, text: &str, out: &mut HashSet<String>) {
    if node.kind == K::NameExpr
        && !node.has_token(K::Dot)
        && let Some(tok) = node.child_tokens().find(|t| t.kind == K::Ident)
    {
        out.insert(tok.text(text).to_owned());
    }
    if let Some(tok) = patterns::binder(node) {
        out.insert(tok.text(text).to_owned());
    }
    if node.kind == K::ScopeExpr
        && let Some(tok) = node.child_tokens().find(|t| t.kind == K::Ident)
    {
        out.insert(tok.text(text).to_owned());
    }
    if node.kind == K::UnpackExpr
        && let Some(tok) = node
            .child_tokens()
            .skip_while(|t| t.kind != K::Comma)
            .find(|t| t.kind == K::Ident)
    {
        out.insert(tok.text(text).to_owned());
    }
    for child in node.nodes() {
        collect_subtree_value_names(child, text, out);
    }
}

fn contains(outer: (u32, u32), inner: (u32, u32)) -> bool {
    outer.0 <= inner.0 && inner.1 <= outer.1
}
