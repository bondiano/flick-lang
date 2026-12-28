//! Semantic tokens, which say what each name is, and folding ranges.

use super::{Ide, hints::strip, tree};
use crate::iface::{Decl, Namespace};
use crate::plugin::blocks_under;
use crate::resolve::declarations;
use crate::sort::sort_unstable_dyn;
use crate::source::FileId;
use crate::syntax::cst::{Node, foreign_group_entries, foreign_group_mode, foreign_words};
use crate::syntax::kind::{FOREIGN_MODES, SyntaxKind as K};
use crate::syntax::patterns;
use crate::types::{Ref, Type};
use flick_plugin::HighlightKind;

/// The token types, in the order of the legend the server announces.
pub const TOKEN_TYPES: [&str; 11] = [
    "namespace",
    "type",
    "enumMember",
    "function",
    "variable",
    "method",
    "parameter",
    "keyword",
    "macro",
    "property",
    "operator",
];

const NAMESPACE: u32 = 0;
const TYPE: u32 = 1;
const CONSTRUCTOR: u32 = 2;
pub(super) const FUNCTION: u32 = 3;
const VARIABLE: u32 = 4;
const METHOD: u32 = 5;
pub(super) const PARAMETER: u32 = 6;
/// A word that is a keyword only where it stands.
pub(super) const KEYWORD: u32 = 7;
/// The head of a plugin's blocks.
const MACRO: u32 = 8;
/// A field label, of a record type or where a field is read or given.
const PROPERTY: u32 = 9;
/// The `.?` of an optional step.
const OPERATOR: u32 = 10;

/// Nodes worth folding when they span several lines.
const FOLDED: [K; 22] = [
    K::LetDecl,
    K::ProofDecl,
    K::LawDecl,
    K::TypeDecl,
    K::ServiceDecl,
    K::ClassDecl,
    K::InstanceDecl,
    K::ForeignPreamble,
    K::MatchExpr,
    K::ClauseFunExpr,
    K::CatchExpr,
    K::RecordExpr,
    K::ProjectionExpr,
    K::RecordType,
    K::ListExpr,
    K::TaskExpr,
    K::ResultExpr,
    K::DoExpr,
    K::DeferStmt,
    K::PluginExpr,
    K::PluginDecl,
    K::RecGroup,
];

impl Ide<'_> {
    /// `(start, end, type)` of each name of `file` the checker resolved, by
    /// [`TOKEN_TYPES`], in source order.
    pub fn semantic_tokens(&self, file: FileId) -> Vec<(u32, u32, u32)> {
        let Some(m) = self.module(file) else {
            return Vec::new();
        };
        let text = self.text(file);
        let mut out = Vec::new();
        let nodes = tree::by_range(&m.tree);
        for (range, r) in &m.typing.names {
            let Some(&node) = nodes.get(range) else {
                continue;
            };
            qualifiers(node, &mut out);
            let Some(token) = tree::last_name(node) else {
                continue;
            };
            let kind = match r {
                Ref::Value { .. } if is_function(m.typing.types.get(range)) => FUNCTION,
                Ref::Local | Ref::Value { .. } | Ref::PackedField { .. } => VARIABLE,
                Ref::Method { .. } | Ref::Operation { .. } => METHOD,
                Ref::Constructor(_) => CONSTRUCTOR,
                Ref::ServiceTag(_) => TYPE,
            };
            out.push((token.start, token.end, kind));
        }
        for range in m.typing.type_names.keys() {
            if let Some(&node) = nodes.get(range) {
                qualifiers(node, &mut out);
                if let Some(token) = tree::last_name(node) {
                    out.push((token.start, token.end, TYPE));
                }
            }
        }
        for d in declarations(&m.tree, text, file) {
            let kind = match (d.namespace, d.decl) {
                (_, Decl::Constructor | Decl::KindMember) => CONSTRUCTOR,
                (_, Decl::Method) => METHOD,
                (Namespace::Type, _) => TYPE,
                _ => FUNCTION,
            };
            out.push((d.span.start, d.span.end, kind));
        }
        binders(&m.tree, &mut out);
        placeholders(&m.tree, &mut out);
        // a label that also binds a name, `{ name }`, is that binder
        let own = text.len();
        out.extend(
            (m.typing.fields.keys())
                .filter(|r| r.1 as usize <= own)
                .map(|&(start, end)| (start, end, PROPERTY)),
        );
        written_labels(&m.tree, &mut out);
        optional_marks(&m.tree, &mut out);
        for b in &m.editing {
            let len = u32::try_from(b.block.text.len()).unwrap_or(u32::MAX);
            let found = (b.plugin.highlight(&b.block, &b.state))
                .unwrap_or_else(|why| super::plugins::failed(b.plugin.id(), "highlight", &why));
            for h in found {
                // a plugin's span outside its block is none
                if h.span.start <= h.span.end && h.span.end <= len {
                    let kind = match h.kind {
                        HighlightKind::Keyword => KEYWORD,
                        HighlightKind::Parameter => PARAMETER,
                    };
                    out.push((b.start + h.span.start, b.start + h.span.end, kind));
                }
            }
        }
        foreign_modes(&m.tree, text, &mut out);
        contextual_keywords(&m.tree, &mut out);
        heads(&m.tree, &mut out);
        // of tokens at one place the head of a plugin's blocks wins
        sort_unstable_dyn(&mut out, &mut |&(s1, e1, k1), &(s2, e2, k2)| {
            (s1, k1 != MACRO, e1, k1).cmp(&(s2, k2 != MACRO, e2, k2))
        });
        out.dedup_by_key(|t| t.0);
        out
    }

    /// Byte ranges of the declarations and blocks of `file` that span
    /// several lines, and of its run of imports.
    pub fn folding_ranges(&self, file: FileId) -> Vec<(u32, u32)> {
        let Some(m) = self.module(file) else {
            return Vec::new();
        };
        let text = self.text(file);
        let mut out = Vec::new();
        let imports: Vec<(u32, u32)> = m
            .tree
            .nodes()
            .filter(|n| n.kind == K::ImportDecl)
            .map(Node::range)
            .collect();
        if let (Some(first), Some(last)) = (imports.first(), imports.last()) {
            out.push((first.0, last.1));
        }
        fold(&m.tree, &mut out);
        out.retain(|(s, e)| text[*s as usize..*e as usize].contains('\n'));
        sort_unstable_dyn(&mut out, &mut |a, b| a.cmp(b));
        out.dedup();
        out
    }
}

fn is_function(ty: Option<&Type>) -> bool {
    ty.is_some_and(|ty| matches!(strip(ty), Type::Fun { .. }))
}

/// The module path before a qualified name: `List` of `List.map`.
fn qualifiers(node: &Node, out: &mut Vec<(u32, u32, u32)>) {
    let names: Vec<_> = node
        .child_tokens()
        .filter(|t| matches!(t.kind, K::Con | K::Ident))
        .collect();
    if let [first, .., before_last, _] = names[..] {
        out.push((first.start, before_last.end, NAMESPACE));
    } else if let [only, _] = names[..] {
        out.push((only.start, only.end, NAMESPACE));
    }
}

/// Names that patterns bind.
fn binders(node: &Node, out: &mut Vec<(u32, u32, u32)>) {
    for child in node.nodes() {
        if let Some(t) = patterns::binder(child) {
            out.push((t.start, t.end, PARAMETER));
        }
        binders(child, out);
    }
}

/// Each placeholder and `_` of an expression, a parameter of its owner, and
/// the operator of each operator section.
fn placeholders(node: &Node, out: &mut Vec<(u32, u32, u32)>) {
    for child in node.nodes() {
        if matches!(child.kind, K::PlaceholderExpr | K::HoleExpr) {
            let (start, end) = child.range();
            out.push((start, end, PARAMETER));
        }
        // the operator a section turns into a function
        if child.kind == K::OperatorSection
            && let Some(op) = child.child_tokens().find(|t| t.kind.is_section_op())
        {
            out.push((op.start, op.end, OPERATOR));
        }
        placeholders(child, out);
    }
}

/// The `.?` of each optional step, from its dot to its `?`.
fn optional_marks(node: &Node, out: &mut Vec<(u32, u32, u32)>) {
    for child in node.nodes() {
        if matches!(child.kind, K::FieldExpr | K::AccessorStep)
            && let Some(mark) = child.child_tokens().find(|t| t.kind == K::Question)
            && let Some(dot) = child.child_tokens().find(|t| t.kind == K::Dot)
        {
            out.push((dot.start, mark.end, OPERATOR));
        }
        optional_marks(child, out);
    }
}

/// The labels of the fields record types write, and the parameter names of
/// `(name : T) -> R` arrows.
fn written_labels(node: &Node, out: &mut Vec<(u32, u32, u32)>) {
    for child in node.nodes() {
        if child.kind == K::RecordTypeField
            && let Some(t) = child.child_tokens().find(|t| t.kind == K::Ident)
        {
            out.push((t.start, t.end, PROPERTY));
        } else if child.kind == K::NamedParamType
            && let Some(t) = child.child_tokens().find(|t| t.kind == K::Ident)
        {
            out.push((t.start, t.end, PARAMETER));
        }
        written_labels(child, out);
    }
}

/// `pure` of `foreign pure f from …`, `global`/`inline` of `from global`/`from inline`,
/// and `inline` of `foreign module inline`.
fn foreign_modes(tree: &Node, text: &str, out: &mut Vec<(u32, u32, u32)>) {
    for decl in tree.nodes() {
        if decl.kind == K::ForeignDecl {
            let names: Vec<_> = decl.child_tokens().filter(|t| t.kind == K::Ident).collect();
            if let [mode, _, ..] = names[..]
                && FOREIGN_MODES.contains(&mode.text(text))
            {
                out.push((mode.start, mode.end, KEYWORD));
            }
            let source_kw = decl
                .nodes()
                .filter(|n| n.kind == K::ForeignSource)
                .flat_map(Node::child_tokens)
                .find(|t| t.kind == K::Ident && matches!(t.text(text), "global" | "inline"));
            if let Some(t) = source_kw {
                out.push((t.start, t.end, KEYWORD));
            }
        } else if decl.kind == K::ForeignGroup {
            if let Some(mode) = foreign_group_mode(decl)
                && FOREIGN_MODES.contains(&mode.text(text))
            {
                out.push((mode.start, mode.end, KEYWORD));
            }
            let source_kw = decl
                .nodes()
                .filter(|n| n.kind == K::ForeignSource)
                .flat_map(Node::child_tokens)
                .find(|t| t.kind == K::Ident && matches!(t.text(text), "global" | "inline"));
            if let Some(t) = source_kw {
                out.push((t.start, t.end, KEYWORD));
            }
            for entry in foreign_group_entries(decl) {
                if let Some(mode) = foreign_words(entry).0
                    && FOREIGN_MODES.contains(&mode.text(text))
                {
                    out.push((mode.start, mode.end, KEYWORD));
                }
                for item in entry
                    .nodes()
                    .filter(|n| n.kind == K::ForeignMeta)
                    .flat_map(Node::nodes)
                {
                    if let Some(word) = item.child_tokens().find(|t| t.kind == K::Ident)
                        && word.text(text) == "no"
                    {
                        out.push((word.start, word.end, KEYWORD));
                    }
                }
            }
        } else if decl.kind == K::ForeignPreamble {
            let inline = decl
                .child_tokens()
                .find(|t| t.kind == K::Ident && t.text(text) == "inline");
            if let Some(t) = inline {
                out.push((t.start, t.end, KEYWORD));
            }
        } else if decl.kind == K::LetDecl {
            native_override_tokens(decl, text, out);
        } else if decl.kind == K::RecGroup {
            for member in decl
                .nodes()
                .filter(|n| n.kind == K::Members)
                .flat_map(Node::nodes)
            {
                if member.kind == K::LetDecl {
                    native_override_tokens(member, text, out);
                }
            }
        }
    }
}

fn native_override_tokens(decl: &Node, text: &str, out: &mut Vec<(u32, u32, u32)>) {
    for ov in decl.nodes().filter(|n| n.kind == K::NativeOverride) {
        if let Some(native_kw) = ov.child_tokens().find(|t| t.kind == K::Ident) {
            out.push((native_kw.start, native_kw.end, KEYWORD));
        }
        let source_kw = ov
            .nodes()
            .filter(|n| n.kind == K::ForeignSource)
            .flat_map(Node::child_tokens)
            .find(|t| t.kind == K::Ident && matches!(t.text(text), "global" | "inline"));
        if let Some(t) = source_kw {
            out.push((t.start, t.end, KEYWORD));
        }
    }
}

/// Contextual keywords.
fn contextual_keywords(node: &Node, out: &mut Vec<(u32, u32, u32)>) {
    for t in node.child_tokens() {
        if matches!(
            t.kind,
            K::CatchKw
                | K::AndKw
                | K::AtomicKw
                | K::LinearKw
                | K::AffineKw
                | K::PluginKw
                | K::EffectKw
                | K::TailKw
                | K::AbortKw
                | K::ControlKw
                | K::ReturnKw
                | K::ProofKw
                | K::LawKw
                | K::RequireKw
                | K::EnsureKw
                | K::ViaKw
                | K::DeferKw
                | K::ErrdeferKw
                | K::ResultKw
                | K::UseKw
        ) {
            out.push((t.start, t.end, KEYWORD));
        }
    }
    for child in node.nodes() {
        contextual_keywords(child, out);
    }
}

/// The head of each plugin block, and each head an import exposes.
fn heads(tree: &Node, out: &mut Vec<(u32, u32, u32)>) {
    let mut blocks = Vec::new();
    blocks_under(tree, &mut blocks);
    let mut exposed = Vec::new();
    for decl in tree.nodes().filter(|n| n.kind == K::ImportDecl) {
        for exp in decl.nodes().filter(|n| n.kind == K::Exposing) {
            exposed.extend(exp.nodes().filter(|item| item.has_token(K::PluginKw)));
        }
        for group in decl.nodes().filter(|n| n.kind == K::ImportGroup) {
            for item in group.nodes().filter(|n| n.kind == K::ImportItem) {
                for exp in item.nodes().filter(|n| n.kind == K::Exposing) {
                    exposed.extend(exp.nodes().filter(|i| i.has_token(K::PluginKw)));
                }
            }
        }
    }
    for node in blocks.into_iter().chain(exposed) {
        if let Some(head) = node.child_tokens().find(|t| t.kind == K::Ident) {
            out.push((head.start, head.end, MACRO));
        }
    }
}

fn fold(node: &Node, out: &mut Vec<(u32, u32)>) {
    for child in node.nodes() {
        if FOLDED.contains(&child.kind) {
            out.push(child.range());
        }
        fold(child, out);
    }
}
