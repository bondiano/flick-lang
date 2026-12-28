//! Extraction of top-level REPL inline modules (`module Name exposing (...) = ...`)
//! into real synthetic `Repl.P<n>.<Name>` module files so they persist across
//! phrases, keep non-exposed members private, expand plugins, and map spans
//! directly back to `<repl:N>`.

use std::path::PathBuf;

use super::Session;
use super::check::PhraseOwn;
use super::render::{Layout, Space};
use crate::source::FileId;
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse_repl_phrase;

/// One inline module extracted from a REPL declaration phrase into its own
/// synthetic module file `Repl.P<n>.<local>`.
pub(super) struct ExtractedInline {
    pub(super) module: String,
    pub(super) local: String,
    pub(super) path: PathBuf,
    pub(super) layout: Layout,
}

impl Session {
    /// Extracts leading top-level non-parameterized `module Name ... = ...`
    /// declarations from `input`, returning the extracted child module layouts
    /// and the main phrase `Layout` that imports them under their local names.
    pub(super) fn extract_inline_modules(
        &self,
        phrase_module: &str,
        head: &str,
        input: &str,
        file: FileId,
    ) -> Option<(Layout, Vec<ExtractedInline>)> {
        let parsed = parse_repl_phrase(input, file);
        let mut import_ranges: Vec<(usize, usize)> = Vec::new();
        let mut import_children: Vec<Element> = Vec::new();
        let mut inline_nodes: Vec<&Node> = Vec::new();

        for node in parsed.tree.nodes() {
            match node.kind {
                K::ImportDecl if inline_nodes.is_empty() => {
                    let (s, e) = node.range();
                    import_ranges.push((s as usize, e as usize));
                    import_children.push(Element::Node(node.clone()));
                }
                K::InlineModuleDecl => {
                    if !node.nodes().any(|c| c.kind == K::ModuleParamGroup) {
                        inline_nodes.push(node);
                    }
                }
                _ => {
                    if inline_nodes.is_empty() {
                        return None;
                    }
                    break;
                }
            }
        }

        if inline_nodes.is_empty() {
            return None;
        }

        let mut extracted: Vec<ExtractedInline> = Vec::with_capacity(inline_nodes.len());
        let mut extracted_ranges: Vec<(usize, usize)> = Vec::with_capacity(inline_nodes.len());

        for node in inline_nodes {
            let Some(item) = self.build_extracted_inline(
                phrase_module,
                input,
                file,
                node,
                &import_ranges,
                &import_children,
                &extracted,
            ) else {
                continue;
            };
            let (s, e) = node.range();
            extracted_ranges.push((s as usize, e as usize));
            extracted.push(item);
        }

        if extracted.is_empty() {
            return None;
        }

        let mut main_layout = Layout::default();
        main_layout.generated(head);
        for child in &extracted {
            push_alias_import(&mut main_layout, &child.module, &child.local);
        }

        let mut cursor = 0usize;
        for (start, end) in extracted_ranges {
            if start > cursor {
                main_layout.input(&input[cursor..start], u32::try_from(cursor).unwrap_or(0));
            }
            cursor = end;
        }
        if cursor < input.len() {
            main_layout.input(&input[cursor..], u32::try_from(cursor).unwrap_or(0));
        }
        main_layout.generated("\n");

        Some((main_layout, extracted))
    }

    #[expect(clippy::too_many_arguments, reason = "inline module extraction inputs")]
    fn build_extracted_inline(
        &self,
        phrase_module: &str,
        input: &str,
        file: FileId,
        decl: &Node,
        same_phrase_import_ranges: &[(usize, usize)],
        same_phrase_import_nodes: &[Element],
        earlier_extracted: &[ExtractedInline],
    ) -> Option<ExtractedInline> {
        let mod_path = decl.nodes().find(|n| n.kind == K::ModulePath)?;
        let local = mod_path.text(input).trim().to_owned();
        if local.is_empty() || local.contains('.') {
            return None;
        }
        let eq = decl.child_tokens().find(|t| t.kind == K::Eq)?;
        let (_, path_end) = mod_path.range();
        let (_, decl_end) = decl.range();
        let eq_start = eq.start as usize;
        let eq_end = eq.end as usize;
        let path_end_usize = path_end as usize;
        if path_end_usize > eq_start || eq_end > decl_end as usize {
            return None;
        }

        let mut child_module = String::with_capacity(phrase_module.len() + 1 + local.len());
        child_module.push_str(phrase_module);
        child_module.push('.');
        child_module.push_str(&local);
        let child_path = self.repl_module_path(&child_module);

        // Reuse `phrase_own` on same-phrase imports + inline module members so
        // session imports skip any shadowed or locally re-imported names.
        let mut synthetic_children = same_phrase_import_nodes.to_vec();
        if let Some(members) = decl.nodes().find(|n| n.kind == K::Members) {
            synthetic_children.extend(members.children.iter().cloned());
        }
        let members_tree = Node {
            kind: K::SourceFile,
            children: synthetic_children,
        };
        let PhraseOwn {
            imports: child_imports,
            mut own,
            ..
        } = self.phrase_own(&members_tree, input, file, false);
        for prev in earlier_extracted {
            own.insert((Space::Module, prev.local.clone()));
        }

        let mut layout = Layout::default();
        layout.generated("module ");
        layout.generated(&child_module);
        let trimmed_tail = input[path_end_usize..eq_start].trim_end();
        if !trimmed_tail.is_empty() {
            layout.input(trimmed_tail, path_end);
        }
        if !decl.nodes().any(|n| n.kind == K::Exposing) {
            layout.generated(" exposing (..)");
        }
        layout.generated("\n");
        layout.generated(&self.scope_imports(&own, &child_imports));
        for &(s, e) in same_phrase_import_ranges {
            layout.generated(&input[s..e]);
            layout.generated("\n");
        }
        for prev in earlier_extracted {
            push_alias_import(&mut layout, &prev.module, &prev.local);
        }

        append_dedented_body(&mut layout, input, eq_end, decl_end as usize);

        Some(ExtractedInline {
            module: child_module,
            local,
            path: child_path,
            layout,
        })
    }
}

fn push_alias_import(layout: &mut Layout, module: &str, alias: &str) {
    layout.generated("import ");
    layout.generated(module);
    layout.generated(" as ");
    layout.generated(alias);
    layout.generated("\n");
}

fn append_dedented_body(layout: &mut Layout, input: &str, eq_end: usize, decl_end: usize) {
    let mut body_start = eq_end;
    let slice = &input[body_start..decl_end];
    if let Some(nl) = slice.find('\n')
        && slice[..nl].trim().is_empty()
    {
        body_start += nl + 1;
    } else {
        body_start += slice
            .bytes()
            .take_while(|&b| b == b' ' || b == b'\t')
            .count();
    }
    if body_start >= decl_end {
        return;
    }

    let body = &input[body_start..decl_end];
    let mut min_indent = usize::MAX;
    for line in body.lines() {
        if !line.trim().is_empty() {
            let spaces = line.bytes().take_while(|&b| b == b' ').count();
            if spaces < min_indent {
                min_indent = spaces;
            }
        }
    }
    if min_indent == usize::MAX {
        min_indent = 0;
    }

    let mut pos = body_start;
    for line in body.split_inclusive('\n') {
        let content = line.trim_end_matches(['\n', '\r']);
        let strip = content
            .bytes()
            .take_while(|&b| b == b' ')
            .count()
            .min(min_indent);
        layout.input(&content[strip..], u32::try_from(pos + strip).unwrap_or(0));
        layout.generated("\n");
        pos += line.len();
    }
}
