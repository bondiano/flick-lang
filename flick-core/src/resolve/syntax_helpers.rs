/// One expanded module entry of an `ImportDecl`: either the single plain import
/// or one `ImportItem` inside a grouped `import Prefix.{…}`.
#[derive(Debug, Clone)]
pub struct ImportEntry<'a> {
    pub decl: &'a Node,
    pub item: Option<&'a Node>,
    pub prefix: &'a Node,
    pub path: &'a Node,
    pub module: String,
    pub alias: Option<String>,
    pub explicit_alias: Option<&'a str>,
    pub exposing: Option<&'a Node>,
}

impl ImportEntry<'_> {
    /// The qualifier this entry binds: explicit `as`, default short name for a
    /// grouped item, or the full module path for a plain import.
    pub fn qualifier(&self) -> &str {
        self.alias.as_deref().unwrap_or(&self.module)
    }

    /// The CST node that owns this entry's `exposing (…)` clause and insertion
    /// end offset: the `ImportItem` when grouped, else the whole `ImportDecl`.
    pub fn owner(&self) -> &Node {
        self.item.unwrap_or(self.decl)
    }
}

/// Expands one `K::ImportDecl` CST node into its plain or grouped entries.
pub fn import_entries<'a>(decl: &'a Node, text: &'a str) -> Vec<ImportEntry<'a>> {
    let Some(prefix) = decl.nodes().find(|n| n.kind == K::ModulePath) else {
        return Vec::new();
    };
    let prefix_name: String = prefix.text(text).split_whitespace().collect();
    if prefix_name.is_empty() {
        return Vec::new();
    }
    if let Some(group) = decl.nodes().find(|n| n.kind == K::ImportGroup) {
        let mut out = Vec::new();
        for item in group.nodes().filter(|n| n.kind == K::ImportItem) {
            let Some(sub) = item.nodes().find(|n| n.kind == K::ModulePath) else {
                continue;
            };
            let sub_name: String = sub.text(text).split_whitespace().collect();
            if sub_name.is_empty() {
                continue;
            }
            let module = format!("{prefix_name}.{sub_name}");
            let explicit_alias = item
                .child_tokens()
                .find(|t| t.kind == K::Con)
                .map(|t| t.text(text));
            let short = sub_name.rsplit('.').next().unwrap_or(&sub_name);
            let alias = Some(explicit_alias.unwrap_or(short).to_owned());
            let exposing = item.nodes().find(|n| n.kind == K::Exposing);
            out.push(ImportEntry {
                decl,
                item: Some(item),
                prefix,
                path: sub,
                module,
                alias,
                explicit_alias,
                exposing,
            });
        }
        return out;
    }
    let explicit_alias = decl
        .child_tokens()
        .find(|t| t.kind == K::Con)
        .map(|t| t.text(text));
    let exposing = decl.nodes().find(|n| n.kind == K::Exposing);
    vec![ImportEntry {
        decl,
        item: None,
        prefix,
        path: prefix,
        module: prefix_name,
        alias: explicit_alias.map(str::to_owned),
        explicit_alias,
        exposing,
    }]
}

fn collect_inline_imports(node: &Node, text: &str, file: FileId, out: &mut Vec<Import>) {
    for child in node
        .nodes()
        .filter(|n| n.kind == K::Members)
        .flat_map(Node::nodes)
    {
        if child.kind == K::ImportDecl {
            let tree = Node {
                kind: K::SourceFile,
                children: vec![Element::Node(child.clone())],
            };
            out.extend(module_syntax(&tree, text, file).imports);
        } else if child.kind == K::InlineModuleDecl {
            collect_inline_imports(child, text, file, out);
        }
    }
}

/// The value of a module of the test root that `flick test` runs.
pub const TESTS: &str = "tests";

/// `tests` at the head of the first top-level block of `std`'s `top` heads under `tree`.
fn test_blocks(tree: &Node, text: &str, file: FileId) -> Option<Item> {
    let catalog = first_party::head_catalog();
    let head = (tree.nodes().filter(|n| n.kind == K::PluginDecl))
        .filter_map(head_token)
        .find(|head| catalog.is_top(head.text(text)))?;
    Some(Item {
        kind: ItemKind::Value,
        name: TESTS.to_owned(),
        span: Span::new(file, head.start, head.end),
    })
}

/// The heads of std's plugin `imports` expose that a block under `tree`
/// writes in a form the parser reads only after an import: an expression
/// without `{`, other than a `bare` head before a name, or a `top` head; or a
/// declaration that is none of `declarations`, `named`, or `top`. The body of
/// a block is not parsed yet, so a head written there counts too, whatever
/// its form: the import then stays.
fn bodiless(tree: &Node, text: &str, imports: &[Import]) -> Vec<String> {
    let catalog = first_party::head_catalog();
    let implicit = |head: &str| catalog.is_implicit(head);
    let imported = |head: &str| (imports.iter()).any(|i| i.plugins.iter().any(|p| p.name == head));
    if !catalog
        .rules()
        .iter()
        .any(|r| r.implicit && imported(&r.head))
    {
        return Vec::new();
    }
    let mut blocks = Vec::new();
    blocks_under(tree, &mut blocks);
    let mut out: Vec<String> = Vec::new();
    for block in blocks {
        let mut words = (block.child_tokens()).filter(|t| !t.kind.is_trivia());
        let Some(head) = words.next().filter(|t| t.kind == K::Ident) else {
            continue;
        };
        let at = head.start;
        let head = head.text(text);
        let next = words.next();
        let free = match block.kind {
            K::PluginExpr => {
                !catalog.is_top(head) && block.nodes().any(|n| n.kind == K::Block)
                    || catalog.is_bare(head)
                        && next.is_some_and(|t| matches!(t.kind, K::Ident | K::Con))
            }
            _ => {
                catalog.is_top(head)
                    || (catalog.is_named(head) && next.is_some_and(|t| t.kind == K::Ident))
                    || next.is_some_and(|t| catalog.is_declaration(head, t.text(text)))
            }
        };
        // a block in its body is read only as it expands, so any word of a head counts
        let inner = (block.tokens().into_iter())
            .filter(|t| t.kind == K::Ident && t.start > at)
            .map(|t| t.text(text))
            .filter(|w| implicit(w) && imported(w));
        for word in inner {
            if !out.iter().any(|h| h == word) {
                out.push(word.to_owned());
            }
        }
        if !free && implicit(head) && imported(head) && !out.iter().any(|h| h == head) {
            out.push(head.to_owned());
        }
    }
    out
}

fn items(exposing: &Node, text: &str, file: FileId) -> Vec<Item> {
    exposing
        .nodes()
        .filter_map(|item| {
            let first = item.child_tokens().next()?;
            let kind = match first.kind {
                K::Ident => ItemKind::Value,
                K::DotDot => ItemKind::All,
                K::Con if item.has_token(K::DotDot) => ItemKind::ConAll,
                K::Con => ItemKind::Con,
                _ => return None,
            };
            let name = match kind {
                ItemKind::All => String::new(),
                _ => first.text(text).to_owned(),
            };
            Some(Item {
                kind,
                name,
                span: span(item, file),
            })
        })
        .collect()
}

/// The items `plugin head` of `exposing`, by head.
fn plugins(exposing: &Node, text: &str, file: FileId) -> Vec<Item> {
    exposing
        .nodes()
        .filter_map(|item| {
            let mut tokens = item.child_tokens();
            tokens.next().filter(|t| t.kind == K::PluginKw)?;
            let head = tokens.next().filter(|t| t.kind == K::Ident)?;
            Some(Item {
                kind: ItemKind::Value,
                name: head.text(text).to_owned(),
                span: span(item, file),
            })
        })
        .collect()
}

/// The paths of the items `module M` of `exposing`, each with its span.
fn modules(exposing: &Node, text: &str, file: FileId) -> Vec<(String, Span)> {
    (exposing.nodes())
        .filter(|item| item.has_token(K::ModuleKw))
        .filter_map(|item| item.nodes().find(|n| n.kind == K::ModulePath))
        .map(|path| {
            (
                path.text(text).split_whitespace().collect(),
                span(path, file),
            )
        })
        .collect()
}

pub(super) fn span(node: &Node, file: FileId) -> Span {
    let (start, end) = node.range();
    Span::new(file, start, end)
}

/// `import module` after the last import, or after the module header.
pub fn import_edit(root: &Node, file: FileId, module: &str) -> Edit {
    import_line_edit(root, file, &format!("import {module}"))
}

/// The import declaration `line` after the last import, after the module
/// header, or before everything in a file without one.
pub fn import_line_edit(root: &Node, file: FileId, line: &str) -> Edit {
    let last = root
        .nodes()
        .filter(|n| n.kind == K::ImportDecl)
        .last()
        .map(|n| (n.range().1, format!("\n{line}")));
    let (at, replacement) =
        last.unwrap_or_else(|| match root.nodes().find(|n| n.kind == K::ModuleHeader) {
            Some(header) => (header.range().1, format!("\n\n{line}")),
            None => (0, format!("{line}\n\n")),
        });
    Edit {
        span: Span::new(file, at, at),
        replacement,
    }
}

#[cfg(test)]
mod import_edit_tests {
    use std::slice;

    use super::import_edit;
    use crate::diagnostics::apply_fixes;
    use crate::source::FileId;
    use crate::syntax::parse;

    fn imported(text: &str) -> String {
        let tree = parse(text, FileId::default()).tree;
        let edit = import_edit(&tree, FileId::default(), "Duration");
        apply_fixes(text, vec![slice::from_ref(&edit)])
    }

    #[test]
    fn the_import_goes_after_the_imports_the_header_or_before_everything() {
        assert_eq!(
            imported("module A exposing (x)\n\nimport Host\n\nlet x = 1\n"),
            "module A exposing (x)\n\nimport Host\nimport Duration\n\nlet x = 1\n"
        );
        assert_eq!(
            imported("module A exposing (x)\n\nlet x = 1\n"),
            "module A exposing (x)\n\nimport Duration\n\nlet x = 1\n"
        );
        assert_eq!(imported("let x = 1\n"), "import Duration\n\nlet x = 1\n");
    }
}
