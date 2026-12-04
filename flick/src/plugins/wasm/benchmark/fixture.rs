//! Independent expectations for the hooks of the typed validation DSL.

use std::sync::Arc;

use flick_core::plugin::source::BlockSource;
use flick_core::source::{FileId, SourceMap};
use flick_core::syntax::cst::Node;
use flick_core::syntax::kind::SyntaxKind;
use flick_core::syntax::parse;
use flick_plugin::{Arena, Expr, Kind, Span};

use super::super::{Wasm, convert, flick::plugin::types};

pub(super) struct Fixture {
    text: Arc<str>,
    file: FileId,
    node: Node,
    pub block: types::Block,
}

fn find(node: &Node) -> Option<&Node> {
    if node.kind == SyntaxKind::PluginExpr {
        Some(node)
    } else {
        node.nodes().find_map(find)
    }
}

impl Fixture {
    pub fn new(rule: &str) -> Self {
        let text = format!(
            "module Main exposing (value)\n\nimport PositiveDsl exposing (plugin validate)\n\nlet value = validate {{ {rule} 40 + 2 }}\n"
        );
        let file = SourceMap::default().add("Main.fl", &text);
        let parsed = parse(&text, file);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let node = find(&parsed.tree).expect("parsed validate block").clone();
        let text: Arc<str> = Arc::from(text);
        let source =
            BlockSource::new(text.clone(), file, &node, Arc::from([])).expect("block source");
        let block = convert::to_block(&source.block());
        assert_eq!(block.text, format!(" {rule} 40 + 2 "));
        Self {
            text,
            file,
            node,
            block,
        }
    }

    pub fn source(&self) -> BlockSource {
        BlockSource::new(self.text.clone(), self.file, &self.node, Arc::from([]))
            .expect("block source")
    }
}

/// Keep the valid written block but remove the source from the host. A real
/// parse-expr import must now return the compiler's error for its requested span.
pub(super) fn check_parser_import(wasm: &Wasm, fixture: &Fixture) {
    let (result, _) = wasm.run(BlockSource::default(), |plugin, store| {
        plugin.call_expand(store, &fixture.block, &[])
    });
    let errors = result
        .expect("expand call")
        .expect_err("expand requires a real parsed hole");
    assert_eq!(errors.len(), 1);
    let error = convert::from_diagnostic(errors.into_iter().next().expect("parse diagnostic"));
    assert_eq!(error.message, "expected an expression here");
    assert_eq!(error.span, Span { start: 9, end: 17 });
}

pub(super) const KEYWORD: Span = Span { start: 1, end: 9 };
const HOLE: Span = Span { start: 10, end: 16 };

pub(super) fn check_arena(arena: &Arena) {
    assert_eq!(arena.nodes.len(), 3);
    assert!(
        arena
            .nodes
            .iter()
            .all(|node| node.origin == Span { start: 0, end: 17 })
    );
    let Kind::Expr(Expr::Apply {
        function,
        arguments,
    }) = &arena.nodes[arena.root as usize].kind
    else {
        panic!("expected a call: {arena:?}");
    };
    assert_eq!(
        arena.nodes[*function as usize].kind,
        Kind::Expr(Expr::Name("PositiveDsl.positive".into()))
    );
    let [argument] = arguments.as_slice() else {
        panic!("expected one parsed argument")
    };
    assert_eq!(
        arena.nodes[*argument as usize].kind,
        Kind::Expr(Expr::Hole(HOLE))
    );
}
