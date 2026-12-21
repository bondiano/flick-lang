//! The plugin of the `ui` package: `ui { … }` blocks and
//! `component name (props : P) = body` views of `Ui`. A body of one
//! expression is `Ui.view (fun props -> body)`; statements before its last
//! expression are the setup of an instance and the last its render,
//! `Ui.stateful (fun props -> setup; fun props -> render)`.

use flick_plugin::{
    Arena, Block, CallSite, Compiler, Diagnostic, Fact, HeadSpec, Hover, Piece, Plugin,
    PluginMetadata, Structure,
};

pub mod block;
pub mod calls;
pub mod component;

/// Standalone plugin for the `ui` package (`ui { … }`, `component …`, and
/// watched UI/atom call diagnostics).
pub struct UiPlugin;

#[cfg(feature = "guest")]
flick_plugin::export!(UiPlugin);

/// Static metadata declared by the UI plugin.
#[must_use]
pub fn metadata() -> PluginMetadata {
    PluginMetadata {
        heads: vec![
            HeadSpec {
                head: "component".into(),
                module: "Ui".into(),
                named: true,
                ..HeadSpec::default()
            },
            HeadSpec {
                head: "ui".into(),
                module: "Ui".into(),
                ..HeadSpec::default()
            },
        ],
        watch: vec![
            "@cell".into(),
            "@maker".into(),
            "Atom.Read".into(),
            "Ui.Core.Setup".into(),
            "Ui.view".into(),
            "Ui.Event.exhaust".into(),
            "Ui.Event.latest".into(),
            "Ui.Event.queue".into(),
            "Ui.Event.concurrent".into(),
            "Action.queue".into(),
            "Action.concurrent".into(),
            "Atom.serializable".into(),
            "Atom.serializable_family".into(),
            "Atom.serializable_task".into(),
            "Atom.serializable_result".into(),
        ],
        derives: Vec::new(),
        own_codes: Vec::new(),
        attributes: Vec::new(),
        projections: Vec::new(),
    }
}

impl Plugin for UiPlugin {
    fn metadata(&self) -> PluginMetadata {
        metadata()
    }

    fn collect(&self, _blocks: &[Block], _compiler: &mut dyn Compiler) -> Vec<u8> {
        Vec::new()
    }

    fn expand(
        &self,
        block: &Block,
        _state: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Result<Arena, Vec<Diagnostic>> {
        match block.head.as_str() {
            "component" => component::expand(block, compiler),
            "ui" => block::expand(block, compiler),
            head => Err(vec![Diagnostic::error(
                format!("unknown ui block `{head}`"),
                block.whole(),
            )]),
        }
    }

    fn check_structure(&self, block: &Block, facts: &Structure) -> Vec<Diagnostic> {
        if block.head == "component" {
            component::check(block, facts)
        } else {
            Vec::new()
        }
    }

    fn check_calls(&self, calls: &[CallSite], _state: &[u8]) -> Vec<Diagnostic> {
        calls::check(calls)
    }

    fn hover(&self, block: &Block, _state: &[u8], offset: u32, _facts: &[Fact]) -> Option<Hover> {
        match block.head.as_str() {
            "component" => component::hover(block, offset),
            "ui" => block::hover(block, offset),
            _ => None,
        }
    }

    fn format(
        &self,
        block: &Block,
        _state: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Option<Vec<Piece>> {
        match block.head.as_str() {
            "component" => component::format(block, compiler),
            "ui" => block::format(block, compiler),
            _ => None,
        }
    }
}
