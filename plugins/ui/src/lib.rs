//! Lower portable UI blocks. State and lifecycle belong to MVU programs.

use flick_plugin::{
    Arena, Block, Compiler, Diagnostic, Fact, HeadSpec, Hover, Piece, Plugin, PluginMetadata,
};

pub mod block;

/// Portable markup syntax.
pub struct UiPlugin;

#[cfg(feature = "guest")]
flick_plugin::export!(UiPlugin);

/// Static metadata declared by the UI plugin.
#[must_use]
pub fn metadata() -> PluginMetadata {
    PluginMetadata {
        heads: vec![HeadSpec {
            head: "ui".into(),
            module: "Ui".into(),
            ..HeadSpec::default()
        }],
        watch: Vec::new(),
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
            "ui" => block::expand(block, compiler),
            head => Err(vec![Diagnostic::error(
                format!("unknown ui block `{head}`"),
                block.whole(),
            )]),
        }
    }

    fn hover(&self, block: &Block, _state: &[u8], offset: u32, _facts: &[Fact]) -> Option<Hover> {
        match block.head.as_str() {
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
            "ui" => block::format(block, compiler),
            _ => None,
        }
    }
}
