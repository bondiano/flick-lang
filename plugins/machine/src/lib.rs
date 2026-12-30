//! The plugin of the `machine` package: `machine Name { … }` blocks. A block
//! declares the states, events and rules of a flat state machine, and gives
//! ordinary types and the pure function `step` of the module it stands in.

use flick_plugin::{
    Arena, Block, Compiler, Completion, Diagnostic, Fact, HeadSpec, Highlight, Hover, Piece,
    Plugin, PluginMetadata,
};

mod code;
mod editor;
mod layout;
mod part;
mod protocol;
mod read;

/// What an editor shows on the head.
const ABOUT: &str = "Declares a state machine: `step` gives the next state and the commands of an event, or why it is refused. It runs no effect.";

pub struct MachinePlugin;

#[cfg(feature = "guest")]
flick_plugin::export!(MachinePlugin);

impl Plugin for MachinePlugin {
    fn metadata(&self) -> PluginMetadata {
        PluginMetadata {
            heads: vec![HeadSpec {
                head: "machine".into(),
                module: "Machine".into(),
                ..HeadSpec::default()
            }],
            ..PluginMetadata::default()
        }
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
        Ok(code::arena(block, &read::read(block, compiler)?))
    }

    fn complete(
        &self,
        block: &Block,
        _state: &[u8],
        offset: u32,
        member: bool,
        _compiler: &mut dyn Compiler,
    ) -> Vec<Completion> {
        editor::complete(block, offset, member)
    }

    fn hover(&self, block: &Block, _state: &[u8], offset: u32, _facts: &[Fact]) -> Option<Hover> {
        // an offset past the block asks about its head
        if offset > block.whole().end {
            return Some(Hover {
                markdown: ABOUT.into(),
                span: block.whole(),
            });
        }
        editor::hover(block, offset)
    }

    fn highlight(&self, block: &Block, _state: &[u8]) -> Vec<Highlight> {
        editor::highlight(block)
    }

    fn format(
        &self,
        block: &Block,
        _state: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Option<Vec<Piece>> {
        Some(layout::pieces(block, &read::read(block, compiler).ok()?))
    }
}
