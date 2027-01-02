//! The plugin of the `machine` package: `machine Name { … }` blocks. A block
//! declares the states, events and rules of a state machine, its states also
//! inside one another, and gives ordinary types and the pure function `step`
//! of the module it stands in. A
//! `spec Name for Machine { … }` block says what a machine must do, and gives
//! one value for `flick spec`.

use flick_plugin::{
    Arena, Block, Compiler, Completion, Diagnostic, Fact, HeadSpec, Highlight, Hover, Piece,
    Plugin, PluginMetadata,
};

mod chart;
mod code;
mod drawn;
mod editor;
mod layout;
mod part;
mod protocol;
mod read;
mod settle;
mod spec;

/// What an editor shows on the head.
const MACHINE: &str = "Declares a state machine: `step` gives the next state and the commands of an event, or why it is refused. It runs no effect.";
const SPEC: &str = "Says what a machine must do, apart from its rules. `flick spec test` runs the scenarios, and `flick spec verify` searches for a state that breaks an invariant.";

/// Whether the block is a `spec`, not a `machine`.
fn is_spec(block: &Block) -> bool {
    block.head == "spec"
}

pub struct MachinePlugin;

#[cfg(feature = "guest")]
flick_plugin::export!(MachinePlugin);

impl Plugin for MachinePlugin {
    fn metadata(&self) -> PluginMetadata {
        PluginMetadata {
            heads: [("machine", "Machine"), ("spec", "Machine.Spec")]
                .map(|(head, module)| HeadSpec {
                    head: head.into(),
                    module: module.into(),
                    ..HeadSpec::default()
                })
                .into(),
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
        if is_spec(block) {
            return Ok(spec::code::arena(block, &spec::read(block, compiler)?));
        }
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
        if is_spec(block) {
            return spec::editor::complete(block, offset, member);
        }
        editor::complete(block, offset, member)
    }

    fn hover(&self, block: &Block, _state: &[u8], offset: u32, _facts: &[Fact]) -> Option<Hover> {
        // an offset past the block asks about its head
        if offset > block.whole().end {
            return Some(Hover {
                markdown: if is_spec(block) { SPEC } else { MACHINE }.into(),
                span: block.whole(),
            });
        }
        if is_spec(block) {
            return spec::editor::hover(block, offset);
        }
        editor::hover(block, offset)
    }

    fn highlight(&self, block: &Block, _state: &[u8]) -> Vec<Highlight> {
        if is_spec(block) {
            return spec::editor::highlight(block);
        }
        editor::highlight(block)
    }

    fn format(
        &self,
        block: &Block,
        _state: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Option<Vec<Piece>> {
        if is_spec(block) {
            return Some(spec::layout::pieces(
                block,
                &spec::read(block, compiler).ok()?,
            ));
        }
        Some(layout::pieces(block, &read::read(block, compiler).ok()?))
    }
}
