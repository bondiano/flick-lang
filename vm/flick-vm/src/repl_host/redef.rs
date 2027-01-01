//! Redefinition, hot-swap, state-cell migration, and global inspection
//! helpers on [`ReplHost`].

use std::collections::BTreeMap;

use flick_core::iface::Interface;
use flick_core::ir::memory::{Block, Exit, Instruction, Name, Operation, Program};
use flick_core::repl::{PrintLimits, PrintableValue, TypePrintContext};
use flick_core::types::Type;

use crate::session::{
    HotSwapError, MigrationBatchRequest, StateCellSpec, SwapDefinitionsRequest, SwapReport,
};

use super::ReplHost;

impl ReplHost {
    /// Registers the closed type [`Interface`] for a loaded module.
    pub fn register_module_interface(&mut self, interface: Interface) {
        self.session.register_module_interface(interface);
    }

    /// Registers the Flick type scheme of top-level binding `name`.
    pub fn register_binding_scheme(&mut self, name: Name, scheme: Type) {
        self.session.register_binding_scheme(name, scheme);
    }

    /// Returns the known Flick type scheme for `name`, if registered or exported.
    #[must_use]
    pub fn binding_scheme(&self, name: &Name) -> Option<&Type> {
        self.session.binding_scheme(name)
    }

    /// Returns `true` when top-level global `name` is loaded in this session.
    #[must_use]
    pub fn has_global(&self, name: &Name) -> bool {
        self.session.has_global(name)
    }

    /// Registers a state cell if it is not already tracked by the session.
    pub fn ensure_state_cell(&mut self, spec: StateCellSpec) -> Result<(), HotSwapError> {
        if self.session.state_cell_type(&spec.name).is_none() {
            self.session.declare_state_cell(spec)?;
        }
        Ok(())
    }

    /// Returns the migration version counter of a declared state cell.
    #[must_use]
    pub fn state_cell_version(&self, name: &Name) -> Option<usize> {
        self.session.state_cell_version(name)
    }

    /// Atomically hot-swaps top-level bindings in the live session.
    pub fn swap_definitions(
        &mut self,
        request: SwapDefinitionsRequest,
    ) -> Result<SwapReport, HotSwapError> {
        self.session.swap_definitions(request)
    }

    /// Atomically migrates one or more declared state cells.
    pub fn migrate_state_cells(
        &mut self,
        batch: &MigrationBatchRequest,
    ) -> Result<SwapReport, HotSwapError> {
        self.session.migrate_state_cells(batch)
    }

    /// Aliases a migrated live global value from `from` to `to` with an
    /// optional updated type scheme.
    pub fn alias_migrated_global(
        &mut self,
        program: &Program,
        from: &Name,
        to: &Name,
        new_scheme: Option<Type>,
    ) -> Result<(), HotSwapError> {
        self.session
            .alias_migrated_global(program, from, to, new_scheme)
    }

    /// Extracts an engine-independent [`PrintableValue`] for an already
    /// initialized persistent global without re-evaluating it.
    #[must_use]
    pub fn extract_global_printable(
        &self,
        name: &Name,
        ty: Option<&Type>,
        ctx: &TypePrintContext,
        limits: &PrintLimits,
    ) -> Option<PrintableValue> {
        self.session.extract_global_printable(name, ty, ctx, limits)
    }
}

/// Renames global definitions and `Operation::Global` references in `program`
/// according to `remap` (used when hot-swapping redefinitions compiled in a
/// scratch check module back onto their original module globals).
pub fn remap_program_globals(program: &mut Program, remap: &BTreeMap<Name, Name>) {
    if remap.is_empty() {
        return;
    }
    for global in &mut program.globals {
        if let Some(target) = remap.get(&global.name) {
            global.name = target.clone();
        }
    }
    for func in program.functions.values_mut() {
        remap_block_globals(&mut func.body, remap);
    }
    for function in program.debug.functions.values_mut() {
        if let Some(target) = remap.get(&function.name) {
            function.name = target.clone();
        }
    }
}

fn remap_block_globals(block: &mut Block, remap: &BTreeMap<Name, Name>) {
    for inst in &mut block.instructions {
        if let Instruction::Let {
            value: Operation::Global(name),
            ..
        } = inst
            && let Some(target) = remap.get(name)
        {
            *name = target.clone();
        }
    }
    if let Exit::Branch { then_, else_, .. } = &mut block.exit {
        remap_block_globals(then_, remap);
        remap_block_globals(else_, remap);
    }
}
