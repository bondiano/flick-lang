//! Bytecode that comes from a file instead of from its program.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::sync::Arc;

use flick_core::ir::memory::{CodeId, Name};
use serde::{Deserialize, Serialize};

use flick_vm_core::DictLabelId;

use super::flat_tables::FlatPreparedTables;
use super::functions::{Body, Functions, Shelf, Signature};
use super::machine_try_fuse::ScalarTryTemplate;
use super::no_alloc::confirm_again;
use super::opcode::{CompiledFunction, Instr, PoolEntry, Prepared, PreparedOp};
use super::opt_auto_arena::{VmArenaReport, optimize_auto_arenas};
use super::opt_pc::collect_pool_entry_codes;
use super::opt_scalar_handlers::ScalarTailTemplate;
use super::verify_bytecode::{BytecodeVerifyError, verify_bytecode};

/// A prepared program for a file: all but the bodies of its functions, and but
/// what follows from them. That is derived again, so a file cannot claim it.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Tables {
    pub signatures: Vec<Signature>,
    ir_codes: Vec<CodeId>,
    code_indices: BTreeMap<CodeId, usize>,
    record_read_sites: usize,
    globals: Vec<usize>,
    global_names: Vec<Name>,
    entry: usize,
    root: Option<usize>,
    tags: Vec<String>,
    dictionary_fields: Vec<String>,
    loops: Vec<String>,
    operations: Vec<PreparedOp>,
    dict_pool: Vec<PoolEntry>,
    spec_origins: BTreeMap<usize, usize>,
    scalar_arms: BTreeMap<usize, ScalarTailTemplate>,
    scalar_try_callees: BTreeMap<usize, ScalarTryTemplate>,
    pure_unit_arms: BTreeMap<usize, Vec<(usize, usize)>>,
    binary_closures: BTreeMap<(usize, usize), usize>,
    sole_tags: Vec<String>,
    /// The functions under a `@no_alloc` promise. The proof runs again.
    confirmed: Vec<usize>,
}

impl Tables {
    /// Puts `bodies` back to their tables and verifies the program.
    ///
    /// # Errors
    /// Returns the first broken invariant. Never panics on malformed input.
    pub fn restore(mut self, bodies: Vec<Body>) -> Result<Prepared, BytecodeVerifyError> {
        let signatures = mem::take(&mut self.signatures);
        if bodies.len() != signatures.len() {
            return Err(BytecodeVerifyError::module("functions without a signature"));
        }
        let functions = (signatures.into_iter().zip(bodies))
            .map(|(signature, body)| CompiledFunction::new(signature, body))
            .collect();
        self.complete(functions)
    }

    /// Verifies the program as [`Self::restore`] does, with the bodies left on
    /// `store`: it reads one at a time and keeps none. A body stays there until a
    /// run first calls its function, but those under a `@no_alloc` promise come
    /// into memory now. `returns` says how many values each function returns.
    ///
    /// # Errors
    /// Returns the first broken invariant. Never panics on malformed input.
    pub fn restore_on(
        mut self,
        returns: Vec<usize>,
        store: Arc<dyn Shelf>,
    ) -> Result<Prepared, BytecodeVerifyError> {
        let signatures = mem::take(&mut self.signatures);
        if returns.len() != signatures.len() {
            return Err(BytecodeVerifyError::module("functions without a signature"));
        }
        let functions = signatures.into_iter().zip(returns);
        self.complete(Functions::shelved(functions, store))
    }

    fn complete(self, functions: Functions) -> Result<Prepared, BytecodeVerifyError> {
        let labels = self.dictionary_fields.iter();
        let mut prepared = Prepared {
            functions,
            record_read_sites: self.record_read_sites,
            ir_codes: self.ir_codes,
            code_indices: self.code_indices,
            globals: self.globals,
            held: BTreeSet::new(),
            global_names: self.global_names,
            entry: self.entry,
            root: self.root,
            tags: self.tags,
            dictionary_label_ids: labels.map(|label| DictLabelId::intern(label)).collect(),
            dictionary_fields: self.dictionary_fields,
            loops: self.loops,
            operations: self.operations,
            #[cfg(not(target_arch = "wasm32"))]
            native_calls: Vec::new(),
            dict_pool: self.dict_pool,
            spec_origins: self.spec_origins,
            spec_recipes: BTreeMap::new(),
            scalar_arms: self.scalar_arms,
            scalar_try_callees: self.scalar_try_callees,
            pure_unit_arms: self.pure_unit_arms,
            binary_closures: self.binary_closures,
            c_structs: Vec::new(),
            sole_tags: self.sole_tags,
            arena_plans: BTreeMap::new(),
            arena_report: VmArenaReport::default(),
            flat_tables: FlatPreparedTables::default(),
        };
        verify_bytecode(&prepared)?;
        optimize_auto_arenas(&mut prepared);
        prepared.rebuild_flat_tables();
        confirm_again(&mut prepared, &self.confirmed)?;
        Ok(prepared)
    }
}

impl Prepared {
    /// The tables of a cold program, whose session recipes no run of it reads.
    /// `None` when it calls C functions or has C structs: a reader could not
    /// tell whether their layouts are right.
    #[must_use]
    pub fn tables(&self) -> Option<Tables> {
        #[cfg(not(target_arch = "wasm32"))]
        if !self.native_calls.is_empty() {
            return None;
        }
        if !self.c_structs.is_empty() {
            return None;
        }
        let signature = |function: &CompiledFunction| Signature {
            params: function.params.clone(),
            slots: function.slots,
        };
        let is_confirmed = |&code: &usize| self.functions[code].reserve.is_some();
        Some(Tables {
            signatures: self.functions.iter().map(signature).collect(),
            ir_codes: self.ir_codes.clone(),
            code_indices: self.code_indices.clone(),
            record_read_sites: self.record_read_sites,
            globals: self.globals.clone(),
            global_names: self.global_names.clone(),
            entry: self.entry,
            root: self.root,
            tags: self.tags.clone(),
            dictionary_fields: self.dictionary_fields.clone(),
            loops: self.loops.clone(),
            operations: self.operations.clone(),
            dict_pool: self.dict_pool.clone(),
            spec_origins: self.spec_origins.clone(),
            scalar_arms: self.scalar_arms.clone(),
            scalar_try_callees: self.scalar_try_callees.clone(),
            pure_unit_arms: self.pure_unit_arms.clone(),
            binary_closures: self.binary_closures.clone(),
            sole_tags: self.sole_tags.clone(),
            confirmed: (0..self.functions.len()).filter(is_confirmed).collect(),
        })
    }

    /// Gives `visit` all code that a run may enter from the initializer of
    /// `global`, with that of the globals it reads, but no function that is in
    /// `reached`, where it puts them.
    pub fn visit_reached_from(
        &self,
        global: usize,
        reached: &mut BTreeSet<usize>,
        mut visit: impl FnMut(&Instr),
    ) {
        let mut pending = vec![self.globals[global]];
        while let Some(code) = pending.pop() {
            if !reached.insert(code) {
                continue;
            }
            for instr in &self.functions.look(code).instructions {
                visit(instr);
                instr.for_each_code_ref(|code| pending.push(code));
                instr.for_each_global_ref(|global| pending.push(self.globals[global]));
                if let Instr::LoadPool { pool_id, .. } = instr {
                    collect_pool_entry_codes(self, *pool_id, &mut pending);
                }
            }
        }
    }
}
