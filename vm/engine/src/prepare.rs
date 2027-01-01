//! Entry point and block-level preparation from `flick-ir::memory::Program` to Engine bytecode.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(target_arch = "wasm32"))]
use flick_core::ir::memory::ForeignCallSpec;
use flick_core::ir::memory::{
    self, Block, CodeId, DebugSite, Exit, HostPrimitive, Instruction, Intrinsic, Local, MemorySpan,
    Name, Program,
};

use flick_vm_core::DictLabelId;

use super::block_table::compute_block_lengths;
use super::no_alloc::confirm_no_alloc;
use super::opcode::{
    CompiledFunction, FunctionDebug, Instr, PrepareError, PrepareOpts, Prepared, PreparedOp,
};
use super::opt_adt_fuse::{fold_bool_branches, optimize_adt_fuse};
use super::opt_auto_arena::{VmArenaReport, optimize_auto_arenas};
use super::opt_closed_dict::optimize_closed_dicts;
use super::opt_closure_spec::optimize_closure_specs;
use super::opt_defunc::optimize_defunc_closures;
use super::opt_dict_spec::optimize_dict_specs;
use super::opt_direct_call::optimize_direct_calls;
use super::opt_hamt_get::optimize_hamt_get;
use super::opt_join_calls::optimize_join_calls;
use super::opt_list_get::optimize_list_get;
use super::opt_match_unpack::optimize_match_unpack_and_ord;
use super::opt_owned_proj::optimize_owned_projections;
use super::opt_pc::renumber_field_sites;
use super::opt_retag::optimize_unpack_and_retag;
use super::opt_scalar_pass::optimize_scalar_handlers;
use super::opt_scalarize_call::optimize_scalarized_calls;
use super::opt_seq_next::optimize_seq_next;
use super::opt_short_apply::optimize_short_applies;
use super::opt_suspension::optimize_shared_suspension;
use super::opt_switch_tag::optimize_switch_tag;
use super::opt_synth::MAX_SYNTH_FUNCTIONS;
use super::opt_tagged_return::optimize_tagged_sum_returns;
use super::opt_unit_memo::optimize_try_unit_arm;
use super::prepare_fuse;

pub(super) struct Interner<T> {
    pub(super) entries: BTreeMap<T, usize>,
    pub(super) values: Vec<T>,
}

impl<T> Default for Interner<T> {
    fn default() -> Self {
        Self {
            entries: BTreeMap::new(),
            values: Vec::new(),
        }
    }
}

impl<T: Ord + Clone> Interner<T> {
    pub(super) fn intern(&mut self, value: T) -> usize {
        *self.entries.entry(value.clone()).or_insert_with(|| {
            let index = self.values.len();
            self.values.push(value);
            index
        })
    }
}

#[derive(Default)]
pub(super) struct Slots {
    pub(super) count: usize,
    /// Registers holding a value a debugger can name, with its defining site.
    pub(super) named: Vec<(usize, DebugSite)>,
    /// The defining site of each local of the current path that has a name.
    pub(super) sites: BTreeMap<Local, DebugSite>,
}

impl Slots {
    pub(super) fn reserve(&mut self) -> usize {
        let slot = self.count;
        self.count += 1;
        slot
    }

    /// Records that `slot` now holds `local`, defined at `site` when a
    /// debugger has a name for it, or by the site its copy came from.
    fn hold(&mut self, slot: usize, local: Local, site: Option<DebugSite>) {
        let site = match site {
            Some(site) => {
                self.sites.insert(local, site);
                site
            }
            None => match self.sites.get(&local) {
                Some(&site) => site,
                None => return,
            },
        };
        self.named.push((slot, site));
    }
}

#[derive(Clone, Default)]
pub(super) struct Tokens(BTreeMap<Local, Vec<usize>>);

impl Tokens {
    pub(super) fn bind(&mut self, local: Local, slot: usize) {
        self.0.entry(local).or_default().push(slot);
    }

    pub(super) fn peek(&self, local: Local) -> usize {
        *self.0[&local].last().expect("validated live local")
    }

    pub(super) fn take(&mut self, local: Local) -> usize {
        self.0
            .get_mut(&local)
            .and_then(Vec::pop)
            .expect("validated owned token")
    }

    pub(super) fn take_fields(&mut self, fields: &[(String, Local)]) -> Vec<(String, usize)> {
        fields
            .iter()
            .map(|(name, local)| (name.clone(), self.take(*local)))
            .collect()
    }

    pub(super) fn take_all(&mut self, locals: &[Local]) -> Vec<usize> {
        locals.iter().map(|&local| self.take(local)).collect()
    }
}

pub(super) struct Lowering<'a> {
    pub(super) record_read_sites: Slots,
    pub(super) program: &'a Program,
    pub(super) initializers: BTreeMap<Name, CodeId>,
    pub(super) codes: Interner<CodeId>,
    pub(super) globals: Interner<Name>,
    pub(super) tags: Interner<String>,
    pub(super) dictionary_fields: Interner<String>,
    pub(super) loops: Interner<String>,
    pub(super) operations: Interner<(String, String)>,
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) native_calls: Vec<ForeignCallSpec>,
    pub(super) opts: PrepareOpts,
    /// Whether plugins are linked, so their calls become bytecode.
    #[cfg_attr(
        not(feature = "vm-plugins"),
        allow(dead_code, reason = "a build without VM plugins links none")
    )]
    pub(super) plugins: bool,
    /// Whether native C FFI `ForeignCall` operations compile to `Instr::NativeFfi`.
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) native_ffi: bool,
}

/// Validates `program` and prepares an Engine register bytecode image for `entry`.
///
/// Only functions reachable from `entry` are translated. Any reachable
/// operation not supported on the Engine fails immediately with [`PrepareError`].
///
/// # Errors
/// Returns [`PrepareError::Invalid`] if memory-IR validation fails,
/// [`PrepareError::UnknownEntry`] if `entry` is not a global in `program`, or
/// [`PrepareError::Unsupported`] if a reachable operation is unsupported.
pub fn prepare(program: &Program, entry: &Name) -> Result<Prepared, PrepareError> {
    prepare_inner(program, entry, None, PrepareOpts::all(), false, true)
}

/// Validates `program` and prepares an Engine register bytecode image for `entry`
/// together with a root service layer global `root` (such as `Host.live`).
///
/// # Errors
/// Returns [`PrepareError::Invalid`] if memory-IR validation fails,
/// [`PrepareError::UnknownEntry`] if `entry` or `root` is missing, or
/// [`PrepareError::Unsupported`] if a reachable operation is unsupported.
pub fn prepare_rooted(
    program: &Program,
    entry: &Name,
    root: &Name,
) -> Result<Prepared, PrepareError> {
    prepare_inner(program, entry, Some(root), PrepareOpts::all(), false, true)
}

/// Validates `program` and prepares an Engine bytecode image with caller-selected
/// optimization passes (`opts`).
///
/// # Errors
/// Returns [`PrepareError`] if validation or preparation fails.
pub fn prepare_with_opts(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    opts: PrepareOpts,
) -> Result<Prepared, PrepareError> {
    prepare_inner(program, entry, root, opts, false, true)
}

/// Prepares `program` like [`prepare_rooted`] (or [`prepare`] without a root)
/// without fusion or `#981` passes: the base translation that Lean recomputes.
pub(crate) fn prepare_base(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
) -> Result<Prepared, PrepareError> {
    prepare_inner(program, entry, root, PrepareOpts::base(), false, false)
}

pub(super) fn apply_prepare_opts(prepared: &mut Prepared, opts: PrepareOpts, session_mode: bool) {
    if opts.closed_dict_pool {
        optimize_closed_dicts(prepared);
    }
    if opts.closure_spec {
        optimize_closure_specs(prepared, session_mode);
    }
    if opts.direct_calls {
        optimize_direct_calls(prepared, session_mode, opts.short_apply);
    }
    if opts.scalarize_calls {
        optimize_scalarized_calls(prepared, session_mode);
    }
    if opts.short_apply {
        optimize_short_applies(prepared);
    }
    if opts.owned_proj {
        optimize_owned_projections(prepared);
    }
    if opts.scalar_handlers {
        optimize_scalar_handlers(prepared, session_mode);
    }
    if opts.try_unit_arm {
        optimize_try_unit_arm(prepared, session_mode);
    }
    if opts.join_calls {
        optimize_join_calls(prepared, session_mode);
    }
    if opts.defunc_closures {
        optimize_defunc_closures(prepared);
    }
    if opts.adt_fuse {
        optimize_adt_fuse(prepared, session_mode);
    }
    if opts.list_get_fuse {
        optimize_list_get(prepared, session_mode);
    }
    if opts.hamt_get_fuse {
        optimize_hamt_get(prepared, session_mode);
    }
    if opts.adt_fuse {
        fold_bool_branches(prepared);
    }
    if opts.seq_next_fuse {
        optimize_seq_next(prepared);
    }
    if opts.dict_spec {
        optimize_dict_specs(prepared, session_mode);
    }
    if opts.match_unpack {
        optimize_match_unpack_and_ord(prepared);
        if opts.owned_proj {
            optimize_unpack_and_retag(prepared);
        }
    }
    if opts.tagged_sum_returns {
        optimize_tagged_sum_returns(prepared, session_mode);
    }
    if opts.switch_tag {
        optimize_switch_tag(prepared);
    }
    if opts.auto_arenas {
        optimize_auto_arenas(prepared);
    }
    renumber_field_sites(prepared);
    prepared.recompute_block_lengths();
    prepared.rebuild_flat_tables();
    debug_assert!(
        prepared.spec_origins.len() <= MAX_SYNTH_FUNCTIONS,
        "prepared synthesized function count {} exceeded MAX_SYNTH_FUNCTIONS ({MAX_SYNTH_FUNCTIONS})",
        prepared.spec_origins.len()
    );
}

/// The initializer of each global of `program`.
pub(super) fn initializers(program: &Program) -> BTreeMap<Name, CodeId> {
    // `collect` sorts first, and each type has a sort of its own in the browser module
    let mut initializers = BTreeMap::new();
    let globals = program.globals.iter();
    initializers.extend(globals.map(|global| (global.name.clone(), global.initializer)));
    initializers
}

/// Prepares `entry` under `opts`, with plugin calls when `plugins` are linked
/// and native C FFI calls when `native_ffi` is enabled.
#[expect(
    clippy::too_many_lines,
    reason = "single end-to-end Engine preparation driver coordinating validation, suspension opt, lowering, and bytecode opts"
)]
pub(super) fn prepare_inner(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    opts: PrepareOpts,
    plugins: bool,
    native_ffi: bool,
) -> Result<Prepared, PrepareError> {
    memory::validate_program(program).map_err(PrepareError::Invalid)?;
    let effective_program = if opts.shared_tail_resume {
        optimize_shared_suspension(program, entry, root)
    } else {
        Cow::Borrowed(program)
    };
    let program = effective_program.as_ref();
    let initializers = initializers(program);
    if !initializers.contains_key(entry) {
        return Err(PrepareError::UnknownEntry(entry.clone()));
    }
    if let Some(root_name) = root
        && !initializers.contains_key(root_name)
    {
        return Err(PrepareError::UnknownEntry(root_name.clone()));
    }
    #[cfg(target_arch = "wasm32")]
    let _ = native_ffi;
    let mut lowering = Lowering {
        record_read_sites: Slots::default(),
        program,
        initializers,
        codes: Interner::default(),
        globals: Interner::default(),
        tags: Interner::default(),
        dictionary_fields: Interner::default(),
        loops: Interner::default(),
        operations: Interner::default(),
        #[cfg(not(target_arch = "wasm32"))]
        native_calls: Vec::new(),
        opts,
        plugins,
        #[cfg(not(target_arch = "wasm32"))]
        native_ffi,
    };
    let entry_id = lowering.intern_global(entry);
    let root_id = root.map(|root_name| lowering.intern_global(root_name));
    let mut functions = Vec::new();
    while let Some(&code) = lowering.codes.values.get(functions.len()) {
        functions.push(lowering.prepare_function(code, &program.functions[&code])?);
    }
    let names = lowering.globals.values.iter();
    let globals = names
        .map(|name| lowering.codes.entries[&lowering.initializers[name]])
        .collect();
    let operations = lowering
        .operations
        .values
        .into_iter()
        .map(|(effect, op)| {
            let console_fallback = if effect == "Host.Console" {
                match op.as_str() {
                    "stdout_line" => Some(Intrinsic::PrintLine),
                    "stdout_write" => Some(Intrinsic::Host(HostPrimitive::StdoutWrite)),
                    "stderr_line" => Some(Intrinsic::Host(HostPrimitive::StderrLine)),
                    _ => None,
                }
            } else {
                None
            };
            PreparedOp {
                effect,
                op,
                console_fallback,
            }
        })
        .collect();
    let dictionary_fields = lowering.dictionary_fields.values;
    let labels = dictionary_fields.iter();
    let dictionary_label_ids = labels.map(|s| DictLabelId::intern(s)).collect();
    let mut prepared = Prepared {
        functions: functions.into(),
        record_read_sites: lowering.record_read_sites.count,
        ir_codes: lowering.codes.values,
        code_indices: lowering.codes.entries,
        globals,
        held: BTreeSet::new(),
        global_names: lowering.globals.values,
        entry: entry_id,
        root: root_id,
        tags: lowering.tags.values,
        dictionary_fields,
        dictionary_label_ids,
        loops: lowering.loops.values,
        operations,
        #[cfg(not(target_arch = "wasm32"))]
        native_calls: lowering.native_calls,
        dict_pool: Vec::new(),
        spec_origins: BTreeMap::new(),
        spec_recipes: BTreeMap::new(),
        scalar_arms: BTreeMap::new(),
        scalar_try_callees: BTreeMap::new(),
        pure_unit_arms: BTreeMap::new(),
        binary_closures: BTreeMap::new(),
        c_structs: program.c_structs.clone(),
        sole_tags: program.sole_tags.clone(),
        arena_plans: BTreeMap::new(),
        arena_report: VmArenaReport::default(),
        flat_tables: super::flat_tables::FlatPreparedTables::default(),
    };
    apply_prepare_opts(&mut prepared, opts, false);
    confirm_no_alloc(program, &mut prepared).map(|()| prepared)
}

impl Lowering<'_> {
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn intern_native_call(&mut self, spec: &ForeignCallSpec) -> usize {
        if let Some(pos) = self.native_calls.iter().position(|s| s == spec) {
            return pos;
        }
        let idx = self.native_calls.len();
        self.native_calls.push(spec.clone());
        idx
    }
    pub(super) fn intern_global(&mut self, name: &Name) -> usize {
        self.codes.intern(self.initializers[name]);
        self.globals.intern(name.clone())
    }

    pub(super) fn intern_operation(&mut self, effect: &str, op: &str) -> usize {
        self.operations.intern((effect.to_owned(), op.to_owned()))
    }

    pub(super) fn prepare_function(
        &mut self,
        code: CodeId,
        function: &memory::Function,
    ) -> Result<CompiledFunction, PrepareError> {
        let mut instructions = Vec::new();
        let mut spans = Vec::new();
        let mut slots = Slots::default();
        let mut tokens = Tokens::default();
        let debug = &self.program.debug;
        let params: Vec<usize> = function
            .params
            .iter()
            .map(|&local| {
                let slot = slots.reserve();
                tokens.bind(local, slot);
                let site = DebugSite::Param(local);
                if debug.locals.contains_key(&(code, site)) {
                    slots.hold(slot, local, Some(site));
                }
                slot
            })
            .collect();
        let mut op_index = 0usize;
        self.prepare_block(
            code,
            &function.body,
            tokens,
            &mut slots,
            &mut op_index,
            &mut instructions,
            &mut spans,
        )?;
        let (instructions, spans) = if self.opts.fuse {
            prepare_fuse::fuse(instructions, spans)
        } else {
            (instructions, spans)
        };
        let block_len = compute_block_lengths(&instructions);
        Ok(CompiledFunction {
            params,
            slots: slots.count,
            instructions,
            spans,
            reserve: None,
            block_len,
            debug: {
                let function = self.program.debug.functions.get(&code);
                let helper = self.program.debug.is_helper(code);
                FunctionDebug {
                    helper,
                    joins_caller: helper || (function.is_none() && self.opts.nameless_helpers),
                    prologue: function.and_then(|function| function.span),
                    slots: slots.named,
                }
            },
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_block(
        &mut self,
        code: CodeId,
        block: &Block,
        mut tokens: Tokens,
        slots: &mut Slots,
        op_index: &mut usize,
        instructions: &mut Vec<Instr>,
        spans: &mut Vec<Option<MemorySpan>>,
    ) -> Result<(), PrepareError> {
        for instruction in &block.instructions {
            let current_op = *op_index;
            *op_index += 1;
            let (instr, instr_span) = match instruction {
                Instruction::Let { binding, value } => {
                    let dst = slots.reserve();
                    let span = self.program.op_spans.get(&(code, current_op)).copied();
                    let instr = self.translate_operation(code, value, dst, span, &mut tokens)?;
                    tokens.bind(*binding, dst);
                    let site = DebugSite::Let(current_op);
                    if self.program.debug.locals.contains_key(&(code, site)) {
                        slots.hold(dst, *binding, Some(site));
                    } else {
                        slots.sites.remove(binding);
                    }
                    (instr, span)
                }
                Instruction::Dup(local) => {
                    let src = tokens.peek(*local);
                    let dst = slots.reserve();
                    tokens.bind(*local, dst);
                    slots.hold(dst, *local, None);
                    (Instr::Dup { src, dst }, None)
                }
                Instruction::Drop(local) => (
                    Instr::Drop {
                        src: tokens.take(*local),
                    },
                    None,
                ),
            };
            instructions.push(instr);
            spans.push(instr_span);
        }
        match &block.exit {
            Exit::Return(value) => {
                instructions.push(Instr::Return {
                    value: tokens.take(*value),
                });
                spans.push(None);
            }
            Exit::Branch {
                condition,
                then_,
                else_,
            } => {
                let condition = tokens.take(*condition);
                let branch_pc = instructions.len();
                let then_pc = branch_pc + 1;
                instructions.push(Instr::Branch {
                    condition,
                    then_pc,
                    else_pc: then_pc,
                });
                spans.push(None);
                self.prepare_block(
                    code,
                    then_,
                    tokens.clone(),
                    slots,
                    op_index,
                    instructions,
                    spans,
                )?;
                let else_pc = instructions.len();
                instructions[branch_pc] = Instr::Branch {
                    condition,
                    then_pc,
                    else_pc,
                };
                self.prepare_block(code, else_, tokens, slots, op_index, instructions, spans)?;
            }
        }
        Ok(())
    }
}
