//! Human-readable disassembly of prepared tier-1 VM bytecode.
//!
//! Renders each compiled function with explicit annotations for:
//! - intra-block peephole fused instructions (`[fused: ...]`)
//! - native-region lowering candidates (`[native-region: candidate]`,
//!   `[native-region: loop-candidate]`, `[native-region: vm-only (...)]`, and
//!   per-loop `[native-region: loop]`)
//! - folded session/stdlib functions behind `… N lines of session code` when
//!   disassembling a single REPL phrase.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;

use flick_core::ir::memory::Name;

use super::disasm_instr::format_instr;
use super::opcode::{CompiledFunction, Instr, Prepared};

/// Controls whether disassembly includes all prepared functions or folds
/// non-phrase functions behind a summary marker.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DisasmScope {
    /// Emit only functions belonging to `phrase_module`, folding other functions.
    PhraseOnly,
    /// Emit every prepared function in the bytecode image.
    All,
}

/// Native-region classification for a prepared tier-1 function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum NativeRegion {
    Candidate,
    LoopCandidate,
    VmOnly(&'static str),
}

impl Prepared {
    pub(super) fn entry_code(&self) -> usize {
        self.globals[self.entry]
    }

    pub(super) fn root_code(&self) -> Option<usize> {
        self.root.map(|global| self.globals[global])
    }

    /// Disassembles this prepared tier-1 bytecode image for `phrase_module`.
    #[must_use]
    pub fn disassemble(&self, phrase_module: &str, scope: DisasmScope) -> String {
        disassemble(self, phrase_module, scope)
    }
}

/// Disassembles `prepared` for `phrase_module` according to `scope`.
#[must_use]
pub fn disassemble(prepared: &Prepared, phrase_module: &str, scope: DisasmScope) -> String {
    let global_owners = collect_global_owners(prepared);
    let phrase_codes = collect_phrase_codes(prepared, phrase_module, &global_owners);
    let regions: Vec<NativeRegion> = prepared
        .functions
        .iter()
        .map(classify_native_region)
        .collect();

    let mut session_blocks = Vec::new();
    let mut phrase_blocks = Vec::new();
    for (idx, func) in prepared.functions.iter().enumerate() {
        let block = format_function(
            prepared,
            idx,
            func,
            global_owners.get(&idx).copied(),
            &regions,
        );
        if phrase_codes.contains(&idx) {
            phrase_blocks.push(block);
        } else {
            session_blocks.push(block);
        }
    }

    let mut out = String::new();
    match scope {
        DisasmScope::All => {
            for (idx, func) in prepared.functions.iter().enumerate() {
                if !out.is_empty() {
                    out.push('\n');
                }
                let block = format_function(
                    prepared,
                    idx,
                    func,
                    global_owners.get(&idx).copied(),
                    &regions,
                );
                out.push_str(&block);
            }
        }
        DisasmScope::PhraseOnly => {
            let folded_lines = count_folded_lines(&session_blocks);
            if folded_lines > 0 {
                let unit = if folded_lines == 1 { "line" } else { "lines" };
                let _ = writeln!(out, "… {folded_lines} {unit} of session code");
            }
            for block in &phrase_blocks {
                if !out.is_empty() {
                    out.push('\n');
                }
                out.push_str(block);
            }
        }
    }
    out
}

pub(super) fn count_folded_lines(blocks: &[String]) -> usize {
    if blocks.is_empty() {
        return 0;
    }
    let body_lines: usize = blocks.iter().map(|b| b.lines().count()).sum();
    body_lines + blocks.len().saturating_sub(1)
}

pub(super) fn collect_global_owners(prepared: &Prepared) -> BTreeMap<usize, &Name> {
    let mut owners = BTreeMap::new();
    for (g_idx, &code_idx) in prepared.globals.iter().enumerate() {
        if let Some(name) = prepared.global_names.get(g_idx) {
            owners.entry(code_idx).or_insert(name);
        }
    }
    owners
}

pub(super) fn collect_phrase_codes(
    prepared: &Prepared,
    phrase_module: &str,
    global_owners: &BTreeMap<usize, &Name>,
) -> BTreeSet<usize> {
    let other_global_codes: BTreeSet<usize> = global_owners
        .iter()
        .filter(|(_, name)| name.module != phrase_module)
        .map(|(&code, _)| code)
        .collect();

    let mut phrase_codes = BTreeSet::new();
    let mut queue = VecDeque::new();
    for (g_idx, &code_idx) in prepared.globals.iter().enumerate() {
        if let Some(name) = prepared.global_names.get(g_idx)
            && name.module == phrase_module
            && phrase_codes.insert(code_idx)
        {
            queue.push_back(code_idx);
        }
    }

    if phrase_codes.is_empty() {
        let entry_code = prepared.entry_code();
        phrase_codes.insert(entry_code);
        queue.push_back(entry_code);
    }

    while let Some(code_idx) = queue.pop_front() {
        let Some(func) = prepared.functions.get(code_idx) else {
            continue;
        };
        for instr in &func.instructions {
            if let Instr::ClosureSpec {
                base_code,
                spec_code,
                ..
            } = instr
            {
                for &target in &[base_code, spec_code] {
                    if !other_global_codes.contains(target) && phrase_codes.insert(*target) {
                        queue.push_back(*target);
                    }
                }
                continue;
            }
            if let Instr::GuardInlined {
                callee: Some((_, expected_code)),
                ..
            } = instr
            {
                if !other_global_codes.contains(expected_code)
                    && phrase_codes.insert(*expected_code)
                {
                    queue.push_back(*expected_code);
                }
                continue;
            }
            if let Some(target) = direct_code_ref(instr)
                && !other_global_codes.contains(&target)
                && phrase_codes.insert(target)
            {
                queue.push_back(target);
            }
        }
    }
    phrase_codes
}

pub(super) const fn direct_code_ref(instr: &Instr) -> Option<usize> {
    match instr {
        Instr::Closure { code, .. }
        | Instr::ClosureSpec {
            spec_code: code, ..
        }
        | Instr::Call { code, .. }
        | Instr::TailCall { code, .. }
        | Instr::Loop { code, .. }
        | Instr::FunctionBoundary { code, .. }
        | Instr::Task { code, .. }
        | Instr::Within { code, .. }
        | Instr::WithOwnerEvidence { code, .. }
        | Instr::GenerateStrict { code, .. }
        | Instr::GenerateLazy { code, .. } => Some(*code),
        _ => None,
    }
}

pub(super) fn classify_native_region(func: &CompiledFunction) -> NativeRegion {
    let mut has_loop = false;
    for instr in &func.instructions {
        if matches!(instr, Instr::Loop { .. }) {
            has_loop = true;
        }
        if let Some(reason) = vm_only_reason(instr) {
            return NativeRegion::VmOnly(reason);
        }
    }
    if has_loop {
        NativeRegion::LoopCandidate
    } else {
        NativeRegion::Candidate
    }
}

const fn vm_only_reason(instr: &Instr) -> Option<&'static str> {
    match instr {
        Instr::Handle { .. }
        | Instr::Perform { .. }
        | Instr::PerformScalar { .. }
        | Instr::EffectExit { .. }
        | Instr::EffectCatchDefect { .. }
        | Instr::Try { .. } => Some("effects"),
        Instr::Task { .. } | Instr::Await { .. } | Instr::AsyncOp { .. } => Some("async"),
        Instr::HostIntrinsic { .. } | Instr::HostService { .. } | Instr::Cli { .. } => Some("host"),
        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { .. } => Some("host"),
        #[cfg(feature = "vm-plugins")]
        Instr::Plugin { .. } => Some("host"),
        Instr::ScopeRun { .. }
        | Instr::ScopeCurrent { .. }
        | Instr::ScopeAddFinalizer { .. }
        | Instr::ScopeAddFinalizerExit { .. }
        | Instr::ScopeAddClose { .. }
        | Instr::AcquireRelease { .. }
        | Instr::Bracket { .. }
        | Instr::Uninterruptible { .. } => Some("scopes"),
        Instr::LayerSucceed { .. }
        | Instr::LayerMerge { .. }
        | Instr::LayerRun { .. }
        | Instr::LayerOp { .. } => Some("layers"),
        Instr::GenerateStrict { .. } | Instr::GenerateLazy { .. } | Instr::Yield { .. } => {
            Some("generators")
        }
        Instr::LazyMake { .. } | Instr::LazyForce { .. } => Some("lazy"),
        Instr::ArenaMake { .. }
        | Instr::ArenaAlloc { .. }
        | Instr::ArenaGet { .. }
        | Instr::Within { .. }
        | Instr::WithOwnerEvidence { .. }
        | Instr::ReadOwnerEvidence { .. } => Some("regions"),
        _ => None,
    }
}

pub(super) fn format_function(
    prepared: &Prepared,
    idx: usize,
    func: &CompiledFunction,
    owner: Option<&Name>,
    regions: &[NativeRegion],
) -> String {
    let mut out = String::new();
    let params = func
        .params
        .iter()
        .map(|slot| format!("r{slot}"))
        .collect::<Vec<_>>()
        .join(", ");
    let region_marker = match regions[idx] {
        NativeRegion::Candidate => "; [native-region: candidate]".to_owned(),
        NativeRegion::LoopCandidate => "; [native-region: loop-candidate]".to_owned(),
        NativeRegion::VmOnly(reason) => format!("; [native-region: vm-only ({reason})]"),
    };
    let name_tag = owner.map_or_else(String::new, |name| {
        format!(" <{}.{}>", name.module, name.name)
    });
    let _ = writeln!(
        out,
        "fn f{idx}{name_tag}({params}) [slots={}] {region_marker}",
        func.slots
    );
    for (pc, instr) in func.instructions.iter().enumerate() {
        let line = format_instr(prepared, instr, regions);
        let _ = writeln!(out, "  {pc:04}: {line}");
    }
    out
}
