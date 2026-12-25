//! Source names of functions and values for a debugger (`Program::debug`).

use std::collections::HashMap;
use std::mem;

use crate::ir::memory::{
    CodeId, DebugFunction, DebugFunctionKind, DebugLocal, DebugSite, MemorySpan, Name,
};
use crate::ir::{Pat, TypeRef};
use crate::source::Span;

use super::code_builder::{Code, NameSite};
use super::{Env, Lower};

/// The source name a unique local name stands for: lowering numbers a
/// shadowing binder `x$1`.
fn source_name(unique: &str) -> &str {
    unique.split('$').next().unwrap_or(unique)
}

/// The names of the enclosing global while a nested global is lowered.
pub(super) struct SavedOwner {
    owner: Option<Name>,
    optimize: Option<flick_ir::OptimizeMode>,
    types: HashMap<String, TypeRef>,
    entry: bool,
}

impl Lower<'_> {
    /// Names the locals the binders of `pattern` denote in `env`, and
    /// remembers the types the checker gave them.
    pub(super) fn name_binders(
        &mut self,
        pattern: &Pat,
        types: &[(String, TypeRef)],
        env: &Env,
        block: &mut Code,
    ) {
        for (name, ty) in types {
            self.debug_types.insert(name.clone(), ty.clone());
        }
        let mut binders = Vec::new();
        pattern.binders(&mut binders);
        for name in binders {
            if let Some(&local) = env.get(name) {
                block.name(local, name);
            }
        }
    }

    /// Names each local of `env` that `block` defines, such as the
    /// parameters a helper receives for its free variables.
    pub(super) fn name_env(env: &Env, block: &mut Code) {
        for (name, &local) in env {
            block.name(local, name);
        }
    }

    pub(super) fn record_debug_names(
        &mut self,
        code: CodeId,
        names: &[(NameSite, String)],
        emits: &[usize],
    ) {
        let Some(owner) = self.debug_owner.clone() else {
            return;
        };
        for (site, unique) in names {
            let site = match *site {
                NameSite::Param(local) => DebugSite::Param(local),
                NameSite::Emit(emit) => match emits.get(emit) {
                    Some(&index) => DebugSite::Let(index),
                    None => continue,
                },
            };
            let name = source_name(unique);
            if name.is_empty() {
                continue;
            }
            self.program
                .debug
                .locals
                .entry((code, site))
                .or_insert_with(|| DebugLocal {
                    name: name.to_owned(),
                    ty: self.debug_types.get(unique).map(ToString::to_string),
                });
        }
        self.program
            .debug
            .functions
            .entry(code)
            .or_insert(DebugFunction {
                name: owner,
                kind: DebugFunctionKind::Helper,
                span: None,
                result: None,
            });
    }

    /// Marks `code` as a source function rather than a generated helper.
    pub(super) fn mark_function(
        &mut self,
        code: CodeId,
        kind: DebugFunctionKind,
        span: Option<Span>,
        result: Option<TypeRef>,
    ) {
        if let Some(function) = self.program.debug.functions.get_mut(&code) {
            function.kind = kind;
            function.span = span.map(|span| MemorySpan {
                file: span.file.index(),
                start: span.start,
                end: span.end,
            });
            function.result = result.map(|ty| ty.to_string());
        }
    }

    /// Starts the body of global `owner`, whose local names are unique only
    /// within it; `entry` tells whether it is a lambda. Returns what
    /// [`Self::leave_debug_owner`] restores.
    pub(super) fn enter_debug_owner(&mut self, owner: &Name, entry: bool) -> SavedOwner {
        let optimize = self
            .sources
            .get(owner)
            .and_then(|item| item.optimize_mode());
        SavedOwner {
            optimize: mem::replace(&mut self.optimize, optimize),
            owner: self.debug_owner.replace(owner.clone()),
            types: mem::take(&mut self.debug_types),
            entry: mem::replace(&mut self.debug_entry, entry),
        }
    }

    pub(super) fn leave_debug_owner(&mut self, saved: SavedOwner) {
        self.optimize = saved.optimize;
        self.debug_owner = saved.owner;
        self.debug_types = saved.types;
        self.debug_entry = saved.entry;
    }

    /// Whether the next lambda is the function its global binds.
    pub(super) fn take_debug_entry(&mut self) -> DebugFunctionKind {
        if mem::take(&mut self.debug_entry) {
            DebugFunctionKind::Entry
        } else {
            DebugFunctionKind::Lambda
        }
    }
}
