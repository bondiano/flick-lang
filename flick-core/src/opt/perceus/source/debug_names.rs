//! Source names of functions and values for a debugger (`Program::debug`).

use std::collections::{BTreeMap, HashMap};
use std::mem;

use crate::ir::memory::{
    Block, CellLayout, CodeId, CodeIdentity, DebugFunction, DebugFunctionKind, DebugLocal,
    DebugSite, Exit, GlobalType, Instruction, Local, LocalFact, MemorySpan, Name, Operation,
    TypedFunctionSig, TypedParam, ValueRep,
};
use crate::ir::{Pat, TypeRef};
use crate::source::Span;

use super::code_builder::{Code, NameSite};
use super::{Env, Lower};

/// Sidecar collector populated when lowering into a [`flick_ir::memory::TypedMemoryProgram`].
#[derive(Default)]
#[cfg_attr(test, derive(PartialEq))]
pub(super) struct TypedCollector {
    pub(super) global_types: Vec<GlobalType>,
    pub(super) signatures: BTreeMap<CodeId, TypedFunctionSig>,
    pub(super) code_identities: BTreeMap<CodeId, CodeIdentity>,
    pub(super) local_facts: BTreeMap<(CodeId, Local), LocalFact>,
    owner_ordinals: HashMap<Name, u32>,
}

impl TypedCollector {
    /// The type of the global `name`, which is lowered once.
    pub(super) fn record_global_type(&mut self, name: Name, ty: TypeRef) {
        self.global_types.push(GlobalType { name, ty });
    }

    /// Adds what a definition collected whose codes start at `base`.
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn add(&mut self, definition: Self, base: CodeId) {
        let Self {
            global_types,
            signatures,
            code_identities,
            local_facts,
            owner_ordinals,
        } = definition;
        self.global_types.extend(global_types);
        (self.signatures).extend(signatures.into_iter().map(|(code, sig)| (code + base, sig)));
        (self.code_identities)
            .extend((code_identities.into_iter()).map(|(code, identity)| (code + base, identity)));
        (self.local_facts).extend(
            (local_facts.into_iter()).map(|((code, local), fact)| ((code + base, local), fact)),
        );
        self.owner_ordinals.extend(owner_ordinals);
    }

    fn next_ordinal(&mut self, owner: &Name) -> u32 {
        let entry = self.owner_ordinals.entry(owner.clone()).or_insert(0);
        let ordinal = *entry;
        *entry = entry.saturating_add(1);
        ordinal
    }
}

fn operation_rep_layout(op: &Operation) -> (ValueRep, Option<CellLayout>) {
    match op {
        Operation::Construct { rep, layout, .. }
        | Operation::ConstructWithDicts { rep, layout, .. } => (*rep, layout.clone()),
        Operation::Record { rep, .. } | Operation::Project { rep, .. } => (*rep, None),
        Operation::UnboxBorrow { .. } | Operation::UnboxConsume { .. } => {
            (ValueRep::Aggregate, None)
        }
        _ => (ValueRep::Cell, None),
    }
}

fn preorder_let_at(block: &Block, target: usize) -> Option<(Local, &Operation)> {
    let mut stack = vec![block];
    let mut index = 0usize;
    while let Some(current) = stack.pop() {
        for instr in &current.instructions {
            if index == target {
                return match instr {
                    Instruction::Let { binding, value } => Some((*binding, value)),
                    Instruction::Dup(_) | Instruction::Drop(_) => None,
                };
            }
            index += 1;
        }
        if let Exit::Branch { then_, else_, .. } = &current.exit {
            stack.push(else_);
            stack.push(then_);
        }
    }
    None
}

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
            let debug_site = match *site {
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
            let checked_ty = self.debug_types.get(unique).cloned();
            self.program
                .debug
                .locals
                .entry((code, debug_site))
                .or_insert_with(|| DebugLocal {
                    name: name.to_owned(),
                    ty: checked_ty.as_ref().map(ToString::to_string),
                });
            if let Some(collector) = &mut self.typed {
                let local_and_rep = match *site {
                    NameSite::Param(local) => Some((local, ValueRep::Cell, None)),
                    NameSite::Emit(emit) => emits.get(emit).and_then(|&idx| {
                        self.program
                            .functions
                            .get(&code)
                            .and_then(|func| preorder_let_at(&func.body, idx))
                            .map(|(binding, op)| {
                                let (rep, layout) = operation_rep_layout(op);
                                (binding, rep, layout)
                            })
                    }),
                };
                if let Some((local, rep, layout)) = local_and_rep {
                    collector
                        .local_facts
                        .entry((code, local))
                        .or_insert_with(|| LocalFact {
                            name: Some(name.to_owned()),
                            ty: checked_ty,
                            rep,
                            layout,
                        });
                }
            }
        }
        self.program
            .debug
            .functions
            .entry(code)
            .or_insert(DebugFunction {
                name: owner.clone(),
                kind: DebugFunctionKind::Helper,
                span: None,
                result: None,
            });
        if let Some(collector) = &mut self.typed {
            let ordinal = collector.next_ordinal(&owner);
            collector
                .code_identities
                .entry(code)
                .or_insert(CodeIdentity {
                    owner,
                    kind: DebugFunctionKind::Helper,
                    ordinal,
                    span: None,
                });
            if let Some(func) = self.program.functions.get(&code) {
                let params = func
                    .params
                    .iter()
                    .map(|&local| {
                        let fact = collector.local_facts.get(&(code, local));
                        TypedParam {
                            local,
                            name: fact.and_then(|f| f.name.clone()),
                            ty: fact.and_then(|f| f.ty.clone()),
                            rep: fact.map_or(ValueRep::Cell, |f| f.rep),
                        }
                    })
                    .collect();
                collector
                    .signatures
                    .entry(code)
                    .or_insert(TypedFunctionSig {
                        params,
                        result: None,
                        result_rep: ValueRep::Cell,
                    });
            }
        }
    }

    /// Marks `code` as a source function rather than a generated helper.
    pub(super) fn mark_function(
        &mut self,
        code: CodeId,
        kind: DebugFunctionKind,
        span: Option<Span>,
        result: Option<TypeRef>,
    ) {
        let memory_span = span.map(|span| MemorySpan {
            file: span.file.index(),
            start: span.start,
            end: span.end,
        });
        if let Some(function) = self.program.debug.functions.get_mut(&code) {
            function.kind = kind;
            function.span = memory_span;
            function.result = result.as_ref().map(ToString::to_string);
        }
        if let Some(collector) = &mut self.typed {
            if let Some(identity) = collector.code_identities.get_mut(&code) {
                identity.kind = kind;
                identity.span = memory_span;
            }
            if let Some(sig) = collector.signatures.get_mut(&code) {
                sig.result = result;
            }
        }
    }

    /// Starts the body of global `owner`, whose local names are unique only
    /// within it; `entry` tells whether it is a lambda. Returns what
    /// [`Self::leave_debug_owner`] restores.
    pub(super) fn enter_debug_owner(&mut self, owner: &Name, entry: bool) -> SavedOwner {
        #[cfg(not(target_arch = "wasm32"))]
        {
            // so do the names the rewrites of its body add
            if let Some(fuse) = &mut self.list_fuse {
                fuse.fresh = 0;
            }
            if let Some(sessions) = &mut self.transient_sessions {
                sessions.fresh = 0;
            }
        }
        let optimize = self
            .cx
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
