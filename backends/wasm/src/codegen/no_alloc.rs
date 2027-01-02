//! The proof behind `@no_alloc`: the emitted code of a function, with all it
//! calls, never reaches the allocator. It reads the instructions that are
//! written to the module, so whatever a pass or a helper added is covered.

use std::collections::{BTreeMap, VecDeque};
use std::iter;

use flick_backend_support::names::source_name;
use flick_ir::Span;
use wasm_encoder::Instruction as I;

use super::module::Generator;
use super::{CodegenError, Result};

/// What an instruction can do about memory, as far as the proof cares.
#[derive(Clone, Copy)]
pub(super) enum Step {
    Call(u32),
    Indirect,
    Grow,
}

impl Step {
    pub(super) fn of(instruction: &I<'static>) -> Option<Self> {
        match instruction {
            I::Call(index) | I::ReturnCall(index) => Some(Self::Call(*index)),
            I::CallIndirect { .. } | I::ReturnCallIndirect { .. } => Some(Self::Indirect),
            I::MemoryGrow(_) => Some(Self::Grow),
            _ => None,
        }
    }
}

/// How the walk came to a function: its caller, and the expression of the
/// checked function the way starts at.
type Reached = BTreeMap<u32, (u32, Option<Span>)>;

impl Generator<'_> {
    /// Confirms every `@no_alloc` of the program, or names the first call
    /// chain that may allocate. Each specialized copy is checked on its own,
    /// with the adapter that a host enters it by when it is exported.
    pub(super) fn confirm_no_alloc(&self) -> Result<()> {
        for module in &self.program.modules {
            for demand in &module.exports.no_alloc {
                for (symbol, def) in &self.spec.definitions {
                    if def.source.0 != module.name || def.source.1 != demand.item {
                        continue;
                    }
                    let root = match self.direct.get(symbol) {
                        Some(&(direct, _)) => direct,
                        None => self.defined(symbol, def.span)?,
                    };
                    let adapters = (self.spec.roots.iter())
                        .filter(|(_, exported)| *exported == symbol)
                        .filter_map(|((module, name), _)| {
                            self.exports.get(&format!("{module}.{name}")).copied()
                        });
                    for entry in iter::once(root).chain(adapters) {
                        if let Some((at, why)) = self.allocation(entry) {
                            return Err(CodegenError::no_alloc(
                                at.unwrap_or(demand.span),
                                format!(
                                    "`{}` is marked `@no_alloc`, but {why}",
                                    source_name(&demand.item)
                                ),
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// The shortest way from the function `root` to an allocation, or to code
    /// this backend cannot see into, and the expression of `root` it starts at.
    fn allocation(&self, root: u32) -> Option<(Option<Span>, String)> {
        let mut reached = Reached::from([(root, (root, None))]);
        let mut pending = VecDeque::from([root]);
        while let Some(index) = pending.pop_front() {
            let entered = reached[&index].1;
            if index == self.alloc {
                return Some((entered, self.chain(&reached, index, "allocates memory")));
            }
            if (index as usize) < self.import_names.len() {
                let why = "calls a host function, which may allocate";
                return Some((entered, self.chain(&reached, index, why)));
            }
            for &(step, at) in &self.slots[index as usize].steps {
                let site = if index == root { at } else { entered };
                let why = match step {
                    Step::Call(target) => {
                        reached.entry(target).or_insert_with(|| {
                            pending.push_back(target);
                            (index, site)
                        });
                        continue;
                    }
                    Step::Indirect => "applies a function value, whose code may allocate",
                    Step::Grow => "grows memory",
                };
                return Some((site, self.chain(&reached, index, why)));
            }
        }
        None
    }

    /// The Flick functions on the way from the root to `last`, then `why`.
    /// Runtime helpers have no name in the program and are left out.
    fn chain(&self, reached: &Reached, last: u32, why: &str) -> String {
        let mut at = last;
        let mut names: Vec<String> = self.function_name(at).into_iter().collect();
        while reached[&at].0 != at {
            at = reached[&at].0;
            names.extend(self.function_name(at));
        }
        names.reverse();
        names.dedup();
        let names: Vec<String> = names.iter().map(|name| format!("`{name}`")).collect();
        let which = if names.len() > 1 { ", which" } else { "" };
        let names = match &names[..] {
            [] => "its export adapter".to_owned(),
            names => names.join(" calls "),
        };
        format!("{names}{which} {why}")
    }

    /// The Flick name of the function at `index`: both the direct body of a
    /// definition and its curried value carry it.
    fn function_name(&self, index: u32) -> Option<String> {
        (self.spec.definitions.iter())
            .find(|(symbol, _)| {
                self.direct
                    .get(*symbol)
                    .is_some_and(|&(direct, _)| direct == index)
                    || self.definitions.get(*symbol) == Some(&index)
            })
            .map(|(_, def)| source_name(&def.source.1).to_owned())
    }
}
