//! Whether a program with new parts in it still ends.

use std::collections::{HashMap, HashSet};

use flick_backend_support::reach::{self, Key};
use flick_ir::{Expr, ItemKind, Module};

use super::Stale;

/// The program with all its new parts.
///
/// A new part is equal to the old one in the old program, with the values that
/// the functions it calls have there. They keep these values when none of them
/// reaches the function that the part stands in. So this is asked here, of the
/// program in which the parts stand together: two of them can call each other.
pub(super) struct After<'a> {
    modules: Vec<&'a Module>,
    index: HashMap<Key, (usize, usize)>,
}

impl<'a> After<'a> {
    /// The modules `old`, with `new` in place of those that have their names.
    pub fn new(old: &'a [Module], new: &'a [Module]) -> Self {
        let module = |ir: &'a Module| new.iter().find(|new| new.name == ir.name).unwrap_or(ir);
        let modules: Vec<_> = old.iter().map(module).collect();
        let index = reach::index(&modules);
        Self { modules, index }
    }

    /// Whether `part` may stand in `function` of `module`.
    ///
    /// # Errors
    ///
    /// When it reaches that function.
    pub fn allows(&self, (module, function): (&str, &str), part: &Expr) -> Result<(), Stale> {
        let owner = self.index.get(&(module.to_owned(), function.to_owned()));
        let owner = owner.ok_or(Stale::Region)?;
        // what an item names is found in one place: here the part is all of it
        let mut item = self.modules[owner.0].items[owner.1].clone();
        let ItemKind::Value { body, .. } = &mut item.kind else {
            return Err(Stale::Region);
        };
        *body = part.clone();
        let mut named = Vec::new();
        reach::uses(&item, &mut named);
        let (reached, _) = reach::reachable(&self.modules, &self.index, &named);
        if reached.contains(owner) {
            return Err(Stale::Recursive);
        }
        Ok(())
    }

    /// Whether `module` can start after all that it names.
    ///
    /// # Errors
    ///
    /// When one of them needs `module`.
    pub fn starts(&self, module: &str) -> Result<(), Stale> {
        let modules = self.modules.iter().map(|ir| (ir.name.as_str(), *ir));
        let modules: HashMap<&str, &Module> = modules.collect();
        let mut needed = HashSet::new();
        let mut pending = vec![module];
        while let Some(at) = pending.pop() {
            let Some(ir) = modules.get(at) else { continue };
            ir.each_referenced_module(&mut |name| {
                if let Some((&name, _)) = modules.get_key_value(name)
                    && name != at
                    && needed.insert(name)
                {
                    pending.push(name);
                }
            });
        }
        if needed.contains(module) {
            return Err(Stale::Cycle);
        }
        Ok(())
    }
}
