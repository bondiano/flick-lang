//! The validation of one module among the declarations of its program.

use std::collections::BTreeSet;

use super::Validator;
use super::decls::TypeIndex;
use crate::{BUFFER_POOL_MODULE, FileId, ProgramView};

/// Validates single modules of a program against the declarations of all of
/// it, for a caller that has already validated the others.
pub struct ModuleChecker<'p> {
    program: &'p ProgramView<'p>,
    modules: BTreeSet<&'p str>,
    types: TypeIndex<'p>,
}

impl<'p> ModuleChecker<'p> {
    pub fn new(program: &'p ProgramView<'p>, external: &dyn Fn(&str) -> bool) -> Self {
        let modules: BTreeSet<_> = (program.modules.iter())
            .map(|m| m.module.name.as_str())
            .collect();
        let mut types = TypeIndex::build_view(program);
        // a host that keeps its built-in modules outside the program names them
        // external, and a module of the program's own by that name shadows it
        types.buffer_pool |= external(BUFFER_POOL_MODULE) && !modules.contains(BUFFER_POOL_MODULE);
        Self {
            program,
            modules,
            types,
        }
    }

    /// What is wrong with the module at `at` of the program, in the order
    /// [`validate_view`] tells it.
    pub fn module(
        &self,
        at: usize,
        external: &dyn Fn(&str) -> bool,
        files: &BTreeSet<FileId>,
    ) -> Vec<String> {
        let view = &self.program.modules[at];
        let module = view.module;
        let mut v = Validator {
            modules: &self.modules,
            external,
            files,
            file_map: &view.files,
            types: &self.types,
            module: &module.name,
            scope: Vec::new(),
            vars: Vec::new(),
            local_types: Vec::new(),
            var_types: Vec::new(),
            loops: Vec::new(),
            storage_regions: Vec::new(),
            storage_lambda_entry: false,
            storage_param_regions: Vec::new(),
            gadt_depth: 0,
            problems: Vec::new(),
        };
        v.check_module_decls(module);
        v.check_module_items(module);
        v.check_module_ownership(module);
        v.problems
    }
}
