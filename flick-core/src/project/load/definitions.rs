//! What one analysis settled of the functions of a project, for a reader that
//! compares them with those of another analysis. Two of them share nothing,
//! also when their modules, functions and files have the same names.

use std::collections::{BTreeMap, HashSet};
use std::path::PathBuf;

use flick_ir::{Expr, InstanceInfo, Item, ItemKind, TypeDecl};

#[cfg(feature = "native-project")]
use super::host_files::HostFiles;
use super::{Compilation, Mode, Project, TargetOverride, run_in, stages_by_class};
use crate::diagnostics::{Diagnostic, Severity};
use crate::ir::{self, CheckedContract, ProofLookup, Reading, lang_types};
use crate::logic::Program;
use crate::logic::contract::{LangTypes, declaration};
use crate::project::Host;
use crate::project::builtins::{BuiltinModules, builtin_bundle_of};
use crate::source::SourceMap;

/// The checked definitions of a project without errors. As a [`Program`] it
/// finds the definition a name had in this analysis.
pub struct Definitions {
    /// Every module of the project and its libraries, with its bodies, types
    /// and package.
    pub compilation: Compilation,
    pub(in crate::project) builtins: &'static BuiltinModules,
    /// By the module and name the IR has them under.
    functions: BTreeMap<(String, String), CheckedContract>,
    contracted: HashSet<(String, String)>,
    /// Of the library this analysis ran with, which a reader may have left.
    pub(in crate::project) lang: LangTypes,
    #[cfg(feature = "native-project")]
    pub(in crate::project) host_files: HostFiles,
}

/// Checks `roots` as [`super::prove_for`] does and keeps what it settled. A
/// contract that is not verified is no error of the project: its verdict says
/// why. Without definitions the diagnostics have the errors.
pub fn definitions(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    target: Option<&TargetOverride>,
) -> (Vec<Diagnostic>, Option<Definitions>) {
    let output = run_in(
        host,
        sources,
        project,
        roots,
        Mode::Evidence,
        None,
        None,
        target,
    );
    let diagnostics = output.diagnostics;
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return (diagnostics, None);
    }
    let stages = stages_by_class(host, project, target.and_then(|t| t.rt));
    let mut definitions = Definitions {
        #[cfg(feature = "native-project")]
        host_files: HostFiles::read(host, &output.compilation),
        compilation: output.compilation,
        builtins: builtin_bundle_of(stages),
        functions: BTreeMap::new(),
        contracted: HashSet::new(),
        lang: lang_types(),
    };
    definitions.contracted = (output.contracted.iter())
        .filter_map(|(module, name)| definitions.key(module, name))
        .collect();
    definitions.functions = (output.contracts.into_iter())
        .filter_map(|c| Some((definitions.key(&c.module, &c.info.name)?, c)))
        .collect();
    (diagnostics, Some(definitions))
}

impl Definitions {
    /// Whether the function is declared with a contract, also one that this
    /// analysis did not verify.
    pub fn has_contract(&self, module: &str, name: &str) -> bool {
        self.key(module, name)
            .is_some_and(|key| self.contracted.contains(&key))
    }

    /// The contract of a function, with a verdict if a root selected its module.
    pub fn contract(&self, module: &str, name: &str) -> Option<&CheckedContract> {
        self.function(module, name)
            .filter(|function| function.info.contract.is_some())
    }

    /// A function as the logic reads it. Without a contract it has no clause.
    pub fn function(&self, module: &str, name: &str) -> Option<&CheckedContract> {
        self.functions.get(&self.key(module, name)?)
    }

    /// Its functions as the logic reads them.
    pub fn reading(&self) -> Reading<'_> {
        Reading::new(self, &self.lang, &self.functions)
    }

    /// The names of the functions that `module` of the IR has the logic read.
    #[cfg(feature = "native-project")]
    pub(in crate::project) fn functions_of(&self, module: &str) -> impl Iterator<Item = &str> {
        let own = self.functions.keys().filter(move |(m, _)| m == module);
        own.map(|(_, name)| &**name)
    }

    /// The module and name the IR has it under.
    pub(in crate::project) fn key(&self, module: &str, name: &str) -> Option<(String, String)> {
        let (ir, name) = self.home(module, name)?;
        Some((ir.name.clone(), name))
    }

    /// The IR that has `name` of `module`, and its name there: the IR of a
    /// file has the definitions of its inline modules, as `Inner$name`.
    fn home(&self, module: &str, name: &str) -> Option<(&ir::Module, String)> {
        let own = self.compilation.modules.iter().map(|m| &*m.ir);
        if let Some(ir) = own
            .chain(&self.builtins.modules)
            .find(|ir| ir.name == module)
        {
            return Some((ir, name.to_owned()));
        }
        let (parent, inner) = module.rsplit_once('.')?;
        self.home(parent, &format!("{inner}${name}"))
    }

    fn find(&self, kind: ProofLookup, module: &str, name: &str) -> Option<&Item> {
        let (ir, name) = self.home(module, name)?;
        kind.find(ir, &ir.name, &name)
    }
}

impl Program for Definitions {
    fn item(&self, module: &str, name: &str) -> Option<&Item> {
        self.find(ProofLookup::Value, module, name)
    }

    fn instance(&self, module: &str, name: &str) -> Option<(&InstanceInfo, &[(String, Expr)])> {
        match &self.find(ProofLookup::Instance, module, name)?.kind {
            ItemKind::Instance { info, methods } => Some((info, methods)),
            _ => None,
        }
    }

    fn data(&self, module: &str, name: &str) -> Result<&TypeDecl, String> {
        match self.home(module, name) {
            Some((ir, name)) => declaration(Some(ir), &name),
            None => declaration(None, name),
        }
    }

    fn runs_on_host(&self, module: &str, name: &str) -> bool {
        let Some(key) = self.key(module, name) else {
            return false;
        };
        if let Some(function) = self.functions.get(&key) {
            return function.info.native;
        }
        let modules = self
            .builtins
            .modules
            .iter()
            .zip(&self.builtins.alternatives);
        modules
            .filter(|(module, _)| module.name == key.0)
            .flat_map(|(_, alternatives)| alternatives)
            .any(|alternative| alternative.replaces(&key.1))
    }
}
