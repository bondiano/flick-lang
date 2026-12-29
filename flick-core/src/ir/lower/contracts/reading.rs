//! The functions of a finished analysis, for a reader that asks the logic
//! more of them than whether each keeps its contract.

use std::collections::{BTreeMap, HashSet};

use super::{
    CheckedContract, body_of, build_spec, check_admissible, check_params, hints, signature,
};
use crate::logic::contract::{
    Budgets, Closed, Context, ContractFailure, ContractSpec, ContractSummary, Domain, LangTypes,
    VerifiedContracts, admit_v2_for_module, domain, extract,
};
use crate::logic::{Def, Program, Refused};

/// By the module and name the IR has each under.
type Functions = BTreeMap<(String, String), CheckedContract>;

/// The functions of one analysis and what they are checked against: its
/// definitions, and what each contract that it verified says.
pub struct Reading<'a> {
    program: &'a dyn Program,
    lang: &'a LangTypes,
    functions: &'a Functions,
    verified: VerifiedContracts,
}

impl<'a> Reading<'a> {
    pub fn new(program: &'a dyn Program, lang: &'a LangTypes, functions: &'a Functions) -> Self {
        let mut reading = Self {
            program,
            lang,
            functions,
            verified: VerifiedContracts::new(),
        };
        for (key, function) in functions {
            if function.info.contract.is_none() {
                continue;
            }
            let kept = matches!(function.verdict, Some(Ok(_)));
            match reading.spec(key, function) {
                Ok(spec) if kept => {
                    let summary = ContractSummary::from_spec(&spec, &function.info.data);
                    reading.verified.insert_verified(summary);
                }
                _ => {
                    let (module, name) = key.clone();
                    reading.verified.mark_unverified(module, name);
                }
            }
        }
        reading
    }

    /// Whether some input meets the `require` clauses of a function, whatever
    /// its body is, or `None` for one that is not in the analysis.
    pub fn domain(&self, key: &(String, String)) -> Option<Result<Domain, ContractFailure>> {
        let function = self.functions.get(key)?;
        let context = Context {
            data: &function.info.data,
            program: self.program,
            verified: &self.verified,
            lang: self.lang,
            budgets: Budgets::default(),
        };
        let spec = check_params(&function.contract, &function.info)
            .and_then(|()| self.spec(key, function));
        Some(spec.and_then(|spec| domain(&spec, context)))
    }

    /// A function without the definitions and contracts it reaches, to be read
    /// beside that of another analysis; `revision` tells the two apart.
    pub fn closed(
        &self,
        key: &(String, String),
        revision: &str,
    ) -> Option<Result<Closed, ContractFailure>> {
        let function = self.functions.get(key)?;
        Some(self.close(key, function, revision))
    }

    fn close(
        &self,
        (module, name): &(String, String),
        function: &CheckedContract,
        revision: &str,
    ) -> Result<Closed, ContractFailure> {
        let CheckedContract { contract, info, .. } = function;
        let (program, lang, span) = (self.program, self.lang, contract.decl_span);
        check_admissible(contract, info)?;
        if program.runs_on_host(module, name) {
            let why = format!("`{name}` has `@native` code, which the domain does not admit");
            return Err(ContractFailure::Refused(Refused { span, why }));
        }
        let mut spec = signature(module, contract, info);
        spec.name.clone_from(name);
        let hints = hints(&spec.params, lang);
        let body = body_of(&function.module, contract, info, program)?;
        let body = extract(body, &hints, program, lang).map_err(ContractFailure::Refused)?;
        let summarized = HashSet::<(String, String)>::new();
        let defs = admit_v2_for_module(&[&body], Some(module), program, &summarized, lang, span)
            .map_err(ContractFailure::Refused)?;
        let mut data = info.data.clone();
        for (def, _) in defs.defs() {
            if let Def::Value { module, name } = &**def
                && let Some(helper) = self.functions.get(&(module.clone(), name.clone()))
            {
                data.extend(&helper.info.data);
            }
        }
        Closed::new(&spec, &body, &defs, &data, revision, lang)
    }

    fn spec(
        &self,
        (module, name): &(String, String),
        function: &CheckedContract,
    ) -> Result<ContractSpec, ContractFailure> {
        let CheckedContract { contract, info, .. } = function;
        let mut spec = build_spec(module, contract, info, self.program, self.lang)?;
        spec.name.clone_from(name);
        Ok(spec)
    }
}
