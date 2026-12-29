//! The functions of a finished analysis, for a reader that asks the logic
//! more of them than whether each keeps its contract.

use std::collections::BTreeMap;

use super::{CheckedContract, build_spec, check_params};
use crate::logic::Program;
use crate::logic::contract::{
    Budgets, Context, ContractFailure, ContractSpec, ContractSummary, Domain, LangTypes,
    VerifiedContracts, domain,
};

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
