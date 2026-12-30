//! The functions of a finished analysis, for a reader that asks the logic
//! more of them than whether each keeps its contract.

use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;

use flick_ir::ItemKind;

use super::{
    CheckedContract, LoweredContract, body_of, build_spec, check_admissible, check_params, hints,
    signature,
};
use crate::logic::contract::{
    AdmittedV2, Breach, Budgets, Closed, Context, ContractFailure, ContractSpec, ContractSummary,
    Domain, LangTypes, Term, TermKind, Value, Verdict, VerifiedContracts, admit_v2_for_module,
    assume, breach, domain, extract, meets, nameless, prove,
};
use crate::logic::{self, Data, Def, Program, Refused};
use crate::source::{FileId, Span};

#[cfg(all(test, feature = "native-project"))]
pub(super) mod replayed;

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

    /// What the logic has of a function. It has none of the host, and of a
    /// built-in module only what others call.
    fn function(&self, key: &(String, String)) -> Result<&'a CheckedContract, ContractFailure> {
        let (module, name) = key;
        self.functions.get(key).ok_or_else(|| {
            let item = self.program.item(module, name);
            let span = item.map_or(Span::new(FileId::default(), 0, 0), |item| item.span);
            let why = match item.map(|item| &item.kind) {
                Some(ItemKind::Value { .. }) => {
                    format!("`{name}` is of the built-in `{module}`, and only a call of it is read")
                }
                _ => format!("`{name}` is foreign code, which the domain does not admit"),
            };
            ContractFailure::Refused(Refused { span, why })
        })
    }

    /// The contract that a function declares, if it has one.
    pub fn clauses(&self, key: &(String, String)) -> Option<&'a LoweredContract> {
        let declared = |f: &&CheckedContract| f.info.contract.is_some();
        self.functions
            .get(key)
            .filter(declared)
            .map(|f| &f.contract)
    }

    /// Whether some input meets the `require` clauses of a function, whatever
    /// its body is.
    pub fn domain(&self, key: &(String, String)) -> Result<Domain, ContractFailure> {
        let function = self.function(key)?;
        let spec = self.spec(key, function)?;
        domain(&spec, self.context(&function.info.data))
    }

    /// Whether a function keeps its own contract. One without a contract has
    /// to give a value for all arguments.
    pub fn own(&self, key: &(String, String)) -> Verdict<Breach> {
        let kept = self.function(key).and_then(|f| self.kept(key, f));
        kept.unwrap_or_else(|why| Verdict::of(Err(why), |_| None))
    }

    /// Whether the independent checker accepts that a function allows the
    /// arguments `input`.
    pub fn allows(&self, key: &(String, String), input: &[Value]) -> bool {
        (self.functions.get(key)).is_some_and(|function| {
            (self.spec(key, function))
                .is_ok_and(|spec| meets(&spec, input, self.context(&function.info.data)))
        })
    }

    fn kept(
        &self,
        key: &(String, String),
        function: &CheckedContract,
    ) -> Result<Verdict<Breach>, ContractFailure> {
        check_admissible(&function.contract, &function.info)?;
        let spec = self.spec(key, function)?;
        let context = self.context(&function.info.data);
        let result = match &function.verdict {
            Some(verdict) => verdict.as_ref().map(|_| ()).map_err(Clone::clone),
            None => prove(&spec, &self.body(function, &spec)?, context),
        };
        Ok(Verdict::of(result, |found| {
            let body = self.closed(key, "own").ok()?;
            breach(&spec, found, &body, context)
        }))
    }

    fn context<'b>(&'b self, data: &'b Data) -> Context<'b> {
        Context {
            data,
            program: self.program,
            verified: &self.verified,
            lang: self.lang,
            budgets: Budgets::default(),
        }
    }

    /// A function without the definitions and contracts it reaches, to be read
    /// beside that of another analysis; `revision` tells the two apart.
    pub fn closed(
        &self,
        key: &(String, String),
        revision: &str,
    ) -> Result<Closed, ContractFailure> {
        let function = self.function(key)?;
        let CheckedContract { contract, info, .. } = function;
        check_admissible(contract, info)?;
        let (module, name) = key;
        if self.program.runs_on_host(module, name) {
            let why = format!("`{name}` has `@native` code, which the domain does not admit");
            let span = contract.decl_span;
            return Err(ContractFailure::Refused(Refused { span, why }));
        }
        let mut spec = signature(module, contract, info);
        spec.name.clone_from(name);
        self.close(&spec, &self.body(function, &spec)?, function, revision)
    }

    /// The names of the parameters of a function, to be told apart in a report.
    pub fn parameters(&self, key: &(String, String)) -> Vec<String> {
        self.functions.get(key).map_or_else(Vec::new, |function| {
            signature(&key.0, &function.contract, &function.info).parameters()
        })
    }

    /// The `require` clauses of a function over its parameters, each on its
    /// own as [`Self::closed`] makes its body. A failure if some input that
    /// `given` and the clauses before it allow reaches arithmetic of a helper,
    /// or a call outside the contract of the function called: a clause is read
    /// over the integers, and there the program may have another value.
    pub fn required(
        &self,
        key: &(String, String),
        given: &[Closed],
        revision: &str,
    ) -> Result<Vec<Closed>, ContractFailure> {
        let function = self.function(key)?;
        let spec = self.spec(key, function)?;
        self.separate(spec, function, given, revision)
    }

    /// The same of its `ensure` clauses. They have one more parameter, the
    /// result: it is any value of its type, also one that no body returns.
    pub fn promised(
        &self,
        key: &(String, String),
        given: &[Closed],
        revision: &str,
    ) -> Result<Vec<Closed>, ContractFailure> {
        let function = self.function(key)?;
        let mut spec = self.spec(key, function)?;
        let result = nameless(spec.params.len());
        let of_result = |(promise, span): (Term, Span)| {
            let applied = TermKind::App {
                func: Rc::new(promise),
                arg: Rc::new(Term::new(TermKind::Var(result.clone()), span)),
                arg_first: false,
            };
            (Term::new(applied, span), span)
        };
        spec.requires = spec.ensures.drain(..).map(of_result).collect();
        spec.params.push((result, spec.result_ty.clone()));
        self.separate(spec, function, given, revision)
    }

    /// Each clause that `spec` requires.
    fn separate(
        &self,
        spec: ContractSpec,
        function: &CheckedContract,
        given: &[Closed],
        revision: &str,
    ) -> Result<Vec<Closed>, ContractFailure> {
        let spec = ContractSpec {
            result_ty: logic::Ty::Bool,
            ensures: Vec::new(),
            ..spec
        };
        let clauses: Vec<&Term> = spec.requires.iter().map(|(clause, _)| clause).collect();
        let (defs, data) = self.reached(&spec, &clauses, function)?;
        // Closed, a clause no longer shows which of its arithmetic is a
        // helper's. A proof that nothing can fail reads the clauses on all
        // paths, where one that fails would stop at the first.
        assume(&spec, given, self.context(&data))?;
        let close = |clause: &&Term| Closed::new(&spec, clause, &defs, &data, revision, self.lang);
        clauses.iter().map(close).collect()
    }

    fn body(
        &self,
        function: &CheckedContract,
        spec: &ContractSpec,
    ) -> Result<Term, ContractFailure> {
        let CheckedContract { contract, info, .. } = function;
        let body = body_of(&function.module, contract, info, self.program)?;
        extract(
            body,
            &hints(&spec.params, self.lang),
            self.program,
            self.lang,
        )
        .map_err(ContractFailure::Refused)
    }

    /// `term` over the parameters of `spec`, whose clauses are not read.
    fn close(
        &self,
        spec: &ContractSpec,
        term: &Term,
        function: &CheckedContract,
        revision: &str,
    ) -> Result<Closed, ContractFailure> {
        let (defs, data) = self.reached(spec, &[term], function)?;
        Closed::new(spec, term, &defs, &data, revision, self.lang)
    }

    /// The definitions that `terms` of a function reach, and the data types of
    /// all of them.
    fn reached(
        &self,
        spec: &ContractSpec,
        terms: &[&Term],
        function: &CheckedContract,
    ) -> Result<(AdmittedV2, Data), ContractFailure> {
        let (module, span) = (Some(&*spec.module), spec.decl_span);
        let summarized = HashSet::<(String, String)>::new();
        let defs = admit_v2_for_module(terms, module, self.program, &summarized, self.lang, span)
            .map_err(ContractFailure::Refused)?;
        let mut data = function.info.data.clone();
        for (def, _) in defs.defs() {
            if let Def::Value { module, name } = &**def
                && let Some(helper) = self.functions.get(&(module.clone(), name.clone()))
            {
                data.extend(&helper.info.data);
            }
        }
        Ok((defs, data))
    }

    fn spec(
        &self,
        (module, name): &(String, String),
        function: &CheckedContract,
    ) -> Result<ContractSpec, ContractFailure> {
        let CheckedContract { contract, info, .. } = function;
        check_params(contract, info)?;
        let mut spec = build_spec(module, contract, info, self.program, self.lang)?;
        spec.name.clone_from(name);
        Ok(spec)
    }
}
