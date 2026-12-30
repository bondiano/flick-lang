//! A function as the replay of a comparison takes it (`just formal-proofs`).

use crate::logic::contract::{ContractFailure, ContractSpec, Term, prove};
use crate::logic::{Data, Def};

use super::Reading;

pub(crate) struct Replayed {
    pub spec: ContractSpec,
    pub body: Term,
    /// What the body and the clauses reach, each after those it names.
    pub defs: Vec<(Def, Term)>,
    pub data: Data,
}

impl Reading<'_> {
    /// The function `key`, whose contract [`prove`] is asked of.
    pub(crate) fn replayed(&self, key: &(String, String)) -> Result<Replayed, ContractFailure> {
        let function = self.function(key)?;
        let spec = self.spec(key, function)?;
        let body = self.body(function, &spec)?;
        let clauses = spec.requires.iter().chain(&spec.ensures);
        let terms: Vec<&Term> = clauses.map(|(clause, _)| clause).chain([&body]).collect();
        let (defs, data) = self.reached(&spec, &terms, function)?;
        let defs = defs.defs().iter();
        let defs = defs.map(|(def, body)| ((**def).clone(), body.clone()));
        let defs = defs.collect();
        prove(&spec, &body, self.context(&function.info.data))?;
        Ok(Replayed {
            spec,
            body,
            defs,
            data,
        })
    }
}
