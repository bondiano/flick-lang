//! What was asked of the prover on the way to an answer, for the replays of
//! `just formal-proofs`.

use std::cell::RefCell;

use super::closed::Nothing;
use super::{
    ContractCert, ContractFailure, ContractSpec, LangTypes, PathCert, Term, VerifiedContracts,
    check_contract_cert,
};
use crate::logic::{DOMAIN_V2, Data};

/// What [`super::prove`] was asked, and the certificate if it is proved.
#[derive(Clone)]
pub(crate) struct Question {
    pub spec: ContractSpec,
    pub body: Term,
    pub data: Data,
    pub cert: Option<PathCert>,
}

impl Question {
    /// What the checker says of `root` as a certificate of this, which names no
    /// definition.
    pub(crate) fn check(&self, root: PathCert, lang: &LangTypes) -> Result<(), ContractFailure> {
        let Self {
            spec, body, data, ..
        } = self;
        let cert = ContractCert {
            domain: DOMAIN_V2,
            root,
        };
        let verified = VerifiedContracts::new();
        check_contract_cert(spec, body, &cert, data, &Nothing, &verified, lang)
    }
}

thread_local! {
    static ASKED: RefCell<Option<Vec<Question>>> = const { RefCell::new(None) };
}

/// Keeps a question while [`questions`] listens on this thread.
pub(super) fn keep(
    spec: &ContractSpec,
    body: &Term,
    data: &Data,
    proof: &Result<ContractCert, ContractFailure>,
) {
    ASKED.with_borrow_mut(|asked| {
        if let Some(asked) = asked {
            asked.push(Question {
                spec: spec.clone(),
                body: body.clone(),
                data: data.clone(),
                cert: proof.as_ref().ok().map(|cert| cert.root.clone()),
            });
        }
    });
}

/// What `ask` gives, and the questions it came to.
pub(crate) fn questions<T>(ask: impl FnOnce() -> T) -> (T, Vec<Question>) {
    ASKED.set(Some(Vec::new()));
    let found = ask();
    (found, ASKED.take().expect("listening"))
}
