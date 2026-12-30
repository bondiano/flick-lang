//! What a pair comes to on the way to an answer, for the replay of a
//! comparison in Lean (`just formal-proofs`).

use flick_backend_support::reach::Key;

use crate::ir::Replayed;
use crate::logic::Def;
use crate::logic::contract::asked::{Question, questions};
use crate::logic::contract::{Closed, PathCert, Verdict};

use super::super::Side;
use super::Pairs;

/// A function with a contract, and the certificate that it keeps it.
pub(crate) struct Taken {
    pub key: Key,
    pub function: Replayed,
    pub cert: PathCert,
}

impl Pairs<'_> {
    /// The function `key`, last, after those with a contract that it reaches.
    pub(crate) fn taken(&self, side: Side, key: &Key) -> Vec<Taken> {
        let mut taken = Vec::new();
        self.take(side, key, &mut taken);
        taken
    }

    fn take(&self, side: Side, key: &Key, taken: &mut Vec<Taken>) {
        if taken.iter().any(|known| known.key == *key) {
            return;
        }
        let reading = self.side(side);
        let (function, asked) = questions(|| reading.replayed(key));
        let function = function.unwrap_or_else(|why| panic!("{key:?}: {why:?}"));
        for (def, _) in &function.defs {
            if let Def::Value { module, name } = def {
                let callee = (module.clone(), name.clone());
                if reading.clauses(&callee).is_some() {
                    self.take(side, &callee, taken);
                }
            }
        }
        let [
            Question {
                cert: Some(cert), ..
            },
        ] = &asked[..]
        else {
            panic!("{key:?} does not keep its contract");
        };
        taken.push(Taken {
            key: key.clone(),
            function,
            cert: cert.clone(),
        });
    }

    /// All that a comparison asks of two functions with `require` and `ensure`
    /// clauses, if each obligation is proved: whether the old `require` clauses
    /// are admitted; whether the new ones are, and `domain`; whether the new
    /// `ensure` clauses are, and the old ones, and `guarantee`; and `body`.
    pub(crate) fn asked(&self, old: &Key, new: &Key) -> [Question; 7] {
        let ((), asked) = questions(|| {
            let allowed = self.allowed(old);
            assert_eq!(self.domain(new, &allowed).1, Verdict::Proved);
            assert_eq!(self.guarantee(old, new, &allowed).1, Verdict::Proved);
            assert_eq!(self.body(old, new, &allowed).1, Verdict::Proved);
        });
        let count = asked.len();
        (asked.try_into()).unwrap_or_else(|_| panic!("{count} questions"))
    }

    /// The statement of `domain` with the revisions in each other's place.
    pub(crate) fn swapped(&self, old: &Key, new: &Key) -> Question {
        let (given, shown) = self.required(old, new);
        self.first_asked(&shown, &given)
    }

    /// That of `guarantee` without what the new function promises.
    pub(crate) fn dropped(&self, old: &Key, new: &Key) -> Question {
        let (given, _) = self.required(old, new);
        let promised = self.new.promised(new, &given, Side::Candidate.word());
        let known: Vec<Closed> = (given.iter().cloned())
            .chain(promised.expect("admitted"))
            .collect();
        let shown = self.old.promised(old, &known, Side::Baseline.word());
        self.first_asked(&given, &shown.expect("admitted"))
    }

    fn required(&self, old: &Key, new: &Key) -> (Vec<Closed>, Vec<Closed>) {
        let given = self.allowed(old).expect("admitted");
        let shown = self.new.required(new, &given, Side::Candidate.word());
        (given, shown.expect("admitted"))
    }

    fn first_asked(&self, given: &[Closed], shown: &[Closed]) -> Question {
        let (_, asked) = questions(|| self.follow(given, shown));
        asked.into_iter().next().expect("a statement")
    }
}
