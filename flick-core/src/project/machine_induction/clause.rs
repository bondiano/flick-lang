//! The conditions of a spec as the prover reads them.

use flick_explore::{Property, Rule, Where};
use flick_ir::BinOp;
use flick_spec::{Con, Given, Machine, Place, Reader, Term, Unsupported};

use super::step::{emits, own};
use super::terms::{AFTER, BEFORE, COMMANDS, STATE, Terms, known};
use crate::logic::contract::Term as Goal;

/// What the property says of a state or of a step, or none when it is about
/// runs.
pub fn clause(
    reader: &mut Reader<'_>,
    machine: &Machine,
    property: &Property,
    terms: &mut Terms<'_, '_>,
    most: &Result<usize, Unsupported>,
) -> Result<Option<Goal>, Unsupported> {
    let shown = |part| machine.observe.clone().given(Given::State, &known(part));
    match &property.rule {
        Rule::Always(ways) => {
            let like = is_like(reader, ways, &shown(STATE));
            terms.bool(&like).map(Some)
        }
        Rule::Each(holds) => {
            let most = most.clone()?;
            let mut of = |terms: &mut Terms<'_, '_>, n: usize| {
                let emitted = Con {
                    module: own("Commands").0,
                    ty: own("Commands").1,
                    name: emits(n),
                    at: Place::default(),
                };
                let all = (0..n).map(|i| known(COMMANDS).part(&emitted, i)).collect();
                let given = vec![
                    shown(BEFORE),
                    Term::Given(Given::Input),
                    shown(AFTER),
                    Term::List(all),
                ];
                let holds = reader.holds(holds, given);
                Ok((known(COMMANDS).is(&emitted), terms.bool(&holds)?))
            };
            let (_, mut all) = of(terms, most)?;
            for n in (0..most).rev() {
                let (test, holds) = of(terms, n)?;
                let test = terms.bool(&test)?;
                all = terms.choose(test, holds, all);
            }
            Ok(Some(all))
        }
        Rule::Eventually(_) | Rule::LeadsTo(..) | Rule::GoesOn | Rule::Settles => Ok(None),
    }
}

/// Whether a state is as one of `ways` says, where nothing of it is known.
fn is_like(reader: &mut Reader<'_>, ways: &[Where], shown: &Term) -> Term {
    let ways = ways.iter().map(|way| match way {
        Where::Phase(phase) => {
            let now = shown.clone().field("phase");
            Term::binary(BinOp::Eq, now, phase.clone())
        }
        Where::Such(holds) => reader.holds(holds, vec![shown.clone()]),
    });
    ways.fold(Term::bool(false), |any, way| {
        Term::binary(BinOp::Or, any, way)
    })
}
