//! The rules are theorems, and the registry and the checker know the same ones.

use super::{module, span};
use crate::logic::rewrite::Rules;
use crate::logic::rewrite::registry::{Mode, REGISTRY};
use crate::logic::{Cert, Data, Goal, Rule, prove};

#[test]
fn the_kernel_proves_every_rule() {
    let rules = Rules::new(span());
    let by = |kind| Cert { kind, span: span() };
    for variant in rules.variants() {
        let name = variant.name;
        let permit = REGISTRY.permit(name, variant.version, Mode::Local);
        let theorem = rules.theorem(&permit.expect("admitted"));
        let statement = &theorem.expect("a theorem").lemma.statement;
        let Goal::Equal(goal) = &statement.goal else {
            panic!("{name}: no equation");
        };
        // both sides compute to the same, once `f` is what it is defined as
        let proof = match &statement.premises[..] {
            [] => by(Rule::Refl),
            [(body, _)] => by(Rule::Cong(
                "f".into(),
                goal.left.clone(),
                Box::new(by(Rule::Fact(body.clone()))),
            )),
            _ => panic!("{name}: more than one premise"),
        };
        let found = prove(statement, &proof, &Data::new(), &module(), &[]);
        assert_eq!(found, Ok(()), "{name}");
    }
    let admitted = usize::try_from(REGISTRY.version()).expect("a length");
    assert_eq!(rules.variants().count(), admitted);
}
