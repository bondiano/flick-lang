use super::super::{
    BudgetKind, SpecializeConfig, SpecializeError, specialize, specialize_with_templates,
    templates::Templates,
};
use super::eval::{FixtureEval, Val};
use super::template_relocation::fixture;
use crate::layout::PrimitiveTable;

#[test]
fn template_hits_charge_both_budgets_and_preserve_fallbacks() {
    let (program, roots) = fixture();
    let primitives = PrimitiveTable::target_64();
    let config = SpecializeConfig {
        compute_layouts: false,
        ..SpecializeConfig::default()
    };
    let bank = |warm: &[Vec<u8>]| {
        let mut store = Templates::new(&program.lang);
        for (i, module) in ["First", "Second"].into_iter().enumerate() {
            store.open(
                module.into(),
                "locked-package".into(),
                warm.get(i).map_or(&[], Vec::as_slice),
            );
        }
        store
    };
    let cold = bank(&[]);
    let expected = specialize_with_templates(&program, &roots, &primitives, &config, &cold)
        .expect("cold reference specialization");
    assert_eq!(expected.stats.specialized_instances, 4);
    assert_eq!(expected.stats.fallback_definitions, 1);
    assert!(matches!(
        FixtureEval::new(&expected).eval_root("First", "main"),
        Val::Int(17)
    ));
    assert!(matches!(
        FixtureEval::new(&expected).eval_root("Second", "main"),
        Val::Int(42)
    ));
    let pages: Vec<_> = cold
        .pages()
        .into_iter()
        .map(|p| {
            assert_eq!(*p.uses.values().next().expect("used request"), (0, 1));
            p.bytes
        })
        .collect();
    assert_eq!(pages.len(), 2);
    let bytes = expected.stats.estimated_output_bytes;
    assert_eq!(bytes, 384, "12 expression nodes at 32 bytes each");
    for warm in 0..=2 {
        for (instances, limit, failure) in [
            (3, bytes + 1, Some(BudgetKind::MaxInstances)),
            (4, bytes - 1, Some(BudgetKind::MaxOutputBytes)),
            (4, bytes, None),
            (5, bytes + 1, None),
        ] {
            let config = SpecializeConfig {
                max_instances: instances,
                max_output_bytes: Some(limit),
                ..config.clone()
            };
            let store = bank(&pages[..warm]);
            let mut reversed = roots.clone();
            reversed.reverse();
            let result =
                specialize_with_templates(&program, &reversed, &primitives, &config, &store);
            assert_eq!(result, specialize(&program, &roots, &primitives, &config));
            if let Some(kind) = failure {
                assert!(
                    matches!(result,Err(SpecializeError::BudgetExceeded{kind:k,..}) if k==kind)
                );
            } else {
                assert_eq!(
                    result.expect("specialization allowed at this budget"),
                    expected
                );
                let used: Vec<_> = store
                    .pages()
                    .into_iter()
                    .map(|p| *p.uses.values().next().expect("used request"))
                    .collect();
                assert_eq!(used.len(), 2);
                for (i, outcome) in used.into_iter().enumerate() {
                    assert_eq!(outcome, if i < warm { (1, 0) } else { (0, 1) });
                }
            }
        }
    }
}
