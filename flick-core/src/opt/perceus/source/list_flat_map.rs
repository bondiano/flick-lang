//! Contract tests for `listFlatMap` lowering to `Intrinsic::ListCallback(FlatMap)`.

#[cfg(test)]
mod tests {
    use super::super::{intrinsic, tests::mutations};
    use crate::{
        build,
        ir::{Foreign, ItemKind, memory},
        opt::perceus::{LowerError, lower},
    };
    use flick_ir::ForeignMode;
    use flick_ir::memory::{Intrinsic, ListCallbackIntrinsic};

    #[test]
    fn exact_flat_map_contract_rejects_every_metadata_change_with_original_span() {
        let module = build::builtin_modules()
            .iter()
            .find(|m| m.name == "Instances")
            .expect("Instances");
        let item = module
            .items
            .iter()
            .find(|i| matches!(&i.kind, ItemKind::Foreign(f) if f.name == "flat_map_list"))
            .expect("genuine FlatMap");
        let ItemKind::Foreign(original) = &item.kind else {
            unreachable!()
        };
        assert_eq!(
            intrinsic(original),
            Some(Intrinsic::ListCallback(ListCallbackIntrinsic::FlatMap))
        );
        let entry = memory::Name::new("Instances", "flat_map_list");
        let program = lower([module], &entry).expect("flat_map_list lowers");
        assert_eq!(memory::validate_program(&program), Ok(()));
        let has_intrinsic = program.functions.values().any(|f| {
            f.body.instructions.iter().any(|i| {
                matches!(
                    i,
                    memory::Instruction::Let {
                        value: memory::Operation::Intrinsic {
                            kind: Intrinsic::ListCallback(ListCallbackIntrinsic::FlatMap),
                            ..
                        },
                        ..
                    }
                )
            })
        });
        assert!(
            has_intrinsic,
            "flat_map_list must emit ListCallback(FlatMap)"
        );
        let mut edits = mutations(original);
        let extra: Vec<fn(&mut Foreign)> = vec![
            |v| v.mode = ForeignMode::Async,
            |v| v.mode = ForeignMode::Effect,
            |v| v.arity = 1,
            |v| v.arity = 3,
        ];
        edits.extend(
            extra
                .into_iter()
                .map(|f| Box::new(f) as Box<dyn Fn(&mut Foreign)>),
        );
        eprintln!("listFlatMap {} rejected ABI mutations", edits.len());
        for (number, edit) in edits.into_iter().enumerate() {
            let mut altered = module.clone();
            let ItemKind::Foreign(value) = &mut altered
                .items
                .iter_mut()
                .find(|i| i.span == item.span)
                .expect("item")
                .kind
            else {
                unreachable!()
            };
            edit(value);
            assert!(intrinsic(value).is_none(), "mutation{number}");
            assert!(
                matches!(lower([&altered], &entry), Err(LowerError::Unsupported { span, .. }) if span == item.span),
                "mutation{number}"
            );
        }
    }
}
