//! Pure array observers: `listLength` lowers directly to O(1)
//! `Intrinsic::List(ListIntrinsic::Length)` (accepting lists, slices, and
//! readonly-array tuples without allocation), while `listAny` uses an explicit
//! shallow `ArrayToList` normalizer feeding a closed ordinary-code loop. No
//! input or callback crosses into host code.
use super::kept_for_call;
use flick_ir::memory::{Intrinsic, ListIntrinsic};
use flick_ir::{Adapter, Copies, Foreign, ForeignMode, ResultAdapter, Shape};

use super::{Builder, Expr, ExprKind, Lit, Span};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Observer {
    Length,
    Any,
}

fn adapter(observer: Observer, copied_input: bool) -> Adapter {
    let (callbacks, args, callback_copies) = if observer == Observer::Length {
        (vec![None], vec![copied_input], vec![None])
    } else {
        (
            vec![Some(1), None],
            vec![false, true],
            vec![Some((vec![true], false)), None],
        )
    };
    Adapter {
        optional: vec![],
        owned: vec![],
        result: ResultAdapter {
            nullable: false,
            unit: false,
        },
        shapes: vec![Shape::Data; args.len()],
        result_shape: Shape::Data,
        callbacks,
        copies: Copies {
            args,
            result: false,
            callbacks: callback_copies,
        },
        words: vec![],
        retention: None,
    }
}

fn matches_observer(value: &Foreign, observer: Observer) -> bool {
    let (export, arity) = match observer {
        Observer::Length => ("listLength", 1),
        Observer::Any => ("listAny", 2),
    };
    value.binding.from() == Some("flick:rt")
        && value.binding.export_name() == Some(export)
        && value.mode == ForeignMode::Pure
        && value.arity == arity
        && value.dicts == 0
        && value.stages == vec![false; arity]
        && value.catch.is_none()
        && (kept_for_call(&value.adapter) == adapter(observer, true)
            || (observer == Observer::Length
                && kept_for_call(&value.adapter) == adapter(observer, false)))
}

pub(super) fn intrinsic(value: &Foreign) -> Option<Intrinsic> {
    matches_observer(value, Observer::Length).then_some(Intrinsic::List(ListIntrinsic::Length))
}

pub(super) fn expression(value: &Foreign, span: Span) -> Option<Expr> {
    matches_observer(value, Observer::Any)
        .then(|| Builder(span).lambda(&["normalize"], Builder(span).any()))
}

impl Builder {
    fn any(&self) -> Expr {
        let body = self.at(ExprKind::Match(
            Box::new(self.local("items")),
            vec![
                Self::arm(Self::empty(), self.lit(Lit::Bool(false))),
                Self::arm(
                    Self::cons("head", "tail"),
                    self.branch(
                        self.apply("callback", vec![self.local("head")]),
                        self.lit(Lit::Bool(true)),
                        self.apply("loop", vec![self.local("tail")]),
                    ),
                ),
            ],
        ));
        self.lambda(
            &["callback"],
            self.block(
                vec![self.function("loop", &["items"], body)],
                self.lambda(
                    &["input"],
                    self.apply(
                        "loop",
                        vec![self.apply("normalize", vec![self.local("input")])],
                    ),
                ),
            ),
        )
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::{
        build,
        ir::{ItemKind, memory},
        opt::perceus::{LowerError, lower},
    };

    fn assert_o1_length_program(program: &memory::Program) {
        let mut length_ops = 0;
        for instruction in program
            .functions
            .values()
            .flat_map(|f| f.body.instructions.iter())
        {
            match instruction {
                memory::Instruction::Let {
                    value:
                        memory::Operation::Intrinsic {
                            kind: Intrinsic::List(ListIntrinsic::Length),
                            ..
                        },
                    ..
                } => length_ops += 1,
                memory::Instruction::Let {
                    value:
                        memory::Operation::Match { .. }
                        | memory::Operation::Intrinsic {
                            kind: Intrinsic::ArrayToList,
                            ..
                        },
                    ..
                } => panic!("listLength must not emit tail-matching loops or ArrayToList"),
                _ => {}
            }
        }
        assert_eq!(
            length_ops, 1,
            "listLength lowers to O(1) ListIntrinsic::Length"
        );
    }

    #[test]
    fn audited_length_and_any_adapters_lower_without_host_or_callback_erasure() {
        let mut seen = BTreeSet::new();
        let mut rejected = 0;
        for module in build::builtin_modules() {
            for item in &module.items {
                let ItemKind::Foreign(original) = &item.kind else {
                    continue;
                };
                if original.binding.from() != Some("flick:rt")
                    || !matches!(
                        original.binding.export_name().unwrap_or(""),
                        "listLength" | "listAny"
                    )
                {
                    continue;
                }
                let entry = memory::Name::new(&module.name, &original.name);
                if original.mode != ForeignMode::Pure {
                    assert_eq!((&*module.name, &*original.name), ("Js.Array", "length"));
                    assert_eq!(original.mode, ForeignMode::Sync);
                    assert!(intrinsic(original).is_none());
                    assert!(expression(original, item.span).is_none());
                    assert!(
                        matches!(lower([module], &entry), Err(LowerError::Unsupported { span, .. }) if span == item.span)
                    );
                    continue;
                }
                seen.insert((module.name.as_str(), original.name.as_str()));
                let is_length = original.binding.export_name() == Some("listLength");
                if is_length {
                    assert_eq!(
                        intrinsic(original),
                        Some(Intrinsic::List(ListIntrinsic::Length)),
                        "canonical list length observer: {original:#?}"
                    );
                    assert!(expression(original, item.span).is_none());
                } else {
                    assert!(intrinsic(original).is_none());
                    let template = expression(original, item.span)
                        .unwrap_or_else(|| panic!("canonical list observer: {original:#?}"));
                    assert!(super::super::super::free::free(&template).is_empty());
                    super::super::tests::pure(&template);
                    assert_eq!(super::super::tests::callback_mentions(&template), 1);
                }
                let program = lower([module], &entry).expect("pure observer lowers");
                assert_eq!(memory::validate_program(&program), Ok(()));
                if is_length {
                    assert_o1_length_program(&program);
                }
                let mut other_copy = original.clone();
                other_copy.adapter.copies.args[0] = !other_copy.adapter.copies.args[0];
                for mutate in super::super::tests::mutations(original) {
                    let mut changed = module.clone();
                    let value = changed
                        .items
                        .iter_mut()
                        .find_map(|candidate| match &mut candidate.kind {
                            ItemKind::Foreign(value) if value.name == original.name => Some(value),
                            _ => None,
                        })
                        .expect("matching declaration");
                    mutate(value);
                    if is_length && *value == other_copy {
                        // List and nominal NonEmpty share this read-only code:
                        // neither publishes the input or mutates its elements.
                        assert_eq!(
                            intrinsic(value),
                            Some(Intrinsic::List(ListIntrinsic::Length))
                        );
                        assert!(expression(value, item.span).is_none());
                        assert!(lower([&changed], &entry).is_ok());
                    } else {
                        rejected += 1;
                        assert!(intrinsic(value).is_none(), "{value:#?}");
                        assert!(expression(value, item.span).is_none(), "{value:#?}");
                        assert!(
                            matches!(lower([&changed], &entry), Err(LowerError::Unsupported { span, .. }) if span == item.span)
                        );
                    }
                }
            }
        }
        assert_eq!(
            seen,
            BTreeSet::from([
                ("Instances", "count_of"),
                ("String.Text", "count_of"),
                ("List.Core", "any"),
                ("List.Core", "length"),
                ("NonEmpty", "length")
            ])
        );
        eprintln!("5 exact observer contracts, {rejected} rejected metadata mutations");
    }
}
