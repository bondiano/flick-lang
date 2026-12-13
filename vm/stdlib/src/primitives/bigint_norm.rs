//! Re-exports `BigInt` normalization from `flick-vm-core` plus display tests.

pub use flick_vm_core::bigint_norm::{
    bigint_order, bigint_pattern_eq, bigint_text, normalize_bigint,
};

#[cfg(test)]
mod tests {
    use flick_core::ir::Lit;
    use flick_core::ir::memory::Intrinsic;

    use super::bigint_text;
    use crate::{HostContext, HostMode, eval_intrinsic};
    use flick_vm_core::Heap;

    #[test]
    fn bigint_show_adds_n_without_changing_numeric_normalization_or_input_storage() {
        for (spelling, numeric, shown) in [
            ("0", "0", "0n"),
            ("-0", "0", "0n"),
            ("0x00", "0", "0n"),
            ("-0b0", "0", "0n"),
            ("123", "123", "123n"),
            ("-123", "-123", "-123n"),
            ("0xff", "255", "255n"),
            ("-0xff", "-255", "-255n"),
            ("0o17", "15", "15n"),
            ("-0o17", "-15", "-15n"),
            ("0b1010", "10", "10n"),
            ("-0b1010", "-10", "-10n"),
            (
                "0x100000000000000000000000000000000",
                "340282366920938463463374607431768211456",
                "340282366920938463463374607431768211456n",
            ),
        ] {
            assert_eq!(
                bigint_text(spelling),
                Ok(numeric.into()),
                "numeric normalization remains suffix-free"
            );
            let mut heap = Heap::new();
            let input = heap
                .literal(&Lit::BigInt(spelling.into()))
                .expect("BigInt input");
            let mut fuel = 100;
            let mut stdout = String::new();
            let mut hooks = HostContext::new(&mut fuel, HostMode::Deterministic, &mut stdout);
            let result = eval_intrinsic(&mut heap, Intrinsic::Show, &input, &mut hooks)
                .expect("primitive Show BigInt");
            assert_eq!(heap.string(&result), Ok(shown));
            assert_eq!(
                heap.bigint(&input),
                Ok(spelling),
                "display must not mutate its borrowed input"
            );
            assert_eq!(
                heap.stats().live_objects,
                2,
                "input and displayed String have independent owned storage"
            );
            heap.drop_values(vec![input, result])
                .expect("release both owned roots");
            heap.finish().expect("BigInt and output String released");
        }
    }

    #[test]
    fn bigint_show_does_not_change_other_primitive_display_forms() {
        for (literal, expected) in [
            (Lit::Unit, "undefined"),
            (Lit::Bool(false), "false"),
            (Lit::Int(-7), "-7"),
            (Lit::Float(1.5), "1.5"),
            (Lit::String("quoted".into()), "\"quoted\""),
        ] {
            let mut heap = Heap::new();
            let input = heap.literal(&literal).expect("primitive input");
            let mut fuel = 100;
            let mut stdout = String::new();
            let mut hooks = HostContext::new(&mut fuel, HostMode::Deterministic, &mut stdout);
            let result = eval_intrinsic(&mut heap, Intrinsic::Show, &input, &mut hooks)
                .expect("primitive Show");
            assert_eq!(heap.string(&result), Ok(expected));
            heap.drop_values(vec![input, result])
                .expect("primitive roots release");
            heap.finish().expect("ordinary primitive display balanced");
        }
    }
}
