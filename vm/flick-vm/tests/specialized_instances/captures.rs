//! A captured dictionary must still match its type when another invocation
//! of the same generic function builds a closure for a different type.
use std::fmt::Write as _;
use std::time::Duration;

use flick_ir::{IrType, ItemKind, Module};

use super::{MODULE, Name, compile_pair, run_native, run_reference};

const PREFIX: &str = r#"
import Host
import Int

class Named a =
  title : a -> String

instance Named Int =
  let title n = "i" ++ Int.to_string n

instance Named Bool =
  let title b = if b then "t" else "f"

instance Named a => Named (List a) =
  let title xs =
    match xs with
    | [] -> "empty"
    | [x, ..._] -> "[" ++ title x ++ "]"

store : forall a. Named a => a -> (a, () -> String)
let store x = (x, fun () -> title x)

invoke : forall a. (a, () -> String) -> String
let invoke (_, f) = f ()

peek : forall a. Named a => (a, () -> String) -> String
let peek (x, _) = title x
"#;

// The list case has different child dictionaries. Here the same instance
// and *empty* context appear with two different substitutions.
const PACK: &str = r"
type Pack a = Pack a

class Echo a =
  repack_value : a -> a

instance Echo (Pack a) =
  let repack_value (Pack x) = Pack x

stash : forall a. Echo a => a -> (a, () -> a)
let stash x = (x, fun () -> repack_value x)

recover : forall a. (Pack a, () -> Pack a) -> a
let recover (_, f) =
  let (Pack x) = f ()
  x

pack_check : Int ->{IO} String
let pack_check n =
";

struct Batch {
    source: String,
    entries: Vec<Name>,
    expected: Vec<String>,
    label: String,
}

fn nested(depth: usize, s: &str) -> String {
    format!("{}{}{}", "[".repeat(depth), s, "]".repeat(depth))
}

// Each order/use mode has its own compiler invocation, so the first
// instantiation cannot be inherited from the opposite-order experiment.
fn batch(reverse: bool, usage: &str) -> Batch {
    let mut entries = Vec::new();
    let mut expected = Vec::new();
    let mut body = PREFIX.to_owned();
    for depth in 1..=4 {
        for site in 1..=5 {
            let name = format!("probe_{depth}_{site}");
            writeln!(body, "\n{name} : Int ->{{IO}} String\nlet {name} n =")
                .expect("write fixture");
            let int_expr = nested(depth, &format!("n + {site}"));
            let bool_expr = nested(depth, &format!("n > {site}"));
            let mut vars = [("a", int_expr.as_str()), ("b", bool_expr.as_str())];
            if reverse {
                vars.reverse();
            }
            for (var, expr) in vars {
                if usage == "immediate" {
                    writeln!(body, "  let {var} = invoke (store {expr})").expect("write fixture");
                } else {
                    writeln!(body, "  let {var} = store {expr}").expect("write fixture");
                }
            }
            let pair = match usage {
                "immediate" => "a ++ \"/\" ++ b",
                "delayed" => "invoke a ++ \"/\" ++ invoke b",
                "unused" => "peek a ++ \"/\" ++ peek b",
                _ => unreachable!(),
            };
            writeln!(
                body,
                "  let result = {pair}\n  Host.raw_stdout_line result\n  result"
            )
            .expect("write fixture");
            let result = format!(
                "{}/{}",
                nested(depth, &format!("i{}", 3 + site)),
                nested(depth, if 3 > site { "t" } else { "f" })
            );
            entries.push(Name::new(MODULE, &name));
            expected.push(result);
        }
    }
    body.push_str(PACK);
    let mut vars = [("a", "n"), ("b", "(n > 0)")];
    if reverse {
        vars.reverse();
    }
    for (var, expr) in vars {
        writeln!(body, "  let {var} = stash (Pack {expr})").expect("write fixture");
    }
    body.push_str("  let result = title (recover a) ++ \"/\" ++ title (recover b)\n  Host.raw_stdout_line result\n  result\n");
    entries.push(Name::new(MODULE, "pack_check"));
    expected.push("i3/t".into());
    let exports = entries
        .iter()
        .map(|entry| entry.name.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    Batch {
        source: format!("module {MODULE} exposing ({exports})\n{body}"),
        expected,
        entries,
        label: format!("reverse={reverse} usage={usage}"),
    }
}

fn batches() -> Vec<Batch> {
    [false, true]
        .into_iter()
        .flat_map(|reverse| ["unused", "immediate", "delayed"].map(|usage| batch(reverse, usage)))
        .collect()
}

// Check that the passing result is not just the unspecialized fallback.
// In particular, Pack has no child dictionaries to disambiguate these calls.
fn check_copies(modules: &[&Module]) {
    let mut stores = 0;
    let mut packed = Vec::new();
    for item in &modules
        .iter()
        .find(|m| m.name == MODULE)
        .expect("fixture")
        .items
    {
        let ItemKind::Value {
            name, dicts, ty, ..
        } = &item.kind
        else {
            continue;
        };
        if name.starts_with("store$s_") {
            assert!(dicts.is_empty());
            stores += 1;
        }
        if name.contains("$repack_value$m_") {
            assert!(dicts.is_empty());
            let Some(IrType::Fun { param, result, .. }) = ty.as_deref() else {
                panic!("{name}: {ty:?}")
            };
            assert_eq!(param, result);
            let IrType::Named { name, args, .. } = &**param else {
                panic!("expected Pack")
            };
            assert_eq!(name, "Pack");
            let IrType::Named { name, .. } = &*args[0] else {
                panic!("expected a concrete type")
            };
            packed.push(name.as_str());
        }
    }
    packed.sort_unstable();
    assert_eq!(packed, ["Bool", "Int"]);
    assert_eq!(stores, 8);
}

#[test]
fn captured_instances_keep_their_substitutions() {
    let (mut pairs, mut regions, mut bailouts) = (0, 0, 0);
    for batch in batches() {
        let (passed, copied, _) = compile_pair(&batch.source, &batch.entries, check_copies);
        for (variant, program) in [("passed", &passed), ("copied", &copied)] {
            for (entry, expected) in batch.entries.iter().zip(&batch.expected) {
                let label = format!("{} {variant} {}", batch.label, entry.name);
                let answer = (format!("{expected:?}"), format!("{expected}\n"));
                assert_eq!(run_reference(program, entry, 3), answer, "{label}");
                let (text, stdout, counters) = run_native(program, entry, 3);
                pairs += 1;
                regions += counters.region_completed;
                bailouts += counters.region_bailouts;
                assert_eq!((text, stdout), answer, "{label}");
            }
        }
    }
    // Six modules, each with 4 depths × 5 sites and a Pack control, built twice.
    assert_eq!(pairs, 6 * (4 * 5 + 1) * 2);
    eprintln!(
        "{pairs} reference/engine pairs, {regions} native regions completed, {bailouts} bailouts"
    );
}

#[test]
#[ignore = "release compilation benchmark, three warmups and eleven samples"]
fn measure_captured_instances() {
    let inputs = batches();
    let mut samples = [Vec::new(), Vec::new()];
    for round in 0..14 {
        let mut totals = [Duration::ZERO; 2];
        for input in &inputs {
            let (_, _, elapsed) = compile_pair(&input.source, &input.entries, check_copies);
            for (total, time) in totals.iter_mut().zip(elapsed) {
                *total += time;
            }
        }
        if round >= 3 {
            for (sample, total) in samples.iter_mut().zip(totals) {
                sample.push(total);
            }
        }
    }
    for (label, mut times) in ["dictionaries", "specialized"].into_iter().zip(samples) {
        times.sort_unstable();
        eprintln!("{label} frontend + lowering median {:?}", times[5]);
    }
}
