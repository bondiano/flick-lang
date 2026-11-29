//! Numeric-policy equality checking and aligned comparison table rendering for
//! `:compare`.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use flick_core::repl::PrintableValue;
use flick_core::types::Type;

use super::{CompareOutcome, ComparePlan, CompareRow};

const ANSI_RED_BOLD: &str = "\x1b[1;31m";
const ANSI_YELLOW: &str = "\x1b[33m";
const ANSI_DIM: &str = "\x1b[2m";
const ANSI_RESET: &str = "\x1b[0m";

/// Returns `true` when every backend row agrees on outcome, value (under
/// `docs/backends/numeric-policy.md`), and captured stdout.
pub fn rows_agree(rows: &[CompareRow], display_ty: Option<&Type>) -> bool {
    let Some(first) = rows.first() else {
        return true;
    };
    rows[1..]
        .iter()
        .all(|row| row_matches(first, row, display_ty))
}

/// Compares two backend rows for agreement on stdout and evaluation outcome.
pub fn row_matches(a: &CompareRow, b: &CompareRow, display_ty: Option<&Type>) -> bool {
    if a.stdout != b.stdout {
        return false;
    }
    match (&a.outcome, &b.outcome) {
        (CompareOutcome::Value { value: va, .. }, CompareOutcome::Value { value: vb, .. }) => {
            printable_values_agree(va, vb, display_ty)
        }
        (CompareOutcome::TypedError(ea), CompareOutcome::TypedError(eb))
        | (CompareOutcome::UnhandledEffect(ea), CompareOutcome::UnhandledEffect(eb))
        | (CompareOutcome::Error(ea), CompareOutcome::Error(eb)) => ea.trim() == eb.trim(),
        (CompareOutcome::Interrupted, CompareOutcome::Interrupted) => true,
        _ => false,
    }
}

/// Structural value equality obeying `docs/backends/numeric-policy.md`:
/// - `Float` / `Float32`: IEEE 754 `SameValueZero` (`NaN == NaN`, `-0.0 == 0.0`).
/// - Fixed-width integers & `BigInt`: exact integer equality without float loss.
/// - Records: compared by field name regardless of backend serialization order.
pub fn printable_values_agree(a: &PrintableValue, b: &PrintableValue, ty: Option<&Type>) -> bool {
    match (a, b) {
        (PrintableValue::Unit, PrintableValue::Unit)
        | (PrintableValue::Function, PrintableValue::Function)
        | (PrintableValue::Task, PrintableValue::Task)
        | (PrintableValue::Cycle, PrintableValue::Cycle)
        | (PrintableValue::Ellipsis, PrintableValue::Ellipsis) => true,
        (PrintableValue::Bool(x), PrintableValue::Bool(y)) => x == y,
        (PrintableValue::String(x), PrintableValue::String(y))
        | (PrintableValue::Opaque(x), PrintableValue::Opaque(y))
        | (PrintableValue::Shown(x), PrintableValue::Shown(y)) => x == y,
        (PrintableValue::Number(x), PrintableValue::Number(y)) => numbers_agree(x, y, ty),
        (
            PrintableValue::List {
                items: ia,
                truncated: ta,
            },
            PrintableValue::List {
                items: ib,
                truncated: tb,
            },
        ) => {
            ta == tb
                && ia.len() == ib.len()
                && ia
                    .iter()
                    .zip(ib.iter())
                    .all(|(x, y)| printable_values_agree(x, y, None))
        }
        (PrintableValue::Tuple(ia), PrintableValue::Tuple(ib)) => {
            ia.len() == ib.len()
                && ia
                    .iter()
                    .zip(ib.iter())
                    .all(|(x, y)| printable_values_agree(x, y, None))
        }
        (
            PrintableValue::Record {
                fields: fa,
                truncated: ta,
            },
            PrintableValue::Record {
                fields: fb,
                truncated: tb,
            },
        ) => {
            if ta != tb || fa.len() != fb.len() {
                return false;
            }
            let ma: BTreeMap<&str, &PrintableValue> =
                fa.iter().map(|(k, v)| (k.as_str(), v)).collect();
            let mb: BTreeMap<&str, &PrintableValue> =
                fb.iter().map(|(k, v)| (k.as_str(), v)).collect();
            ma.len() == mb.len()
                && ma
                    .iter()
                    .zip(mb.iter())
                    .all(|((ka, va), (kb, vb))| ka == kb && printable_values_agree(va, vb, None))
        }
        (
            PrintableValue::Constructor {
                name: na,
                fields: fa,
            },
            PrintableValue::Constructor {
                name: nb,
                fields: fb,
            },
        ) => {
            na == nb
                && fa.len() == fb.len()
                && fa
                    .iter()
                    .zip(fb.iter())
                    .all(|(x, y)| printable_values_agree(x, y, None))
        }
        (PrintableValue::Ref(xa), PrintableValue::Ref(xb)) => printable_values_agree(xa, xb, None),
        _ => false,
    }
}

#[allow(clippy::float_cmp)]
fn numbers_agree(a: &str, b: &str, ty: Option<&Type>) -> bool {
    if is_float_value(a, b, ty) {
        let Some(fa) = parse_flick_float(a) else {
            return a == b;
        };
        let Some(fb) = parse_flick_float(b) else {
            return a == b;
        };
        // SameValueZero: NaN == NaN, -0.0 == 0.0, finite equality otherwise.
        (fa.is_nan() && fb.is_nan()) || fa == fb
    } else {
        normalize_int_text(a) == normalize_int_text(b)
    }
}

fn is_float_value(a: &str, b: &str, ty: Option<&Type>) -> bool {
    if let Some(Type::Con { name, .. }) = ty.map(|t| t.spine().0)
        && matches!(name.as_str(), "Float" | "Float32")
    {
        return true;
    }
    looks_like_float(a) || looks_like_float(b)
}

fn looks_like_float(s: &str) -> bool {
    matches!(s, "NaN" | "Infinity" | "+Infinity" | "-Infinity" | "-0")
        || s.ends_with("f32")
        || s.contains(['.', 'e', 'E'])
}

fn parse_flick_float(s: &str) -> Option<f64> {
    let trimmed = s.trim().strip_suffix("f32").unwrap_or(s.trim());
    match trimmed {
        "NaN" => Some(f64::NAN),
        "Infinity" | "+Infinity" => Some(f64::INFINITY),
        "-Infinity" => Some(f64::NEG_INFINITY),
        other => other.parse::<f64>().ok(),
    }
}

fn normalize_int_text(s: &str) -> String {
    let mut t = s.trim();
    for suffix in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "n"] {
        if let Some(stripped) = t.strip_suffix(suffix) {
            t = stripped;
            break;
        }
    }
    let neg = t.starts_with('-');
    let digits = t.trim_start_matches(['+', '-']).trim_start_matches('0');
    if digits.is_empty() {
        "0".to_owned()
    } else if neg {
        format!("-{digits}")
    } else {
        digits.to_owned()
    }
}

/// Renders the aligned comparison table and returns `(rendered, agreed)`.
pub fn render_compare_table(
    rows: &[CompareRow],
    plan: &ComparePlan,
    color: bool,
) -> (String, bool) {
    let agreed = rows_agree(rows, plan.display_ty.as_ref());
    let mut out = String::new();

    if plan.is_effectful {
        let effects = if plan.all_effects.is_empty() {
            "effects".to_owned()
        } else {
            plan.all_effects.join(", ")
        };
        if color {
            let _ = writeln!(
                out,
                "{ANSI_YELLOW}note: expression performs {effects}; effects run once per backend{ANSI_RESET}"
            );
        } else {
            let _ = writeln!(
                out,
                "note: expression performs {effects}; effects run once per backend"
            );
        }
    }

    let cells: Vec<[String; 5]> = rows.iter().map(row_cells).collect();
    let headers = ["BACKEND", "VALUE", "ERROR", "STDOUT", "TIME"];
    let mut widths = [
        headers[0].len(),
        headers[1].len(),
        headers[2].len(),
        headers[3].len(),
        headers[4].len(),
    ];
    for row in &cells {
        for (idx, cell) in row.iter().enumerate() {
            widths[idx] = widths[idx].max(visible_len(cell));
        }
    }

    let header_line = format_columns(&headers, &widths);
    if color {
        let _ = writeln!(out, "{ANSI_DIM}{header_line}{ANSI_RESET}");
    } else {
        let _ = writeln!(out, "{header_line}");
    }

    let first = rows.first();
    for (idx, (row, cols)) in rows.iter().zip(cells.iter()).enumerate() {
        let differs = !agreed
            && first.is_some_and(|ref_row| {
                idx > 0 && !row_matches(ref_row, row, plan.display_ty.as_ref())
            });
        let col_refs = [
            cols[0].as_str(),
            cols[1].as_str(),
            cols[2].as_str(),
            cols[3].as_str(),
            cols[4].as_str(),
        ];
        let line = format_columns(&col_refs, &widths);
        if differs {
            if color {
                let _ = writeln!(out, "{ANSI_RED_BOLD}{line}  DIFF{ANSI_RESET}");
            } else {
                let _ = writeln!(out, "{line}  DIFF");
            }
        } else {
            let _ = writeln!(out, "{line}");
        }
    }

    if !agreed {
        if color {
            let _ = write!(
                out,
                "{ANSI_RED_BOLD}difference detected across backends{ANSI_RESET}"
            );
        } else {
            let _ = write!(out, "difference detected across backends");
        }
    } else if out.ends_with('\n') {
        out.pop();
    }

    (out, agreed)
}

fn row_cells(row: &CompareRow) -> [String; 5] {
    let (value_cell, error_cell) = match &row.outcome {
        CompareOutcome::Value { formatted, .. } => (single_line(formatted), "-".to_owned()),
        CompareOutcome::TypedError(msg)
        | CompareOutcome::UnhandledEffect(msg)
        | CompareOutcome::Error(msg) => ("-".to_owned(), single_line(msg)),
        CompareOutcome::Interrupted => ("-".to_owned(), "interrupted".to_owned()),
    };
    let stdout_cell = if row.stdout.is_empty() {
        "-".to_owned()
    } else {
        format_stdout_cell(&row.stdout)
    };
    let time_cell = format_time_cell(row);
    [
        row.backend.clone(),
        value_cell,
        error_cell,
        stdout_cell,
        time_cell,
    ]
}

fn format_stdout_cell(stdout: &str) -> String {
    let trimmed = stdout.strip_suffix('\n').unwrap_or(stdout);
    let escaped = trimmed.replace('\n', "\\n").replace('\r', "\\r");
    format!("\"{escaped}\"")
}

fn format_time_cell(row: &CompareRow) -> String {
    if let Some(build_ms) = row.build_ms {
        let eval_ms = row.run_ms.unwrap_or(row.elapsed_ms);
        format!("{eval_ms}ms (build {build_ms}ms)")
    } else {
        format!("{}ms", row.elapsed_ms)
    }
}

fn single_line(text: &str) -> String {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

fn format_columns(cols: &[&str; 5], widths: &[usize; 5]) -> String {
    let mut line = String::new();
    for (idx, (&col, &width)) in cols.iter().zip(widths.iter()).enumerate() {
        if idx > 0 {
            line.push_str("  ");
        }
        line.push_str(col);
        if idx + 1 < cols.len() {
            let pad = width.saturating_sub(visible_len(col));
            for _ in 0..pad {
                line.push(' ');
            }
        }
    }
    line
}

fn visible_len(s: &str) -> usize {
    let mut len = 0usize;
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\x1b' && chars.peek() == Some(&'[') {
            chars.next();
            for next in chars.by_ref() {
                if next.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            len += 1;
        }
    }
    len
}
