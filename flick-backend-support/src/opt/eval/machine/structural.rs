//! `show` of a known tuple or record through its structural `Show` instance.
//!
//! Both runtimes show a tuple as `"("`, its shown parts joined by `", "`,
//! then `")"`, and a record as `"{ "`, `label = shown` for each field joined
//! by `", "`, then `" }"`. Fields go in UTF-16 order of their labels, and the
//! dictionary at index `i` is that of the part at index `i` in that order.

use std::cmp::Ordering;
use std::rc::Rc;

use flick_ir::Lang;

use super::{Control, FrameKind, Machine};
use crate::Known;
use crate::opt::eval::StopReason;
use crate::opt::eval::value::{DictValue, Env, SLOT_BYTES, Value, rc_str};

/// The class whose compiler-owned instance for a tuple or a record shows it.
const SHOW: &str = "Show";

/// A tuple or a record being shown, one part after another.
#[derive(Debug, Clone)]
pub(super) struct Shown<'a> {
    fields: Rc<Vec<DictValue<'a>>>,
    /// The labels of a record, in the order of `parts`; `None` for a tuple.
    labels: Option<Rc<Vec<Rc<str>>>>,
    parts: Rc<Vec<Value<'a>>>,
    text: String,
}

impl<'a> Machine<'a, '_> {
    /// Shows the tuple or record `arg` with the dictionaries `fields` of its parts.
    pub(super) fn show_structure(
        &mut self,
        fields: &Rc<Vec<DictValue<'a>>>,
        arg: Value<'a>,
    ) -> Result<Control<'a>, StopReason> {
        let (labels, parts) = match arg {
            Value::Tuple(items) => (None, items),
            Value::Record(entries) => {
                let count = u32::try_from(entries.len()).unwrap_or(u32::MAX);
                self.budget.charge_steps(count)?;
                self.budget
                    .charge_bytes(count.saturating_mul(SLOT_BYTES.saturating_mul(2)))?;
                let mut sorted = entries.to_vec();
                sorted.sort_by(|(a, _), (b, _)| utf16_order(a, b));
                let (labels, parts): (Vec<_>, Vec<_>) = sorted.into_iter().unzip();
                (Some(Rc::new(labels)), Rc::new(parts))
            }
            _ => return Err(StopReason::UnknownOp),
        };
        if parts.len() != fields.len() {
            return Err(StopReason::UnknownOp);
        }
        let open = if labels.is_some() { "{ " } else { "(" };
        self.budget.charge_bytes(2)?;
        let shown = Shown {
            fields: Rc::clone(fields),
            labels,
            parts,
            text: String::from(open),
        };
        self.show_part_from(shown, 0)
    }

    /// Resolves the `show` of the part `next`, or closes the text after the last.
    fn show_part_from(
        &mut self,
        mut shown: Shown<'a>,
        next: usize,
    ) -> Result<Control<'a>, StopReason> {
        let Some(dict) = shown.fields.get(next).cloned() else {
            let close = if shown.labels.is_some() { " }" } else { ")" };
            self.budget.charge_bytes(2)?;
            shown.text.push_str(close);
            return Ok(Control::Return(Value::String(rc_str(&shown.text))));
        };
        let (_, show) = self
            .lang
            .get(Lang::ShowMethod)
            .ok_or(StopReason::UnknownOp)?;
        self.push_frame(FrameKind::ShowPartMethod { shown, next }, Env::default())?;
        self.enter_method(dict, show, None, 0)
    }

    /// Applies `show`, the method of the part `next`, to that part.
    pub(super) fn show_part(
        &mut self,
        shown: Shown<'a>,
        next: usize,
        show: Value<'a>,
    ) -> Result<Control<'a>, StopReason> {
        let part = shown
            .parts
            .get(next)
            .cloned()
            .ok_or(StopReason::UnknownOp)?;
        self.push_frame(FrameKind::ShowPart { shown, next }, Env::default())?;
        self.apply(show, part)
    }

    /// Appends `part`, the shown part `next`, then goes on to the one after.
    pub(super) fn show_part_done(
        &mut self,
        mut shown: Shown<'a>,
        next: usize,
        part: Value<'a>,
    ) -> Result<Control<'a>, StopReason> {
        let Value::String(part) = part else {
            return Err(StopReason::UnsafeContext);
        };
        let separator = if next > 0 { ", " } else { "" };
        let label = shown
            .labels
            .as_ref()
            .and_then(|labels| labels.get(next).cloned());
        let label_len = label.as_ref().map_or(0, |l| l.len() + " = ".len());
        let len = separator.len() + label_len + part.len();
        self.budget
            .charge_bytes(u32::try_from(len).unwrap_or(u32::MAX))?;
        shown.text.push_str(separator);
        if let Some(label) = label {
            shown.text.push_str(&label);
            shown.text.push_str(" = ");
        }
        shown.text.push_str(&part);
        self.show_part_from(shown, next + 1)
    }
}

/// Whether `method` of the structural instance of `class` is the `show` the
/// runtimes define for a tuple or a record.
pub(super) fn shows_structure(class: &str, method: &str, lang: &Known<'_>) -> bool {
    class == SHOW && lang.get(Lang::ShowMethod).is_some_and(|(_, n)| n == method)
}

/// Labels in the order JS sorts object keys, by UTF-16 code unit.
fn utf16_order(a: &str, b: &str) -> Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use super::utf16_order;

    #[test]
    fn labels_sort_by_utf16_code_unit_as_js_sorts_keys() {
        // U+1F600 is the surrogate pair D83D DE00, below U+FF5E in UTF-16
        // although above it as a code point.
        assert_eq!(utf16_order("\u{1F600}", "\u{FF5E}"), Ordering::Less);
        assert_eq!(utf16_order("age", "email"), Ordering::Less);
        assert_eq!(utf16_order("b", "B"), Ordering::Greater);
    }
}
