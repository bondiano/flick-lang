//! A strict `[for …]` over known lists, and `show` of a known list.
//!
//! `Generate` collects what its `Yield`s produce; `Each` runs its body once per
//! element of a list. A list is shown as the built-in `Show (List a)` instance
//! defines it: `"["`, the shown elements joined by `", "`, then `"]"`.

use std::rc::Rc;

use flick_ir::{Expr, Lang, Pat};

use super::{Control, FrameKind, Machine};
use crate::Known;
use crate::opt::eval::StopReason;
use crate::opt::eval::pattern::{PatMatch, match_pat};
use crate::opt::eval::value::{DictValue, Env, SLOT_BYTES, Value, rc_str};

/// The instance whose `show` the evaluator runs for a list of shown elements.
const SHOW_LIST: &str = "Show (List a)";

impl<'a> Machine<'a, '_> {
    /// Runs `body` for the first element of `items` from `next` on that `pat`
    /// matches, with its names bound in `env`; the others are skipped.
    pub(super) fn each_next(
        &mut self,
        pat: &'a Pat,
        body: &'a Expr,
        items: Rc<Vec<Value<'a>>>,
        mut next: usize,
        env: Env<'a>,
    ) -> Result<Control<'a>, StopReason> {
        while let Some(item) = items.get(next).cloned() {
            next += 1;
            let PatMatch::Matched(mut binds) = match_pat(pat, item, self.budget)? else {
                self.budget.charge_steps(1)?;
                continue;
            };
            let mut body_env = env.clone();
            while let Some((name, val)) = binds.pop() {
                body_env = body_env.with(name, val);
            }
            let frame = FrameKind::EachNext {
                pat,
                body,
                items,
                next,
            };
            self.push_frame(frame, env)?;
            return Ok(Control::Eval {
                expr: body,
                env: body_env,
            });
        }
        Ok(Control::Return(Value::Unit))
    }

    /// Adds `value` to the nearest `Generate` of the current call.
    pub(super) fn yield_value(&mut self, value: Value<'a>) -> Result<Control<'a>, StopReason> {
        self.budget.charge_bytes(SLOT_BYTES)?;
        for frame in self.frames.iter_mut().rev() {
            match &mut frame.kind {
                FrameKind::Generate { items } => {
                    items.push(value);
                    return Ok(Control::Return(Value::Unit));
                }
                FrameKind::CallBoundary { .. } | FrameKind::LeaveGlobal { .. } => break,
                _ => {}
            }
        }
        Err(StopReason::UnknownOp)
    }

    /// Shows the list `arg` with the `show` of the element instance `element`.
    pub(super) fn show_list(
        &mut self,
        element: &DictValue<'a>,
        arg: Value<'a>,
    ) -> Result<Control<'a>, StopReason> {
        let Value::List(items) = arg else {
            return Err(StopReason::UnknownOp);
        };
        if items.is_empty() {
            self.budget.charge_bytes(2)?;
            return Ok(Control::Return(Value::String(rc_str("[]"))));
        }
        let (_, show) = self
            .lang
            .get(Lang::ShowMethod)
            .ok_or(StopReason::UnknownOp)?;
        self.push_frame(FrameKind::ShowListMethod { items }, Env::default())?;
        self.enter_method(element.clone(), show, None, 0)
    }

    /// Appends the shown element before `next` to `text`, then shows the next one.
    pub(super) fn show_list_next(
        &mut self,
        show: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        next: usize,
        mut text: String,
        shown: Option<Value<'a>>,
    ) -> Result<Control<'a>, StopReason> {
        if let Some(shown) = shown {
            let Value::String(shown) = shown else {
                return Err(StopReason::UnsafeContext);
            };
            let separator = if next > 1 { ", " } else { "[" };
            let len = u32::try_from(separator.len() + shown.len()).unwrap_or(u32::MAX);
            self.budget.charge_bytes(len)?;
            text.push_str(separator);
            text.push_str(&shown);
        }
        let Some(item) = items.get(next).cloned() else {
            self.budget.charge_bytes(1)?;
            text.push(']');
            return Ok(Control::Return(Value::String(rc_str(&text))));
        };
        let frame = FrameKind::ShowList {
            show: show.clone(),
            items,
            next: next + 1,
            text,
        };
        self.push_frame(frame, Env::default())?;
        self.apply(show, item)
    }
}

/// The element instance of `module.instance`, when its `method` is the `show`
/// of the built-in instance for lists.
pub(super) fn shown_list_element<'d, 'a>(
    module: &str,
    instance: &str,
    args: &'d [DictValue<'a>],
    method: &str,
    lang: &Known<'_>,
) -> Option<&'d DictValue<'a>> {
    let [element] = args else {
        return None;
    };
    let builtin = lang.get(Lang::Instances).is_some_and(|(m, _)| m == module);
    let show = lang.get(Lang::ShowMethod).is_some_and(|(_, n)| n == method);
    (builtin && show && instance == SHOW_LIST).then_some(element)
}
