//! What a value reaches of storage that only its owner may use: a part
//! that is not `Send`. The capture row of a closure holds an element for
//! such storage, so a value reaches it as a value of `File s` reaches `s`
//! (`regions/captures.rs`). The variables of a type and the qualifiers
//! inside it count where they occur, so a named type reaches the storage
//! through its own fields only: what its module derives for its arguments.

use super::contract::arity;
use super::nominal::{PLAIN, kinded};
use super::{Verdict, Walk};
use crate::types::Checker;
use crate::types::classes::{Dict, has_metas};
use crate::types::env::Form;
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;

/// What an argument may need, weakest first.
const NEEDS: [Lang; 3] = [Lang::Send, Lang::Share, Lang::DeepImmutable];

impl Checker<'_> {
    /// Whether a value of `ty` reaches storage that only its owner may use,
    /// apart from what the variables of `ty` and the qualifiers inside it
    /// stand for. `bounded` when a qualifier around it says what its
    /// functions capture.
    pub(in crate::types) fn reaches_owner(&self, ty: &Type, bounded: bool) -> bool {
        let (head, args) = ty.spine();
        if let Type::Con { module, name } = head
            && let Some(def) = self.env.type_def(module, name)
            && !matches!(def.form, Form::TypeLet { .. })
        {
            if PLAIN.iter().any(|&item| lang::is(item, module, name)) {
                return false;
            }
            // a head without its arguments is no value: its application is
            if args.len() < arity(&def.kind) {
                return false;
            }
            return match self.owner_need_cached((module, name), bounded) {
                None => true,
                // the arguments reach what they reach where they occur
                Some(Lang::Send) => false,
                Some(_) => !self.reach_holds(ty, bounded),
            };
        }
        !self.reach_holds(ty, bounded)
    }

    /// [`Self::owner_need`], read once. The module's own types are read while
    /// its declarations are still being entered: an answer about one holds
    /// until the next declaration, an imported type's is final.
    fn owner_need_cached(&self, (module, name): (&str, &str), bounded: bool) -> Option<Lang> {
        let own = *module == self.env.module;
        let now = self.env.generation;
        let key = (module.to_owned(), name.to_owned(), bounded);
        let cached = self.classes.owner_heads.borrow().get(&key).copied();
        match cached {
            Some((read_at, need)) if !own || read_at == now => need,
            _ => {
                let need = self.owner_need((module, name), bounded);
                let mut heads = self.classes.owner_heads.borrow_mut();
                heads.insert(key, (now, need));
                need
            }
        }
    }

    /// Whether the declaration of the type `ty` applies already settles that
    /// no arguments make its fields `Send`. A type whose argument grows on
    /// each level fails only at the depth limit, too slow to ask each time.
    /// Only a walk can tell of a type not inferred yet, or with an error in it.
    fn head_reaches_owner(&self, ty: &Type, bounded: bool) -> bool {
        let (Type::Con { module, name }, args) = ty.spine() else {
            return false;
        };
        self.env.type_def(module, name).is_some_and(|def| {
            !matches!(def.form, Form::TypeLet { .. })
                && args.len() >= arity(&def.kind)
                && !has_metas(ty)
                && !ty.contains(&mut |t| matches!(t, Type::Error))
                && self.owner_need_cached((module, name), bounded).is_none()
        })
    }

    /// Whether a value of `ty` reaches no storage that only its owner may
    /// use through its own parts, its arguments included.
    pub(in crate::types) fn reach_holds(&self, ty: &Type, bounded: bool) -> bool {
        // the variables counted are those of the type as inference solved it;
        // a type still waiting on a computation is read again once it reduces
        let ty = self.zonk(ty);
        !self.head_reaches_owner(&ty, bounded)
            && !matches!(
                self.capability(&ty, &[], &mut Walk::reach(&ty, bounded), 0),
                Verdict::Fails(_)
            )
    }

    /// Why a value of `ty` reaches storage that only its owner may use, apart
    /// from what the variables of `ty` stand for; `None` when it does not.
    pub(in crate::types) fn owner_reach(&self, ty: &Type) -> Option<String> {
        let ty = self.zonk(ty);
        match self.capability(&ty, &[], &mut Walk::reach(&ty, false), 0) {
            Verdict::Fails(why) => Some(why),
            _ => None,
        }
    }

    /// Whether a value of `ty` is already known to reach no storage that only
    /// its owner may use (`Verdict::Holds`, not waiting on an unsolved meta).
    pub(in crate::types) fn reach_definitely_holds(&self, ty: &Type, bounded: bool) -> bool {
        let ty = self.zonk(ty);
        !self.head_reaches_owner(&ty, bounded)
            && matches!(
                self.capability(&ty, &[], &mut Walk::reach_known(&ty, bounded), 0),
                Verdict::Holds
            )
    }

    /// Whether `ty` is `Send` under `givens` when only the variables in
    /// `counted` stand for what they hold where they occur.
    pub(in crate::types) fn sends_counting(
        &self,
        ty: &Type,
        counted: Vec<Type>,
        givens: &[Type],
    ) -> bool {
        // a given may name the whole type, so only without one is its head enough
        if givens.is_empty() && self.head_reaches_owner(ty, false) {
            return false;
        }
        let mut walk = Walk::reach(ty, false);
        walk.reach = Some(counted);
        let closed = (!givens.is_empty()).then(|| self.closure_cached(givens));
        let slice = closed.as_deref().map_or(&[][..], |c| c.atomic.as_slice());
        !matches!(self.capability(ty, slice, &mut walk, 0), Verdict::Fails(_))
    }

    /// The weakest capability every argument of `module.name` must have for
    /// its own fields to be `Send`; `None` when no argument can give it.
    fn owner_need(&self, (module, name): (&str, &str), bounded: bool) -> Option<Lang> {
        let def = self.env.type_def(module, name)?;
        let arity = arity(&def.kind);
        let params: Vec<Type> = (0..arity).map(|i| Type::Var(format!("${i}"))).collect();
        let applied = params.iter().fold(Type::con(module, name), |head, param| {
            Type::app(head, param.clone())
        });
        let held = kinded(&def.kind, arity);
        let mut stuck = false;
        let found = NEEDS.into_iter().find(|&need| {
            let givens: Vec<(Type, Dict)> = held
                .iter()
                .map(|&i| {
                    let c = Type::app(Type::lang(need), params[i].clone());
                    let shown = self.show_exact(&c);
                    (c, Dict::Given(shown))
                })
                .collect();
            let mut walk = Walk::reach(&applied, bounded);
            match self.capability(&applied, &givens, &mut walk, 0) {
                Verdict::Holds => true,
                Verdict::Stuck => {
                    stuck = true;
                    false
                }
                Verdict::Fails(_) => false,
            }
        });
        // fields that wait on a computation over the arguments are read in
        // each application, once the arguments let it reduce
        found.or(stuck.then_some(Lang::DeepImmutable))
    }

    /// Whether an `atomic` slot of `payload` can be shared: its payload is
    /// `Share`. A variable of the payload is not known to be.
    pub(in crate::types) fn shares_slot(&self, payload: &Type) -> bool {
        let payload = self.zonk(payload);
        let mut walk = Walk::reach(&payload, true);
        walk.class = Lang::Share;
        matches!(self.capability(&payload, &[], &mut walk, 0), Verdict::Holds)
    }
}
