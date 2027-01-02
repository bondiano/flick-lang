//! The type of a proof that another proof uses: a function of a value for
//! each parameter and of a proof of each premise. The logic compares terms
//! and reads no type, so what a lemma takes is settled here.

use super::Checker;
use super::kinds::Kind;
use super::lang::Lang;
use super::proof_decls::{GoalType, ProofInfo, proof_type};
use super::ty::{Binder, Type};
use super::typing::{Range, Ref, range};
use crate::logic::{LEMMAS, LISTS, TUPLES, Ty};
use crate::source::Span;

impl ProofInfo {
    /// Its type, for every type its variables stand for. A proof of no
    /// equation, or one outside the domain, has none: it is no lemma.
    pub fn lemma(&self) -> Option<Type> {
        let GoalType::Equal(goal) = &self.goal else {
            return None;
        };
        let mut names = Vec::new();
        let result = proof_type(type_of(goal, &mut names)?);
        let params = self.params.iter().zip(&self.premise);
        let body = params.rev().try_fold(result, |ty, (param, premise)| {
            let param = type_of(param, &mut names)?;
            let param = if *premise { proof_type(param) } else { param };
            Some(Type::pure_fun(param, ty))
        })?;
        let binder = |name| Binder::new(name, Kind::Type);
        Some(Type::Forall {
            vars: names.into_iter().map(binder).collect(),
            constraints: Vec::new(),
            body: Box::new(body),
        })
    }
}

/// `ty` of the logic as a type of the checker; the variables go to `names`.
fn type_of(ty: &Ty, names: &mut Vec<String>) -> Option<Type> {
    Some(match ty {
        Ty::Rigid(name) => {
            if !names.contains(name) {
                names.push(name.clone());
            }
            Type::Var(name.clone())
        }
        Ty::Bool => Type::lang(Lang::Bool),
        Ty::Int => Type::lang(Lang::Int),
        Ty::Fun(a, b) => Type::pure_fun(type_of(a, names)?, type_of(b, names)?),
        Ty::Data { module, name, args } => {
            let args = args.iter().map(|a| type_of(a, names));
            let args: Vec<Type> = args.collect::<Option<_>>()?;
            match module.as_str() {
                TUPLES => Type::Tuple(args),
                LISTS => Type::apps(Type::lang(Lang::List), args),
                _ => Type::apps(Type::con(module, name), args),
            }
        }
        Ty::Refused(_) => return None,
    })
}

impl Checker<'_> {
    /// `M.name` in a proof, of a proof of the imported module `M`, which the
    /// logic checks once it replays the proof.
    pub(super) fn imported_lemma(
        &mut self,
        qualifier: &str,
        name: &str,
        span: Span,
    ) -> Option<Type> {
        self.cx.proof?;
        let (module, Some(interface)) = self.env.qualified_module(qualifier)? else {
            return None;
        };
        if !interface.proofs.iter().any(|p| p == name) {
            return None;
        }
        let lemma = interface.lemmas.get(name).cloned();
        let name = format!("{module}.{name}");
        Some(self.use_lemma(name, lemma.as_ref(), range(span)))
    }

    /// `name` in a proof, of the proof itself, of a proof before it in this
    /// module, or in an earlier phrase of the REPL.
    pub(super) fn lemma(&mut self, name: &str, at: Range) -> Option<Type> {
        if let Some((own, ty)) = &self.cx.own_proof
            && own == name
        {
            let (module, name) = (LEMMAS.into(), name.to_owned());
            self.typing.names.insert(at, Ref::Value { module, name });
            return Some(ty.clone());
        }
        if let Some(proof) = self.typing.proofs.iter().find(|p| p.name == name) {
            let lemma = proof.lemma();
            return Some(self.use_lemma(name.to_owned(), lemma.as_ref(), at));
        }
        let (module, lemma) = self.env.repl_lemma(name)?;
        let (name, lemma) = (format!("{module}.{name}"), lemma.cloned());
        Some(self.use_lemma(name, lemma.as_ref(), at))
    }

    /// The type of one use of a lemma. A proof is erased, so its type
    /// variables ask nothing of the types they stand for.
    fn use_lemma(&mut self, name: String, lemma: Option<&Type>, at: Range) -> Type {
        let module = LEMMAS.into();
        self.typing.names.insert(at, Ref::Value { module, name });
        let Some(Type::Forall { vars, body, .. }) = lemma else {
            return self.store.fresh();
        };
        let subst: Vec<(String, Type)> = (vars.iter())
            .map(|v| (v.name.clone(), self.store.fresh()))
            .collect();
        body.substitute(&subst)
    }
}
