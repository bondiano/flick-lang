//! A region about the states of a machine, run in each of them.
//!
//! The kernel has no records and no arithmetic, and most parameters of a step
//! have values without end. The states that the machine can reach are few, and
//! they are found again here. A proposer only says how many it has found, and a
//! wrong number tells that it looked at something else.
//!
//! That a program has no other states is checked too: each function that builds
//! one is run for all that it can be given.

use std::collections::{BTreeMap, BTreeSet};

use flick_explore::sim::{DECISIONS, Unlike, same, states};
use flick_explore::{Explored, digest, values};
use flick_ir::{Constructor, Expr, ExprKind, IrType, Item, ItemKind, Module, TypeRef};
use flick_spec::{LABEL, Place, Reader, Term, known, machine, reached};
use sha2::{Digest, Sha256};

use super::{Instance, Source, Taken};
use crate::logic::rewrite::Reach;

/// Why the steps do not show that two sides are equal.
#[derive(Debug)]
pub(super) enum Steps {
    Different(Instance),
    Unknown(String),
    Exhausted,
}

/// The states of a machine with their type.
struct States {
    ty: TypeRef,
    all: Vec<Term>,
    digests: BTreeSet<String>,
}

/// All that each of some values can be.
struct Runs(Vec<Vec<Term>>);

impl Runs {
    fn count(&self) -> Result<usize, Steps> {
        let count = (self.0.iter()).try_fold(1_usize, |n, all| n.checked_mul(all.len()));
        (count.filter(|n| *n <= DECISIONS)).ok_or(Steps::Exhausted)
    }

    /// The values of the run `number`.
    fn run(&self, number: usize) -> Vec<Term> {
        let mut rest = number;
        let values = self.0.iter().map(|all| {
            let value = all[rest % all.len()].clone();
            rest /= all.len();
            value
        });
        values.collect()
    }
}

fn reader(modules: &[Module]) -> Reader<'_> {
    Reader::new(move |name| modules.iter().find(|ir| ir.name == name))
}

fn value(term: Term) -> Result<Term, Steps> {
    known(term, Place::default()).map_err(|why| Steps::Unknown(why.what))
}

impl Reach {
    /// The states of `machine`, a module and a name, in this revision.
    ///
    /// # Errors
    ///
    /// When it is no machine, when not every state and input can be tried, or
    /// when the program may have a state that the machine does not reach.
    pub fn of(source: &Source<'_>, machine: (&str, &str)) -> Result<Self, String> {
        Self::within(source, machine, &mut { u64::MAX })
    }

    /// The same for no more than `work`, as in [`Source::steps`].
    fn within(source: &Source<'_>, machine: (&str, &str), work: &mut u64) -> Result<Self, String> {
        let mut reader = reader(source.modules);
        reader.work = *work;
        let found = source.states(&mut reader, machine);
        *work = reader.work;
        found.map(|(reach, _)| reach).map_err(|why| match why {
            Steps::Unknown(why) => why,
            Steps::Exhausted | Steps::Different(_) => Unlike::Exhausted.to_string(),
        })
    }
}

impl Source<'_> {
    fn states(
        &self,
        reader: &mut Reader<'_>,
        (module, name): (&str, &str),
    ) -> Result<(Reach, States), Steps> {
        let shown = format!("`{module}.{name}`");
        let marked = (self.modules.iter())
            .find(|ir| ir.name == module)
            .and_then(|ir| ir.labels.get(name))
            .is_some_and(|label| label.kind == LABEL);
        if !marked {
            return Err(Steps::Unknown(format!("{shown} is no machine")));
        }
        let found = machine(reader, (module, name), None);
        let found = found.map_err(|why| Steps::Unknown(why.what))?;
        let all = states(reader, Explored::Machine(&found)).map_err(|why| match why {
            Unlike::Exhausted => Steps::Exhausted,
            why => Steps::Unknown(why.to_string()),
        })?;
        let states = States {
            digests: all.iter().map(digest).collect(),
            ty: found.state,
            all,
        };
        self.no_others(reader, &states)?;
        let mut hasher = Sha256::new();
        states.digests.iter().for_each(|one| hasher.update(one));
        let reach = Reach {
            machine: (module.to_owned(), name.to_owned()),
            states: states.all.len(),
            digest: hasher.finalize().into(),
        };
        Ok((reach, states))
    }

    /// Checks that a value of the type of `states` is one of them, in any run of
    /// the program. What builds one gives it back, and when it is given states of
    /// the machine, it gives such states.
    fn no_others(&self, reader: &mut Reader<'_>, states: &States) -> Result<(), Steps> {
        let IrType::Named { module, name, .. } = &*states.ty else {
            return Err(Steps::Unknown(
                "the states have no type of their own".into(),
            ));
        };
        // no source has a name with a `$`: another package or a host makes none
        let sealed = (reader.declaration(module, name)).is_some_and(|decl| {
            !decl.constructors.is_empty() && decl.constructors.iter().all(|c| c.name.contains('$'))
        });
        if !sealed {
            let why = format!("code outside the program may make a `{module}.{name}`");
            return Err(Steps::Unknown(why));
        }
        let builds = |con: &Constructor| (&con.module, &con.ty) == (module, name);
        for ir in self.modules {
            for item in &ir.items {
                let mut built = 0;
                item.each_body(&mut |body| {
                    body.walk_preorder(&mut |e| {
                        built += usize::from(matches!(&e.kind, ExprKind::Con(con) if builds(con)));
                    });
                });
                let hosted = match &item.kind {
                    ItemKind::Foreign(foreign) => {
                        foreign.ty.iter().any(|ty| states.in_type(ty, reader))
                    }
                    _ => false,
                };
                if built > 0 || hosted {
                    gives_states((ir, item), built, &builds, reader, states)?;
                }
            }
        }
        Ok(())
    }

    /// Checks that `after`, this program with all of its changes, has the states
    /// of the evidence too. One change may bring a state that another change
    /// relies on never to see.
    pub(super) fn keeps_states(
        &self,
        after: &[Module],
        claimed: &Reach,
        work: &mut u64,
    ) -> Result<(), String> {
        let changed = |ir: &Module| after.iter().find(|new| new.name == ir.name).cloned();
        let modules: Vec<_> = (self.modules.iter())
            .map(|ir| changed(ir).unwrap_or_else(|| ir.clone()))
            .collect();
        let source = Source {
            modules: &modules,
            ..*self
        };
        let (module, name) = &claimed.machine;
        let reach = Reach::within(&source, (module, name), work)?;
        if reach == *claimed {
            return Ok(());
        }
        Err(format!(
            "`{module}.{name}` has other states after the changes"
        ))
    }

    /// Runs the region and `candidate` for all that their locals can be. Gives
    /// how many runs there were. What the runs take is taken from `work`, and
    /// nothing is left of it when it was not enough.
    pub(super) fn steps(
        &self,
        taken: &Taken<'_>,
        candidate: &Expr,
        claimed: &Reach,
        work: &mut u64,
    ) -> Result<usize, Steps> {
        let mut reader = reader(self.modules);
        reader.work = *work;
        let runs = self.runs(taken, candidate, claimed, &mut reader);
        *work = reader.work;
        runs
    }

    fn runs<'s>(
        &'s self,
        taken: &Taken<'s>,
        candidate: &'s Expr,
        claimed: &Reach,
        reader: &mut Reader<'s>,
    ) -> Result<usize, Steps> {
        let (module, name) = &claimed.machine;
        let (reach, states) = self.states(reader, (module, name))?;
        if reach != *claimed {
            return Err(Steps::Unknown(format!(
                "`{module}.{name}` has other states than the {} of the evidence",
                claimed.states
            )));
        }
        let sides = [taken.region.body, candidate];
        let (names, all): (Vec<_>, Vec<_>) =
            states.domains(taken, sides, reader)?.into_iter().unzip();
        let all = Runs(all);
        let runs = all.count()?;
        for run in 0..runs {
            let locals: Vec<_> = names.iter().cloned().zip(all.run(run)).collect();
            let mut give = |side| value(reader.given(side, &locals));
            let (region, candidate) = (give(sides[0])?, give(sides[1])?);
            if !same(&region, &candidate) {
                let locals = locals.into_iter();
                return Err(Steps::Different(Instance {
                    locals: locals
                        .map(|(name, value)| (name, value.to_string()))
                        .collect(),
                    region: region.to_string(),
                    candidate: candidate.to_string(),
                }));
            }
        }
        Ok(runs)
    }
}

/// Runs a function that builds states for all that it can be given.
fn gives_states(
    (ir, item): (&Module, &Item),
    built: usize,
    builds: &impl Fn(&Constructor) -> bool,
    reader: &mut Reader<'_>,
    states: &States,
) -> Result<(), Steps> {
    let unknown = |name: &str| {
        let why = format!("`{}.{name}` may make another state", ir.name);
        Steps::Unknown(why)
    };
    let ItemKind::Value { name, ty, body, .. } = &item.kind else {
        return Err(unknown("a function of the host or a class"));
    };
    if given_back(body, builds) != built {
        return Err(unknown(name));
    }
    let mut runs = Runs(Vec::new());
    let mut ty = ty.as_ref().ok_or_else(|| unknown(name))?;
    while let IrType::Fun { param, result, .. } = &**ty {
        runs.0
            .push(states.values(param, reader).ok_or_else(|| unknown(name))?);
        ty = result;
    }
    let function = reader.global(&ir.name, name, body.span);
    for run in 0..runs.count()? {
        let given = value(reader.value(&function, runs.run(run), body.span))?;
        let mut waiting = vec![&given];
        while let Some(part) = waiting.pop() {
            let state = matches!(&*states.ty, IrType::Named { module, name, .. }
                if matches!(part, Term::Con(con, _) if (&con.module, &con.ty) == (module, name)));
            if state && !states.digests.contains(&digest(part)) {
                return Err(unknown(name));
            }
            waiting.extend(part.children());
        }
    }
    Ok(())
}

/// How many of the constructors in `e` that `is` names build a part of its
/// value, and of nothing that `e` uses in another way.
fn given_back(e: &Expr, is: &impl Fn(&Constructor) -> bool) -> usize {
    let sum = |all: &[Expr]| all.iter().map(|e| given_back(e, is)).sum::<usize>();
    match &e.kind {
        ExprKind::Con(con) => usize::from(is(con)),
        ExprKind::Lambda { body, .. } => given_back(body, is),
        ExprKind::Block(_, last) => given_back(last, is),
        ExprKind::If(_, yes, no) => given_back(yes, is) + given_back(no, is),
        ExprKind::Match(_, arms) => arms.iter().map(|arm| given_back(&arm.body, is)).sum(),
        ExprKind::App { .. } => {
            let (mut head, mut built) = (e, 0);
            while let ExprKind::App { func, arg, .. } = &head.kind {
                built += given_back(arg, is);
                head = func;
            }
            match &head.kind {
                ExprKind::Con(con) => built + usize::from(is(con)),
                _ => 0,
            }
        }
        ExprKind::Tuple(items) | ExprKind::List(items) => sum(items),
        _ => 0,
    }
}

impl States {
    /// Whether a value of a type may hold a state, or a function that takes or
    /// gives one.
    fn in_type(&self, ty: &TypeRef, reader: &Reader<'_>) -> bool {
        let mut seen = BTreeSet::new();
        let mut waiting = vec![ty.clone()];
        while let Some(ty) = waiting.pop() {
            if ty == self.ty {
                return true;
            }
            ty.each_child(&mut |part| waiting.push(part.clone()));
            if let IrType::Named { module, name, .. } = &*ty
                && seen.insert((module.clone(), name.clone()))
                && let Some(decl) = reader.declaration(module, name)
            {
                let fields = decl.constructors.iter().flat_map(|c| &c.fields);
                waiting.extend(fields.chain(&decl.alias).cloned());
            }
        }
        false
    }

    /// Every value of a type, if there are few.
    fn values(&self, ty: &TypeRef, reader: &Reader<'_>) -> Option<Vec<Term>> {
        if *ty == self.ty {
            return Some(self.all.clone());
        }
        // one that holds a state has more values than there are
        (!self.in_type(ty, reader)).then(|| values(&reached(reader, &[ty]), ty))?
    }

    /// What each local around the region that one of the sides reads can be.
    fn domains(
        &self,
        taken: &Taken<'_>,
        sides: [&Expr; 2],
        reader: &Reader<'_>,
    ) -> Result<Vec<(String, Vec<Term>)>, Steps> {
        let mut read = BTreeSet::new();
        for side in sides {
            side.walk_preorder(&mut |e| {
                if let ExprKind::Local(name) = &e.kind {
                    read.insert(name.as_str());
                }
            });
        }
        let around: BTreeMap<&str, Option<&TypeRef>> = (taken.scope.locals.iter())
            .map(|(name, ty)| (name.as_str(), ty.as_ref()))
            .collect();
        // a name that is not around is one that a side binds itself
        let locals = read
            .into_iter()
            .filter_map(|name| Some((name, *around.get(name)?)));
        let domains = locals.map(|(name, ty)| {
            let all = ty.and_then(|ty| self.values(ty, reader));
            let unknown = || Steps::Unknown(format!("not every value of `{name}` can be tried"));
            Ok((name.to_owned(), all.ok_or_else(unknown)?))
        });
        domains.collect()
    }
}
