//! A prototype, in the reference model, of rules that would insert a `mut`
//! block where a program omits it (`tests/check/fail/regions/implicit/`).
//! Each function of `tests/run/codegen/implicit_regions.fl` loses its blocks,
//! which the model then rejects as the compiler rejects the source without
//! them. Each rule inserts one again; the model checks the result against
//! the function's signature and runs the program with it.
//!
//! The rules see only terms and the schemes of globals, not the types of
//! locals: a reference to a `let` whose right side uses local state is a use,
//! a parameter never is. The functions of the corpus need no more.

use std::collections::HashSet;
use std::fs;
use std::rc::Rc;

use flick_model::check::check_program;
use flick_model::decls::Decls;
use flick_model::eval::Program;
use flick_model::syntax::{Arm, Const, Head, Name, Path, Storage, StorageOwner, Term};
use flick_model::types::{Stage, Type};

use super::{FUEL, root, run};

/// The region of every inserted block: an operation names the innermost one.
const IMPLICIT: &str = "implicit";

#[derive(Clone, Copy, Debug)]
enum Rule {
    /// The whole body of a function whose signature ends in a pure arrow.
    PureSignature,
    /// The body of each function, lambdas and local ones included, that uses
    /// local state reaching neither its parameters nor a captured `let`.
    Masking,
    /// The smallest expression that holds every use of local state.
    Smallest,
}

const RULES: [Rule; 3] = [Rule::PureSignature, Rule::Masking, Rule::Smallest];

/// Each function of the run case and whether each rule of `RULES` makes its
/// block-free body check against its signature.
const CASES: &[(&str, [bool; 3])] = &[
    ("answer", [true, true, true]),
    ("bumped", [false, true, true]),
    ("offsets", [false, true, false]),
    ("record_into", [false, true, true]),
    ("local_total_masked", [true, true, true]),
    ("nested", [true, true, true]),
    ("nested_explicit", [true, true, true]),
    ("merged", [true, true, true]),
    ("capped", [true, true, true]),
    ("snapshot_reader", [true, true, true]),
];

/// A rule applied to the first function gives the explicit second one.
const ELABORATES_TO: &[(Rule, &str, &str)] = &[
    (Rule::PureSignature, "answer", "answer"),
    (Rule::Masking, "local_total_masked", "local_total_masked"),
    (Rule::PureSignature, "nested_explicit", "nested"),
    (Rule::Smallest, "bumped", "bumped"),
    (Rule::Masking, "offsets", "offsets"),
    (Rule::Masking, "record_into", "record_into"),
];

fn is_block(f: &Term) -> bool {
    matches!(f, Term::Apply(Head::Const(Const::Storage(Storage::Block(_))), args) if args.is_empty())
}

fn block(body: Term) -> Term {
    Term::app(
        Term::konst(Const::Storage(Storage::Block(IMPLICIT.into()))),
        Term::lam("_", body),
    )
}

fn implicit_owner(op: &Storage) -> Storage {
    let owner = StorageOwner::Local(IMPLICIT.into());
    match op {
        Storage::Alloc(StorageOwner::Local(_), modes) => Storage::Alloc(owner, modes.clone()),
        Storage::Load(StorageOwner::Local(_), f) => Storage::Load(owner, f.clone()),
        Storage::AtomicLoad(StorageOwner::Local(_), f) => Storage::AtomicLoad(owner, f.clone()),
        Storage::Store(StorageOwner::Local(_), f) => Storage::Store(owner, f.clone()),
        Storage::Block(_) => Storage::Block(IMPLICIT.into()),
        other => other.clone(),
    }
}

/// The direct subterms of the forms a checked source function has.
fn children(t: &Term) -> Vec<&Term> {
    match t {
        Term::Lam(_, b) | Term::Field(b, _) | Term::Task(b) | Term::Await(b) => vec![b],
        Term::App(a, b)
        | Term::Let(_, _, a, b)
        | Term::LetRec(_, _, a, b)
        | Term::Update(a, _, b)
        | Term::Overlay(a, b)
        | Term::Provide(a, b) => vec![a, b],
        Term::Match(e, arms) | Term::Try(e, arms) => {
            let mut out = vec![&**e];
            for arm in arms.iter() {
                out.extend(arm.guard.as_ref());
                out.push(&arm.body);
            }
            out
        }
        Term::Tuple(xs) | Term::List(xs) | Term::Apply(_, xs) | Term::Structural(_, xs) => {
            xs.iter().collect()
        }
        Term::Record(fields) => fields.iter().map(|(_, x)| x).collect(),
        Term::Var(_) | Term::Global(_) | Term::Lit(_) | Term::Tag(_) | Term::Stuck(_) => vec![],
        other => panic!("no implicit region rule for {other:?}"),
    }
}

/// `term` with its direct subterms, in the order of `children`, mapped by `each`.
fn map(term: &Term, each: &mut dyn FnMut(&Term) -> Term) -> Term {
    let arms = |arms: &Rc<[Arm]>, each: &mut dyn FnMut(&Term) -> Term| -> Rc<[Arm]> {
        arms.iter()
            .map(|arm| Arm {
                pat: arm.pat.clone(),
                guard: arm.guard.as_ref().map(&mut *each),
                body: each(&arm.body),
            })
            .collect()
    };
    let rc = |sub: &Term, each: &mut dyn FnMut(&Term) -> Term| Rc::new(each(sub));
    let mut all = |subs: &Rc<[Term]>| subs.iter().map(&mut *each).collect::<Rc<[Term]>>();
    match term {
        Term::Tuple(subs) => return Term::Tuple(all(subs)),
        Term::List(subs) => return Term::List(all(subs)),
        Term::Apply(head, subs) => return Term::Apply(head.clone(), all(subs)),
        Term::Structural(class, subs) => return Term::Structural(class.clone(), all(subs)),
        _ => {}
    }
    match term {
        Term::Lam(name, body) => Term::Lam(name.clone(), rc(body, each)),
        Term::Field(body, label) => Term::Field(rc(body, each), label.clone()),
        Term::Task(body) => Term::Task(rc(body, each)),
        Term::Await(body) => Term::Await(rc(body, each)),
        Term::App(fun, arg) => Term::App(rc(fun, each), rc(arg, each)),
        Term::Let(name, sig, value, body) => {
            Term::Let(name.clone(), sig.clone(), rc(value, each), rc(body, each))
        }
        Term::LetRec(name, sig, value, body) => {
            Term::LetRec(name.clone(), sig.clone(), rc(value, each), rc(body, each))
        }
        Term::Update(record, label, value) => {
            Term::Update(rc(record, each), label.clone(), rc(value, each))
        }
        Term::Overlay(left, right) => Term::Overlay(rc(left, each), rc(right, each)),
        Term::Provide(layer, body) => Term::Provide(rc(layer, each), rc(body, each)),
        Term::Match(scrutinee, cases) => Term::Match(rc(scrutinee, each), arms(cases, each)),
        Term::Try(body, cases) => Term::Try(rc(body, each), arms(cases, each)),
        Term::Record(fields) => Term::Record(
            fields
                .iter()
                .map(|(label, value)| (label.clone(), each(value)))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// The function without its blocks; their operations name `IMPLICIT`.
fn erase(t: &Term) -> Term {
    match t {
        Term::App(f, arg) if is_block(f) => match &**arg {
            Term::Lam(_, body) => erase(body),
            other => panic!("a block takes a thunk, not {other:?}"),
        },
        _ => renamed(t, &mut erase),
    }
}

/// The function with every region it names renamed to `IMPLICIT`.
fn normalize(t: &Term) -> Term {
    renamed(t, &mut normalize)
}

fn renamed(t: &Term, f: &mut dyn FnMut(&Term) -> Term) -> Term {
    match t {
        Term::Apply(Head::Const(Const::Storage(op)), xs) => Term::Apply(
            Head::Const(Const::Storage(implicit_owner(op))),
            xs.iter().map(&mut *f).collect(),
        ),
        _ => map(t, f),
    }
}

/// `f` applied to the body of the function `t`: under its parameters and a
/// `match` of its last one, as `let f () = …` translates.
fn at_body(t: &Term, f: &mut dyn FnMut(&Term) -> Term) -> Term {
    let Term::Lam(x, body) = t else {
        return f(t);
    };
    let body = match &**body {
        Term::Lam(..) => at_body(body, f),
        Term::Match(scrutinee, arms)
            if matches!(&**scrutinee, Term::Var(y) if y == x)
                && arms.len() == 1
                && arms[0].guard.is_none() =>
        {
            let arm = Arm {
                pat: arms[0].pat.clone(),
                guard: None,
                body: f(&arms[0].body),
            };
            Term::Match(scrutinee.clone(), Rc::new([arm]))
        }
        other => f(other),
    };
    Term::Lam(x.clone(), Rc::new(body))
}

fn parameters(t: &Term) -> usize {
    match t {
        Term::Lam(_, b) => 1 + parameters(b),
        _ => 0,
    }
}

fn stage_after(t: &Type, arrows: usize) -> Option<&Stage> {
    match t {
        Type::Captured(t, _) => stage_after(t, arrows),
        Type::Fun(_, stage, _) if arrows == 1 => Some(stage),
        Type::Fun(_, _, result) => stage_after(result, arrows - 1),
        _ => None,
    }
}

fn local_stage(stage: &Stage) -> bool {
    matches!(stage, Stage::Runtime(row, _)
        if row.elems.keys().any(|p| &*p.module == "$storage" && &*p.name == "State"))
}

fn local_arrow(t: &Type) -> bool {
    match t {
        Type::Captured(t, _) => local_arrow(t),
        Type::Fun(_, stage, result) => local_stage(stage) || local_arrow(result),
        _ => false,
    }
}

/// The `let`s and parameters in scope, innermost last: whether each holds
/// local state and the depth of functions it was bound at.
type Scope = Vec<(Name, bool, usize)>;

struct Rules<'a> {
    decls: &'a Decls,
}

impl Rules<'_> {
    /// A use of local state on its own: an operation on a cell or a local
    /// array, a local arrow, or a local that holds local state.
    fn use_leaf(&self, t: &Term, scope: &Scope) -> bool {
        match t {
            Term::Global(p) => self
                .decls
                .values
                .get(p)
                .is_some_and(|s| local_arrow(&s.body)),
            Term::Var(x) => scope
                .iter()
                .rev()
                .find(|(y, ..)| y == x)
                .is_some_and(|b| b.1),
            Term::Apply(Head::Const(Const::LocalArray(..)), _) => true,
            Term::Apply(Head::Const(Const::Storage(op)), _) => matches!(
                op,
                Storage::Alloc(StorageOwner::Local(_), _)
                    | Storage::Load(StorageOwner::Local(_), _)
                    | Storage::AtomicLoad(StorageOwner::Local(_), _)
                    | Storage::Store(StorageOwner::Local(_), _)
            ),
            _ => false,
        }
    }

    /// Whether `t` uses local state, and whether one of those uses is a
    /// local bound outside the function at `depth`.
    fn uses(&self, t: &Term, scope: &mut Scope, depth: usize) -> (bool, bool) {
        if let Term::Var(x) = t {
            let bound = scope.iter().rev().find(|(y, ..)| y == x);
            let used = bound.is_some_and(|b| b.1);
            return (used, used && bound.is_some_and(|b| b.2 < depth));
        }
        if self.use_leaf(t, scope) {
            return (true, false);
        }
        match t {
            // an inserted block keeps what it uses
            Term::App(f, _) if is_block(f) => (false, false),
            Term::Lam(x, body) => {
                scope.push((x.clone(), false, depth + 1));
                let used = self.uses(body, scope, depth);
                scope.pop();
                used
            }
            Term::Let(x, _, value, body) => {
                let (used, free) = self.uses(value, scope, depth);
                scope.push((x.clone(), used, depth));
                let (rest, rest_free) = self.uses(body, scope, depth);
                scope.pop();
                (used || rest, free || rest_free)
            }
            _ => children(t).into_iter().fold((false, false), |(u, f), c| {
                let (cu, cf) = self.uses(c, scope, depth);
                (u || cu, f || cf)
            }),
        }
    }

    fn elaborate(&self, rule: Rule, path: &Path, erased: &Term) -> Term {
        let scheme = &self.decls.values[path];
        let stage = stage_after(&scheme.body, parameters(erased)).expect("a function");
        match rule {
            Rule::PureSignature if *stage == Stage::Pure => {
                at_body(erased, &mut |b| block(b.clone()))
            }
            // a local arrow takes its region from the caller
            Rule::PureSignature => erased.clone(),
            Rule::Masking | Rule::Smallest if local_stage(stage) => erased.clone(),
            Rule::Masking => self.mask(erased, &mut Scope::new(), 0).0,
            Rule::Smallest => {
                let mut scope = Scope::new();
                if self.uses(erased, &mut scope, 0).0 {
                    self.smallest(erased, &mut scope)
                } else {
                    erased.clone()
                }
            }
        }
    }

    /// Inserts blocks bottom-up at each function whose uses stay inside it;
    /// returns whether a use is left for the enclosing function.
    fn mask(&self, t: &Term, scope: &mut Scope, depth: usize) -> (Term, bool) {
        match t {
            Term::Lam(x, body) => {
                scope.push((x.clone(), false, depth + 1));
                let (body, _) = self.mask(body, scope, depth + 1);
                let (used, free) = self.uses(&body, scope, depth + 1);
                scope.pop();
                let lam = Term::Lam(x.clone(), Rc::new(body));
                if used && !free {
                    (at_body(&lam, &mut |b| block(b.clone())), false)
                } else {
                    (lam, used)
                }
            }
            Term::Let(x, s, value, body) => {
                let (value, used) = self.mask(value, scope, depth);
                scope.push((x.clone(), used, depth));
                let (body, rest) = self.mask(body, scope, depth);
                scope.pop();
                (
                    Term::Let(x.clone(), s.clone(), Rc::new(value), Rc::new(body)),
                    used || rest,
                )
            }
            _ if self.use_leaf(t, scope) => (t.clone(), true),
            _ => {
                let mut used = false;
                let t = map(t, &mut |c| {
                    let (c, u) = self.mask(c, scope, depth);
                    used |= u;
                    c
                });
                (t, used)
            }
        }
    }

    /// `t`, which uses local state, with a block around the smallest subterm
    /// that holds every use. A call stays whole, and a `let` whose name
    /// holds local state keeps the uses of that name in its body.
    fn smallest(&self, t: &Term, scope: &mut Scope) -> Term {
        let mut head = t;
        while let Term::App(f, _) = head {
            head = f;
        }
        if self.use_leaf(head, scope) {
            return block(t.clone());
        }
        let (bound, carries) = match t {
            Term::Lam(x, _) => (Some(x.clone()), false),
            Term::Let(x, _, value, _) => (Some(x.clone()), self.uses(value, scope, 0).0),
            _ => (None, false),
        };
        let kids = children(t);
        let used: Vec<bool> = kids
            .iter()
            .enumerate()
            .map(|(i, c)| {
                let inner = matches!(t, Term::Lam(..)) || (matches!(t, Term::Let(..)) && i == 1);
                if inner {
                    scope.push((bound.clone().expect("a binder"), carries, 0));
                }
                let u = self.uses(c, scope, 0).0;
                if inner {
                    scope.pop();
                }
                u
            })
            .collect();
        let Some(only) = used
            .iter()
            .position(|u| *u)
            .filter(|_| used.iter().filter(|u| **u).count() == 1)
        else {
            return block(t.clone());
        };
        let mut index = 0;
        map(t, &mut |c| {
            let i = index;
            index += 1;
            if i != only {
                return c.clone();
            }
            let inner = matches!(t, Term::Lam(..)) || (matches!(t, Term::Let(..)) && i == 1);
            if inner {
                scope.push((bound.clone().expect("a binder"), carries, 0));
            }
            let c = self.smallest(c, scope);
            if inner {
                scope.pop();
            }
            c
        })
    }
}

/// `text` without the numbers of the parameters the translation names `$pN`.
fn unnumbered(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        out.push(c);
        if c == '$' && chars.peek() == Some(&'p') {
            out.push(chars.next().expect("peeked"));
            while chars.peek().is_some_and(char::is_ascii_digit) {
                chars.next();
            }
        }
    }
    out
}

fn errors_of(decls: &Decls, path: &Path, term: Term) -> Vec<String> {
    let one = Program {
        globals: [(path.clone(), term)].into(),
        derived: HashSet::new(),
        statics: HashSet::new(),
    };
    let module: HashSet<Name> = [path.module.clone()].into();
    check_program(&one, decls, &module)
        .into_iter()
        .map(|(_, e)| format!("{}: {}", e.rule, e.message))
        .collect()
}

#[test]
fn rules_for_implicit_regions_match_their_explicit_forms() {
    let file = root().join("codegen/implicit_regions.fl");
    let expected = fs::read_to_string(file.with_extension("stdout")).expect("expected output");
    let modules = run::compile(&file).expect("explicit forms compile");
    let program = run::program(&modules);
    let decls = run::decls(&modules);
    let main = run::main_of(&modules).expect("main");
    let errors = run::check(&modules, &program);
    assert!(errors.is_empty(), "explicit forms check: {errors:?}");
    assert_eq!(run::run_main(&program, &main, FUEL).stdout, expected);
    let rules = Rules { decls: &decls };
    let path = |name: &str| Path::new("App.Main", name);
    for (name, accepted) in CASES {
        let path = path(name);
        let erased = erase(&program.globals[&path]);
        assert!(
            !errors_of(&decls, &path, erased.clone()).is_empty(),
            "`{name}` checks without its blocks"
        );
        for (rule, accepted) in RULES.into_iter().zip(accepted) {
            let elaborated = rules.elaborate(rule, &path, &erased);
            let errors = errors_of(&decls, &path, elaborated.clone());
            assert_eq!(
                errors.is_empty(),
                *accepted,
                "{rule:?} on `{name}`: {errors:?}"
            );
            if *accepted {
                let mut with = program.clone();
                with.globals.insert(path.clone(), elaborated);
                let ran = run::run_main(&with, &main, FUEL);
                assert_eq!(
                    ran.stdout, expected,
                    "{rule:?} on `{name}`: {:?}",
                    ran.outcome
                );
            }
        }
    }
    for (rule, from, to) in ELABORATES_TO {
        let erased = erase(&program.globals[&path(from)]);
        let elaborated = rules.elaborate(*rule, &path(from), &erased);
        let explicit = normalize(&program.globals[&path(to)]);
        assert_eq!(
            unnumbered(&format!("{elaborated:?}")),
            unnumbered(&format!("{explicit:?}")),
            "{rule:?} on `{from}` is not `{to}`"
        );
    }
}
