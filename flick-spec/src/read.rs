//! Reads pure code as terms: calls are replaced by what they compute, and
//! code that no term can say becomes [`Term::Unsupported`] where it stands.

mod block;
mod cells;
mod effects;
mod form;
mod host;
mod operators;
mod pattern;
mod same;
mod ways;

use std::collections::BTreeMap;
use std::ptr;
use std::rc::Rc;

use flick_ir::{
    Constructor, Expr, ExprKind, IrType, ItemKind, Lit, Module, Param, Span, TypeDecl,
    operation_arity,
};

use crate::literal;
use crate::term::{Con, Place, Term, Unsupported};

use effects::{Left, Operations};
pub(crate) use form::number;
use form::{FORM, moves, noun, numbers, overlaid, overlay, placed};
use host::Host;
pub use host::known_host;
use ways::Way;

/// How much one decision may take: an expression is one, and a local as much
/// as the term it stands for, since the term is written out at each use.
const FUEL: usize = 200_000;

/// What a reading takes of [`Reader::work`] besides its code.
const READING: u64 = 100;
/// How deep expressions, calls and undecided arms may nest.
const DEPTH: usize = 200;

/// The locals in scope. Their names are unique in a definition.
/// Each closure keeps one, so they share the values.
type Env = Rc<BTreeMap<String, Rc<Term>>>;

/// A function that waits for the rest of its arguments.
#[derive(Clone)]
struct Function<'a> {
    code: Code<'a>,
    /// The name of a definition of a module.
    name: Option<String>,
    /// Which function it is, whatever it has taken. A definition of a module
    /// is the same one each time, and one in a body is another each time.
    made: Option<usize>,
    taken: Vec<Term>,
}

/// A function by the address of its body and by which one it is.
type This = (*const Expr, Option<usize>);

#[derive(Clone)]
enum Code<'a> {
    Lambda(&'a [Param], &'a Expr, Env),
    Con(Con, usize),
    /// An operation of an effect, with how many arguments it takes.
    Perform(&'a str, &'a str, usize),
    Host(Host, usize),
    /// The fields of a record in local state, which code writes in place.
    Cells(Vec<(String, Term)>),
}

/// Gives a module by its name.
type Modules<'a> = dyn Fn(&str) -> Option<&'a Module> + 'a;

pub struct Reader<'a> {
    modules: Box<Modules<'a>>,
    functions: Vec<Function<'a>>,
    /// The functions being read, each with the numbers it got.
    running: Vec<(This, Vec<Option<i64>>)>,
    /// The operations of the handlers around the code being read.
    handlers: Vec<Operations<'a>>,
    /// Why the code being read does not go on, up to the handler that takes it.
    left: Option<Left>,
    /// The first unknown code in the body of the handler being read. It may
    /// never come back, so an error after it is not certain.
    unknown: Option<Unsupported>,
    /// How many functions there were when the branch being read began: local
    /// state among them is that of the other branch too.
    shared: usize,
    fuel: usize,
    depth: usize,
    /// Whether whole numbers have no size.
    unbounded: bool,
    /// How many items a list may have whose length is not known. None when no
    /// code takes such a list apart.
    pub longest: Option<usize>,
    /// Whether a function of the program is read once for each way that its
    /// conditions go. Code that only some ways run may then raise an error or
    /// write what the code after it reads, and the ways are more.
    pub parts: bool,
    /// What all readings together may still take.
    pub work: u64,
    way: Option<Way>,
}

/// What a pattern binds.
type Bound = Vec<(String, Term)>;

impl<'a> Reader<'a> {
    /// Reads code of the modules that `modules` gives by their names.
    pub fn new(modules: impl Fn(&str) -> Option<&'a Module> + 'a) -> Self {
        Self {
            modules: Box::new(modules),
            functions: Vec::new(),
            running: Vec::new(),
            handlers: Vec::new(),
            left: None,
            unknown: None,
            shared: 0,
            fuel: FUEL,
            depth: 0,
            unbounded: false,
            longest: None,
            parts: false,
            work: u64::MAX,
            way: None,
        }
    }

    pub fn module(&self, name: &str) -> Option<&'a Module> {
        (self.modules)(name)
    }

    pub fn declaration(&self, module: &str, ty: &str) -> Option<&'a TypeDecl> {
        self.module(module)?.types.iter().find(|t| t.name == ty)
    }

    /// The value `name` of `module`.
    pub fn global(&mut self, module: &str, name: &str, at: Span) -> Term {
        if let Some((host, arity)) = Host::named(module, name) {
            return self.code(Code::Host(host, arity), None);
        }
        let found = self.module(module).and_then(|m| {
            m.items.iter().find_map(|item| match &item.kind {
                ItemKind::Value {
                    name: n,
                    dicts,
                    body,
                    ..
                } if n == name => Some(dicts.is_empty().then_some(body)),
                _ => None,
            })
        });
        let shown = || format!("`{module}.{name}`");
        match found {
            Some(Some(body)) => {
                let term = self.expr(body, &Env::default());
                if let Term::Function(id) = term {
                    let function = &mut self.functions[id];
                    function.name.get_or_insert_with(shown);
                    function.made = None;
                }
                term
            }
            Some(None) => Term::unsupported(format!("{}, a function of a class", shown()), at),
            None => Term::unsupported(format!("{}, code of the host", shown()), at),
        }
    }

    /// What was read before takes nothing from what is read next.
    pub fn refresh(&mut self) {
        // code over a list is read for each length that it may have
        self.fuel = if self.longest.is_some() {
            5 * FUEL
        } else {
            FUEL
        };
        self.work = self.work.saturating_sub(READING);
        self.left = None;
        self.unknown = None;
    }

    /// What a function of two arguments gives.
    pub fn decide(&mut self, function: Term, state: Term, input: Term, at: Span) -> Term {
        self.refresh();
        let of_input = self.apply(function, state, at);
        self.apply(of_input, input, at)
    }

    /// What a condition of a spec says of the values it is given. It computes
    /// over all whole numbers, so that a sum that wraps around in the program
    /// does not hide in the condition too.
    pub fn holds(&mut self, condition: &Term, given: Vec<Term>) -> Term {
        let Term::Function(id) = condition else {
            return condition.clone();
        };
        let Code::Lambda(_, body, _) = self.functions[*id].code else {
            return condition.clone();
        };
        let at = body.span;
        let given = given.into_iter().map(Term::unbounded).collect();
        self.unbounded = true;
        let answer = self.value(condition, given, at);
        self.unbounded = false;
        answer
    }

    /// What a function of the program gives for values, which is no function.
    pub fn value(&mut self, function: &Term, given: Vec<Term>, at: Span) -> Term {
        if self.parts {
            return self.ways(&mut |reader| reader.once(function, given.clone(), at));
        }
        self.once(function, given, at)
    }

    fn once(&mut self, function: &Term, given: Vec<Term>, at: Span) -> Term {
        self.refresh();
        let known = self.functions.len();
        let answer =
            (given.into_iter()).fold(function.clone(), |f, value| self.apply(f, value, at));
        // a search asks often
        self.functions.truncate(known);
        answer
    }

    /// What an expression gives where its locals have these values.
    pub fn given(&mut self, e: &'a Expr, locals: &[(String, Term)]) -> Term {
        self.refresh();
        let known = self.functions.len();
        let locals = locals.iter().cloned();
        let env = locals.map(|(name, value)| (name, Rc::new(value))).collect();
        let answer = self.expr(e, &Rc::new(env));
        self.functions.truncate(known);
        answer
    }

    fn literal(&self, lit: &Lit) -> Term {
        let lit = literal::plain(lit);
        Term::Lit(if self.unbounded {
            literal::unbounded(&lit)
        } else {
            lit
        })
    }

    pub fn apply(&mut self, function: Term, argument: Term, at: Span) -> Term {
        if self.left.is_some() {
            return effects::gone(at);
        }
        match function {
            Term::Function(id) => {
                let mut function = self.functions[id].clone();
                function.taken.push(argument);
                let given = self.run(function, at);
                self.noted(given)
            }
            Term::If(test, yes, no) => {
                let test = Box::new(self.settled(*test));
                if let Some(holds) = test.as_bool() {
                    return self.apply(*if holds { yes } else { no }, argument, at);
                }
                let yes = self.branch(at, |reader| reader.apply(*yes, argument.clone(), at));
                let no = self.branch(at, |reader| reader.apply(*no, argument, at));
                Term::choose(*test, yes, no)
            }
            unknown @ Term::Unsupported(_) => unknown,
            _ => self.noted(Term::unsupported(
                "a call of a function the machine is given",
                at,
            )),
        }
    }

    fn run(&mut self, function: Function<'a>, at: Span) -> Term {
        let Function {
            code,
            name,
            made,
            taken,
        } = function;
        match code {
            Code::Con(mut con, arity) if taken.len() == arity => {
                con.at = Place(Some(at));
                Term::Con(con, taken)
            }
            Code::Lambda(params, body, env) if taken.len() == params.len() => {
                let of = (name.as_deref(), made);
                let term = self.enter(of, (params, body, &env), &taken, at);
                placed(term, name.as_deref(), at)
            }
            Code::Perform(effect, op, arity) if taken.len() == arity => {
                self.perform((effect, op), taken, at)
            }
            Code::Host(host, arity) if taken.len() == arity => self.host(host, taken, at),
            code => self.function(Function {
                code,
                name,
                made,
                taken,
            }),
        }
    }

    /// What the body gives for the values of the parameters.
    fn enter(
        &mut self,
        (name, made): (Option<&str>, Option<usize>),
        (params, body, env): (&'a [Param], &'a Expr, &Env),
        taken: &[Term],
        at: Span,
    ) -> Term {
        let what = |why: &str| match name {
            Some(name) => format!("{name}, {why}"),
            None => why.to_owned(),
        };
        let numbers = numbers(taken);
        let this = (ptr::from_ref(body), made);
        let mut running = self.running.iter().rev();
        let before = running.find(|(of, _)| *of == this);
        if before.is_some_and(|(_, before)| !moves(before, &numbers)) {
            return Term::unsupported(what("a function that calls itself"), at);
        }
        let mut bound = Vec::new();
        for (param, value) in params.iter().zip(taken) {
            if !self.binds(&param.pat, value, &mut bound) {
                return Term::unsupported(what("a parameter taken apart"), at);
            }
        }
        self.running.push((this, numbers));
        let term = self.expr(body, &with(env, bound));
        self.running.pop();
        taken.iter().fold(term, Term::after)
    }

    fn function(&mut self, function: Function<'a>) -> Term {
        self.functions.push(function);
        Term::Function(self.functions.len() - 1)
    }

    fn code(&mut self, code: Code<'a>, name: Option<String>) -> Term {
        self.function(Function {
            code,
            name,
            made: Some(self.functions.len()),
            taken: Vec::new(),
        })
    }

    fn expr(&mut self, e: &'a Expr, env: &Env) -> Term {
        if self.left.is_some() {
            return effects::gone(e.span);
        }
        let term = self.within(1, e.span, |reader| reader.kind(e, env));
        self.noted(term)
    }

    /// One step deeper, unless the code is more than a reading takes.
    fn within(&mut self, cost: usize, at: Span, read: impl FnOnce(&mut Self) -> Term) -> Term {
        let work = self.work.checked_sub(cost as u64);
        self.work = work.unwrap_or(0);
        if work.is_none() || self.fuel < cost || self.depth == DEPTH {
            return Term::unsupported("more code than one reading takes", at);
        }
        self.fuel -= cost;
        self.depth += 1;
        let term = read(self);
        self.depth -= 1;
        term
    }

    fn kind(&mut self, e: &'a Expr, env: &Env) -> Term {
        match &e.kind {
            ExprKind::Lit(lit) => self.literal(lit),
            ExprKind::Local(name) => self.local(name, env, e.span),
            ExprKind::Global { module, name, .. } => self.global(module, name, e.span),
            ExprKind::Con(con) => self.constructor(con, e.span),
            ExprKind::App { .. } => {
                let term = self.call(e, env);
                self.taken(term)
            }
            ExprKind::Lambda { params, body } => {
                self.code(Code::Lambda(params, body, Rc::clone(env)), None)
            }
            ExprKind::Block(stmts, last) => self.block(stmts, last, env),
            ExprKind::If(test, yes, no) => self.choice(test, [yes, no], env),
            ExprKind::Match(value, arms) => {
                let value = self.expr(value, env);
                self.arms(&value, arms, env, e.span).after(&value)
            }
            ExprKind::Tuple(items) => Term::Tuple(self.all(items, env)),
            ExprKind::List(items) => Term::List(self.all(items, env)),
            ExprKind::Record(fields) => Term::record(self.fields(fields, env)),
            ExprKind::Update(..) | ExprKind::RecordOverlay(..) | ExprKind::Field(..) => {
                self.of_record(e, env)
            }
            ExprKind::Binary(op, left, right) => self.binary(*op, [left, right], env, e.span),
            ExprKind::Not(value) => self.expr(value, env).negated(),
            ExprKind::Neg(num, value) => {
                let value = self.expr(value, env);
                Term::negative(self.num(*num), value)
            }
            ExprKind::Perform { effect, op, stages } => {
                let name = format!("`{effect}.{op}`");
                self.code(
                    Code::Perform(effect, op, operation_arity(stages)),
                    Some(name),
                )
            }
            ExprKind::Handle(handler) => self.handle(handler, env, e.span),
            ExprKind::Ignore(value) => Term::Lit(Lit::Unit).after(&self.expr(value, env)),
            ExprKind::Lift(function, _) => self.expr(function, env),
            ExprKind::Storage(storage) => self.storage(storage, env, e.span),
            // the scope that owns what a call acquires, and a check acquires nothing
            ExprKind::ReadOwnerEvidence => Term::Lit(Lit::Unit),
            ExprKind::WithOwnerEvidence(owner, body) => {
                let owner = self.expr(owner, env);
                self.expr(body, env).after(&owner)
            }
            kind => Term::unsupported(noun(kind), e.span),
        }
    }

    fn local(&mut self, name: &str, env: &Env, at: Span) -> Term {
        match env.get(name) {
            Some(term) => self.known(term, at),
            None => Term::unsupported(format!("the local `{name}`"), at),
        }
    }

    /// A value computed before, written out once more.
    fn known(&mut self, term: &Term, at: Span) -> Term {
        self.within(term.size(), at, |reader| {
            let term = term.clone();
            // a condition may hold what the module computed before
            if reader.unbounded {
                term.unbounded()
            } else {
                term
            }
        })
    }

    /// A function with some of its arguments: unknown code among them has run
    /// by now.
    fn taken(&self, term: Term) -> Term {
        let Term::Function(id) = term else {
            return term;
        };
        let mut taken = self.functions[id].taken.iter();
        let unknown = taken.find_map(Term::unknown).cloned();
        unknown.map_or(term, Term::Unsupported)
    }

    fn of_record(&mut self, e: &'a Expr, env: &Env) -> Term {
        match &e.kind {
            ExprKind::Update(base, fields) => {
                let base = self.wide(base, env);
                let fields = self.fields(fields, env);
                overlaid(base, fields, e.span)
            }
            ExprKind::RecordOverlay(base, over) => {
                let base = self.wide(base, env);
                let over = self.wide(over, env);
                overlay(base, over, e.span)
            }
            ExprKind::Field(record, field) => {
                let record = self.expr(record, env);
                record.clone().field(&field.label).after(&record)
            }
            _ => self.expr(e, env),
        }
    }

    fn all(&mut self, items: &'a [Expr], env: &Env) -> Vec<Term> {
        items.iter().map(|item| self.expr(item, env)).collect()
    }

    fn fields(&mut self, fields: &'a [(String, Expr)], env: &Env) -> Vec<(String, Term)> {
        (fields.iter())
            .map(|(label, value)| (label.clone(), self.expr(value, env)))
            .collect()
    }

    fn constructor(&mut self, con: &Constructor, at: Span) -> Term {
        let made = Con {
            module: con.module.clone(),
            ty: con.ty.clone(),
            name: con.name.clone(),
            at: Place(Some(at)),
        };
        if !self.is_declared(con) {
            return Term::unsupported(FORM, at);
        }
        if con.arity == 0 {
            return Term::Con(made, Vec::new());
        }
        self.code(Code::Con(made, con.arity), None)
    }

    /// A record with its fields named, as its type names them when its value
    /// does not.
    fn wide(&mut self, e: &'a Expr, env: &Env) -> Term {
        let value = self.expr(e, env);
        match (value, e.ty.as_deref()) {
            (value @ (Term::Record(_) | Term::Unsupported(_)), _) => value,
            (value, Some(IrType::Record { fields, tail: None })) => Term::record(
                (fields.iter())
                    .map(|(label, _)| (label.clone(), value.clone().field(label)))
                    .collect(),
            ),
            _ => Term::unsupported("a record whose fields its type does not name", e.span),
        }
    }

    /// A call, or its function when more arguments follow.
    fn call(&mut self, e: &'a Expr, env: &Env) -> Term {
        let ExprKind::App {
            func,
            arg,
            arg_first,
            ..
        } = &e.kind
        else {
            return self.expr(e, env);
        };
        let function =
            |reader: &mut Self| reader.within(1, func.span, |reader| reader.call(func, env));
        // `a |> f` computes `a` first
        let (function, argument) = if *arg_first {
            let argument = self.expr(arg, env);
            (function(self), argument)
        } else {
            (function(self), self.expr(arg, env))
        };
        self.apply(function, argument, e.span)
    }
}

fn with(env: &Env, bound: Bound) -> Env {
    let mut env = Rc::clone(env);
    if !bound.is_empty() {
        Rc::make_mut(&mut env).extend(bound.into_iter().map(|(name, term)| (name, Rc::new(term))));
    }
    env
}
