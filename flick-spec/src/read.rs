//! Reads pure code as terms: calls are replaced by what they compute, and
//! code that no term can say becomes [`Term::Unsupported`] where it stands.

mod pattern;
mod same;

use std::collections::BTreeMap;
use std::ptr;
use std::rc::Rc;

use flick_ir::{
    Arith, BinOp, Constructor, Expr, ExprKind, IrType, ItemKind, Lit, Module, Num, Param, Pat,
    Span, Stage, Stmt, TypeDecl,
};

use crate::literal;
use crate::term::{Con, Place, Term, Unsupported};

/// How much one decision may take: an expression is one, and a local as much
/// as the term it stands for, since the term is written out at each use.
const FUEL: usize = 200_000;
/// How deep expressions, calls and undecided arms may nest.
const DEPTH: usize = 200;

/// The locals in scope. Their names are unique in a definition.
type Env = Rc<BTreeMap<String, Term>>;

/// A function that waits for the rest of its arguments.
#[derive(Clone)]
struct Function<'a> {
    code: Code<'a>,
    /// The name of a definition of a module.
    name: Option<String>,
    taken: Vec<Term>,
}

#[derive(Clone)]
enum Code<'a> {
    Lambda(&'a [Param], &'a Expr, Env),
    Con(Con, usize),
}

/// Gives a module by its name.
type Modules<'a> = dyn Fn(&str) -> Option<&'a Module> + 'a;

pub struct Reader<'a> {
    modules: Box<Modules<'a>>,
    functions: Vec<Function<'a>>,
    /// The bodies being read, by their address, with the numbers each got.
    running: Vec<(*const Expr, Vec<Option<i32>>)>,
    fuel: usize,
    depth: usize,
    /// Whether whole numbers have no size.
    unbounded: bool,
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
            fuel: FUEL,
            depth: 0,
            unbounded: false,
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
                }
                term
            }
            Some(None) => Term::unsupported(format!("{}, a function of a class", shown()), at),
            None => Term::unsupported(format!("{}, code of the host", shown()), at),
        }
    }

    /// What was read before takes nothing from what is read next.
    pub fn refresh(&mut self) {
        self.fuel = FUEL;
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
        self.refresh();
        let known = self.functions.len();
        let answer =
            (given.into_iter()).fold(function.clone(), |f, value| self.apply(f, value, at));
        // a search asks often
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
        match function {
            Term::Function(id) => {
                let mut function = self.functions[id].clone();
                function.taken.push(argument);
                self.run(function, at)
            }
            Term::If(test, yes, no) => {
                let yes = self.apply(*yes, argument.clone(), at);
                let no = self.apply(*no, argument, at);
                Term::choose(*test, yes, no)
            }
            unknown @ Term::Unsupported(_) => unknown,
            _ => Term::unsupported("a call of a function the machine is given", at),
        }
    }

    fn run(&mut self, function: Function<'a>, at: Span) -> Term {
        let Function { code, name, taken } = function;
        match code {
            Code::Con(mut con, arity) if taken.len() == arity => {
                con.at = Place(Some(at));
                Term::Con(con, taken)
            }
            Code::Lambda(params, body, env) if taken.len() == params.len() => {
                let what = |why: &str| match &name {
                    Some(name) => format!("{name}, {why}"),
                    None => why.to_owned(),
                };
                let numbers = numbers(&taken);
                let mut running = self.running.iter().rev();
                let before = running.find(|(of, _)| ptr::eq(*of, body));
                if before.is_some_and(|(_, before)| !falls(before, &numbers)) {
                    return Term::unsupported(what("a function that calls itself"), at);
                }
                let mut bound = Vec::new();
                for (param, value) in params.iter().zip(&taken) {
                    if !self.binds(&param.pat, value, &mut bound) {
                        return Term::unsupported(what("a parameter taken apart"), at);
                    }
                }
                self.running.push((ptr::from_ref(body), numbers));
                let term = self.expr(body, &with(&env, bound));
                self.running.pop();
                let term = taken.iter().fold(term, Term::after);
                // the place in another file says nothing to who reads this one
                let elsewhere =
                    |why: &Unsupported| why.at.0.is_some_and(|inner| inner.file != at.file);
                if !term.unknown().is_some_and(elsewhere) {
                    return term;
                }
                term.rebuilt(&mut |term| match term {
                    Term::Unsupported(why) if elsewhere(why) => {
                        let what = match &name {
                            Some(name) if !why.what.starts_with(name) => {
                                format!("{name}, which has {}", why.what)
                            }
                            _ => why.what.clone(),
                        };
                        Some(Term::unsupported(what, at))
                    }
                    _ => None,
                })
            }
            code => self.function(Function { code, name, taken }),
        }
    }

    fn function(&mut self, function: Function<'a>) -> Term {
        self.functions.push(function);
        Term::Function(self.functions.len() - 1)
    }

    fn expr(&mut self, e: &'a Expr, env: &Env) -> Term {
        self.within(1, e.span, |reader| reader.kind(e, env))
    }

    /// One step deeper, unless the code is more than a reading takes.
    fn within(&mut self, cost: usize, at: Span, read: impl FnOnce(&mut Self) -> Term) -> Term {
        if self.fuel < cost || self.depth == DEPTH {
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
            ExprKind::Local(name) => match env.get(name) {
                // a condition may hold what the module computed before
                Some(term) if self.unbounded => {
                    self.within(term.size(), e.span, |_| term.clone().unbounded())
                }
                Some(term) => self.within(term.size(), e.span, |_| term.clone()),
                None => Term::unsupported(format!("the local `{name}`"), e.span),
            },
            ExprKind::Global { module, name, .. } => self.global(module, name, e.span),
            ExprKind::Con(con) => self.constructor(con, e.span),
            ExprKind::App { .. } => {
                let term = self.call(e, env);
                let Term::Function(id) = term else {
                    return term;
                };
                // unknown code among what it has taken has run by now
                let mut taken = self.functions[id].taken.iter();
                let unknown = taken.find_map(Term::unknown).cloned();
                unknown.map_or(term, Term::Unsupported)
            }
            ExprKind::Lambda { params, body } => self.function(Function {
                code: Code::Lambda(params, body, Rc::clone(env)),
                name: None,
                taken: Vec::new(),
            }),
            ExprKind::Block(stmts, last) => self.block(stmts, last, env),
            ExprKind::If(test, yes, no) => {
                let test = self.expr(test, env);
                match test.as_bool() {
                    Some(true) => self.expr(yes, env),
                    Some(false) => self.expr(no, env),
                    None => Term::choose(test, self.expr(yes, env), self.expr(no, env)),
                }
            }
            ExprKind::Match(value, arms) => {
                let value = self.expr(value, env);
                self.arms(&value, arms, env, e.span).after(&value)
            }
            ExprKind::Tuple(items) => Term::Tuple(self.all(items, env)),
            ExprKind::List(items) => Term::List(self.all(items, env)),
            ExprKind::Record(fields) => Term::record(self.fields(fields, env)),
            ExprKind::Update(base, fields) => {
                let base = self.wide(base, env);
                let fields = self.fields(fields, env);
                overlaid(base.clone(), fields, e.span).after(&base)
            }
            ExprKind::RecordOverlay(base, over) => {
                let base = self.wide(base, env);
                match self.wide(over, env) {
                    Term::Record(fields) => overlaid(base.clone(), fields, e.span).after(&base),
                    unknown @ Term::Unsupported(_) => unknown,
                    _ => Term::unsupported("fields that one branch chooses", e.span),
                }
            }
            ExprKind::Field(record, field) => {
                let record = self.expr(record, env);
                record.clone().field(&field.label).after(&record)
            }
            // how lowering compares two constructors without fields
            ExprKind::Binary(op @ (BinOp::Same | BinOp::NotSame), left, right)
                if let (Some(left), Some(right)) = (tagged(left), tagged(right)) =>
            {
                let (left, right) = (self.expr(left, env), self.expr(right, env));
                Term::binary(*op, left, right)
            }
            ExprKind::Binary(op, left, right) => {
                let left = self.expr(left, env);
                // the right side counts only where the left one asks for it
                match (op, left.as_bool()) {
                    (BinOp::And, Some(false)) | (BinOp::Or, Some(true)) => left,
                    _ => {
                        let op = if self.unbounded {
                            literal::unbounded_op(*op)
                        } else {
                            *op
                        };
                        let term = Term::binary(op, left, self.expr(right, env));
                        match &term {
                            Term::Binary(BinOp::Arith(Arith::Pow, Num::BigInt), _, exponent)
                                if !literal::is_natural(exponent) =>
                            {
                                Term::unsupported("a power that may be negative", e.span)
                            }
                            _ => term,
                        }
                    }
                }
            }
            ExprKind::Not(value) => self.expr(value, env).negated(),
            ExprKind::Neg(num, value) => {
                let value = self.expr(value, env);
                let num = if self.unbounded {
                    literal::unbounded_num(*num)
                } else {
                    *num
                };
                Term::negative(num, value)
            }
            kind => Term::unsupported(noun(kind), e.span),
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
        if con.arity == 0 {
            return Term::Con(made, Vec::new());
        }
        self.function(Function {
            code: Code::Con(made, con.arity),
            name: None,
            taken: Vec::new(),
        })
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
            func, arg, stage, ..
        } = &e.kind
        else {
            return self.expr(e, env);
        };
        if *stage != Stage::Pure {
            return Term::unsupported("a call with an effect", e.span);
        }
        let function = self.within(1, func.span, |reader| reader.call(func, env));
        let argument = self.expr(arg, env);
        self.apply(function, argument, e.span)
    }

    fn block(&mut self, stmts: &'a [Stmt], last: &'a Expr, env: &Env) -> Term {
        let mut env = Rc::clone(env);
        // what is computed whether or not the result needs it
        let mut used = Vec::new();
        for stmt in stmts {
            match stmt {
                Stmt::Let { pat, value, .. } => {
                    let term = self.expr(value, &env);
                    let mut bound = Vec::new();
                    if !self.binds(pat, &term, &mut bound) {
                        return Term::unsupported(
                            "a value one branch chooses, taken apart",
                            value.span,
                        );
                    }
                    env = with(&env, bound);
                    used.push(term);
                }
                Stmt::Fun {
                    name, dicts, value, ..
                } if dicts.is_empty() => {
                    let term = self.expr(value, &env);
                    env = with(&env, vec![(name.clone(), term)]);
                }
                Stmt::Fun { value, .. } => {
                    return Term::unsupported("a local function of a class", value.span);
                }
                Stmt::Var { value, .. } | Stmt::Assign(_, value) => {
                    return Term::unsupported("a variable that changes", value.span);
                }
                Stmt::Expr(value) => used.push(self.expr(value, &env)),
            }
        }
        (used.iter().rev()).fold(self.expr(last, &env), Term::after)
    }

    /// Whether `value` surely has the form of `pat`, with what it binds.
    fn binds(&self, pat: &Pat, value: &Term, bound: &mut Bound) -> bool {
        (self.pattern(pat, value, bound)).is_ok_and(|test| test.as_bool() == Some(true))
    }
}

/// The value whose tag the expression reads.
fn tagged(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        ExprKind::Field(value, field) if field.label == "_tag" => Some(value),
        _ => None,
    }
}

fn numbers(given: &[Term]) -> Vec<Option<i32>> {
    let number = |term: &Term| match term {
        Term::Lit(Lit::Int(number)) => Some(*number),
        _ => None,
    };
    given.iter().map(number).collect()
}

/// Whether a function that calls itself comes to an end: it counts down one of
/// its arguments, which is known, and not past zero.
fn falls(before: &[Option<i32>], now: &[Option<i32>]) -> bool {
    (before.iter().zip(now)).any(|two| match two {
        (Some(before), Some(now)) => 0 <= *now && now < before,
        _ => false,
    })
}

fn with(env: &Env, bound: Bound) -> Env {
    let mut env = Rc::clone(env);
    if !bound.is_empty() {
        Rc::make_mut(&mut env).extend(bound);
    }
    env
}

/// The record with `fields` in place of its own.
fn overlaid(base: Term, fields: Vec<(String, Term)>, at: Span) -> Term {
    match base {
        Term::Record(base) => {
            let mut all: BTreeMap<String, Term> = base.into_iter().collect();
            all.extend(fields);
            Term::record(all.into_iter().collect())
        }
        unknown @ Term::Unsupported(_) => unknown,
        _ => Term::unsupported("a record that is no record", at),
    }
}

fn noun(kind: &ExprKind) -> &'static str {
    match kind {
        ExprKind::Method { .. } | ExprKind::Dicts(..) | ExprKind::Abstract(..) => {
            "a function of a class"
        }
        ExprKind::Generate { .. } | ExprKind::Each { .. } | ExprKind::Yield(_) => "a comprehension",
        ExprKind::Loop { .. } | ExprKind::ControlLoop { .. } | ExprKind::LoopExit { .. } => {
            "a loop"
        }
        ExprKind::Var(_) => "a variable that changes",
        ExprKind::Unwrap(_) => "a `?` that leaves the function",
        ExprKind::Storage(_) => "an operation on memory",
        _ => "a call with an effect",
    }
}
