//! Reads pure code as terms: calls are replaced by what they compute, and
//! code that no term can say becomes [`Term::Unsupported`] where it stands.

mod pattern;

use std::collections::BTreeMap;
use std::ptr;
use std::rc::Rc;

use flick_ir::{
    BinOp, Constructor, Expr, ExprKind, IrType, ItemKind, Module, Param, Span, Stage, Stmt,
    TypeDecl,
};

use crate::term::{Con, Place, Term};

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

pub struct Reader<'a> {
    modules: BTreeMap<&'a str, &'a Module>,
    functions: Vec<Function<'a>>,
    /// The bodies being read, by their address.
    running: Vec<*const Expr>,
    fuel: usize,
    depth: usize,
}

/// What a pattern binds.
type Bound = Vec<(String, Term)>;

impl<'a> Reader<'a> {
    pub fn new(modules: impl IntoIterator<Item = &'a Module>) -> Self {
        Self {
            modules: modules.into_iter().map(|m| (m.name.as_str(), m)).collect(),
            functions: Vec::new(),
            running: Vec::new(),
            fuel: FUEL,
            depth: 0,
        }
    }

    pub fn module(&self, name: &str) -> Option<&'a Module> {
        self.modules.get(name).copied()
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
                if self.running.contains(&ptr::from_ref(body)) {
                    return Term::unsupported(what("a function that calls itself"), at);
                }
                let mut bound = Vec::new();
                for (param, value) in params.iter().zip(&taken) {
                    // the pattern of a parameter matches every value
                    if self.pattern(&param.pat, value, &mut bound).is_err() {
                        return Term::unsupported(what("a parameter taken apart"), at);
                    }
                }
                self.running.push(body);
                let term = self.expr(body, &with(&env, bound));
                self.running.pop();
                match term {
                    // the place in another file says nothing to who reads this one
                    Term::Unsupported(why)
                        if why.at.0.is_some_and(|inner| inner.file != at.file) =>
                    {
                        let what = match &name {
                            Some(name) if !why.what.starts_with(name) => {
                                format!("{name}, which has {}", why.what)
                            }
                            _ => why.what,
                        };
                        Term::unsupported(what, at)
                    }
                    term => term,
                }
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
            ExprKind::Lit(lit) => Term::Lit(lit.clone()),
            ExprKind::Local(name) => match env.get(name) {
                Some(term) => self.within(term.size(), e.span, |_| term.clone()),
                None => Term::unsupported(format!("the local `{name}`"), e.span),
            },
            ExprKind::Global { module, name, .. } => self.global(module, name, e.span),
            ExprKind::Con(con) => self.constructor(con, e.span),
            ExprKind::App { stage, .. } if *stage != Stage::Pure => {
                Term::unsupported("a call with an effect", e.span)
            }
            ExprKind::App { func, arg, .. } => {
                let function = self.expr(func, env);
                let argument = self.expr(arg, env);
                self.apply(function, argument, e.span)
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
                self.arms(&value, arms, env, e.span)
            }
            ExprKind::Tuple(items) => Term::Tuple(self.all(items, env)),
            ExprKind::List(items) => Term::List(self.all(items, env)),
            ExprKind::Record(fields) => Term::record(self.fields(fields, env)),
            ExprKind::Update(base, fields) => {
                let base = self.wide(base, env);
                let fields = self.fields(fields, env);
                overlaid(base, fields, e.span)
            }
            ExprKind::RecordOverlay(base, over) => {
                let base = self.wide(base, env);
                match self.wide(over, env) {
                    Term::Record(fields) => overlaid(base, fields, e.span),
                    unknown @ Term::Unsupported(_) => unknown,
                    _ => Term::unsupported("fields that one branch chooses", e.span),
                }
            }
            ExprKind::Field(record, field) => self.expr(record, env).field(&field.label),
            ExprKind::Binary(op, left, right) => {
                let left = self.expr(left, env);
                // the right side counts only where the left one asks for it
                match (op, left.as_bool()) {
                    (BinOp::And, Some(false)) | (BinOp::Or, Some(true)) => left,
                    _ => Term::binary(*op, left, self.expr(right, env)),
                }
            }
            ExprKind::Not(value) => self.expr(value, env).negated(),
            ExprKind::Neg(num, value) => Term::negative(*num, self.expr(value, env)),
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

    fn block(&mut self, stmts: &'a [Stmt], last: &'a Expr, env: &Env) -> Term {
        let mut env = Rc::clone(env);
        for stmt in stmts {
            match stmt {
                Stmt::Let { pat, value, .. } => {
                    let term = self.expr(value, &env);
                    let mut bound = Vec::new();
                    if self.pattern(pat, &term, &mut bound).is_err() {
                        return Term::unsupported(
                            "a value one branch chooses, taken apart",
                            value.span,
                        );
                    }
                    env = with(&env, bound);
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
                // pure code whose value nobody takes
                Stmt::Expr(_) => {}
            }
        }
        self.expr(last, &env)
    }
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
