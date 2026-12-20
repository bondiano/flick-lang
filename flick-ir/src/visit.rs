//! Traversal of direct children and source spans in evaluation order.
use crate::{Dict, Expr, ExprKind, ItemKind, Module, Span, Stage, Stmt};

impl Expr {
    /// How often the expression reads the local `name`.
    pub fn uses(&self, name: &str) -> usize {
        fn dictionary(dict: &Dict, name: &str) -> usize {
            match dict {
                Dict::Field(local) | Dict::Opened { binder: local, .. } => {
                    usize::from(local == name)
                }
                Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                    args.iter().map(|dict| dictionary(dict, name)).sum()
                }
                Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => {
                    dictionary(dict, name)
                }
                Dict::Apply { func, args } => {
                    dictionary(func, name)
                        + args
                            .iter()
                            .map(|dict| dictionary(dict, name))
                            .sum::<usize>()
                }
                Dict::Given(_)
                | Dict::Value { .. }
                | Dict::Primitive { .. }
                | Dict::Site { .. }
                | Dict::Error => 0,
            }
        }
        let here = matches!(&self.kind, ExprKind::Local(l) | ExprKind::Within(l, _) if l == name);
        let mut n = usize::from(here);
        n += match &self.kind {
            ExprKind::Method { dict, .. } => dictionary(dict, name),
            ExprKind::Dicts(_, dicts) => dicts.iter().map(|dict| dictionary(dict, name)).sum(),
            _ => 0,
        };
        self.each_child(&mut |c| n += c.uses(name));
        n
    }

    /// `f a b`, applications none of which evaluates its argument first, as
    /// the function and the arguments with their stages, in order.
    pub fn spine(&self) -> (&Expr, Vec<(&Expr, Stage)>) {
        let mut args = Vec::new();
        let mut head = self;
        while let ExprKind::App {
            func,
            arg,
            stage,
            arg_first: false,
        } = &head.kind
        {
            args.push((&**arg, *stage));
            head = func;
        }
        args.reverse();
        (head, args)
    }

    /// The [`spine`](Self::spine) of the pure applications around the
    /// first one that is not: its head is that application, if any.
    pub fn pure_spine(&self) -> (&Expr, Vec<&Expr>) {
        let mut args = Vec::new();
        let mut head = self;
        while let ExprKind::App {
            func,
            arg,
            stage: Stage::Pure,
            arg_first: false,
        } = &head.kind
        {
            args.push(&**arg);
            head = func;
        }
        args.reverse();
        (head, args)
    }

    /// Calls `f` on each direct subexpression, in evaluation order.
    pub fn each_child<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        match &self.kind {
            ExprKind::Dicts(inner, _)
            | ExprKind::Abstract(_, inner)
            | ExprKind::Field(inner, _)
            | ExprKind::Not(inner)
            | ExprKind::Unwrap(inner)
            | ExprKind::Neg(_, inner)
            | ExprKind::Ignore(inner)
            | ExprKind::Await(inner)
            | ExprKind::Task(inner)
            | ExprKind::Within(_, inner)
            | ExprKind::Lift(inner, _)
            | ExprKind::Lambda { body: inner, .. }
            | ExprKind::Yield(inner) => f(inner),
            ExprKind::Generate { body, limit, .. }
            | ExprKind::ControlLoop {
                body,
                condition: limit,
                ..
            } => {
                if let Some(limit) = limit {
                    f(limit);
                }
                f(body);
            }
            ExprKind::LoopExit { .. } | ExprKind::Loop { .. } | ExprKind::Each { .. } => {
                self.each_loop_child(f);
            }
            ExprKind::App {
                func,
                arg,
                arg_first,
                ..
            } => {
                let (first, second) = if *arg_first { (arg, func) } else { (func, arg) };
                f(first);
                f(second);
            }
            ExprKind::Block(stmts, result) => {
                for stmt in stmts {
                    match stmt {
                        Stmt::Let { value: v, .. }
                        | Stmt::Var { value: v, .. }
                        | Stmt::Assign(_, v)
                        | Stmt::Expr(v)
                        | Stmt::Fun { value: v, .. } => f(v),
                    }
                }
                f(result);
            }
            ExprKind::If(c, t, e) => {
                f(c);
                f(t);
                f(e);
            }
            ExprKind::Match(s, arms) => {
                f(s);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        f(g);
                    }
                    f(&arm.body);
                }
            }
            ExprKind::Tuple(items) | ExprKind::List(items) => {
                for item in items {
                    f(item);
                }
            }
            ExprKind::Record(fields) | ExprKind::Dictionary(fields) => {
                for (_, v) in fields {
                    f(v);
                }
            }
            ExprKind::Update(r, fields) => {
                f(r);
                for (_, v) in fields {
                    f(v);
                }
            }
            ExprKind::Binary(_, l, r)
            | ExprKind::RecordOverlay(l, r)
            | ExprKind::WithOwnerEvidence(l, r) => {
                f(l);
                f(r);
            }
            ExprKind::Storage(storage) => storage.operands.iter().for_each(f),
            ExprKind::Handle(h) => h.each_child(f),
            ExprKind::Lit(_)
            | ExprKind::ReadOwnerEvidence
            | ExprKind::Var(_)
            | ExprKind::Local(_)
            | ExprKind::Global { .. }
            | ExprKind::Method { .. }
            | ExprKind::Con(_)
            | ExprKind::Perform { .. }
            | ExprKind::ServiceTag(_)
            | ExprKind::Label(_) => {}
        }
    }
}

impl Module {
    /// Calls `f` on the span of every item, preamble, host export, and expression.
    pub fn each_span(&self, f: &mut dyn FnMut(Span)) {
        for preamble in &self.preambles {
            f(preamble.span);
        }
        for export in &self.exports.host {
            f(export.span);
        }
        for item in &self.items {
            f(item.span);
            match &item.kind {
                ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
                    body.each_span(f);
                }
                ItemKind::Instance { methods, .. } => {
                    for (_, body) in methods {
                        body.each_span(f);
                    }
                }
                ItemKind::Foreign(foreign) => {
                    if let crate::Binding::Inline(inline) = &foreign.binding {
                        f(inline.span);
                    }
                    for word in &foreign.adapter.words {
                        f(word.span);
                    }
                    if let Some(catch) = &foreign.catch {
                        catch.each_span(f);
                    }
                }
                ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
            }
        }
    }

    /// Calls `f` on the span of every item, preamble, host export, and expression.
    pub fn each_span_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        for preamble in &mut self.preambles {
            f(&mut preamble.span);
        }
        for export in &mut self.exports.host {
            f(&mut export.span);
        }
        for item in &mut self.items {
            f(&mut item.span);
            match &mut item.kind {
                ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
                    body.each_span_mut(f);
                }
                ItemKind::Instance { methods, .. } => {
                    for (_, body) in methods {
                        body.each_span_mut(f);
                    }
                }
                ItemKind::Foreign(foreign) => {
                    if let crate::Binding::Inline(inline) = &mut foreign.binding {
                        f(&mut inline.span);
                    }
                    for word in &mut foreign.adapter.words {
                        f(&mut word.span);
                    }
                    if let Some(catch) = &mut foreign.catch {
                        catch.each_span_mut(f);
                    }
                }
                ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
            }
        }
    }
}

impl Expr {
    /// Calls `f` on the span of this expression and of every one inside.
    pub fn each_span(&self, f: &mut dyn FnMut(Span)) {
        f(self.span);
        self.each_child(&mut |child| child.each_span(f));
    }

    /// Calls `f` on the span of this expression and of every one inside.
    pub fn each_span_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        f(&mut self.span);
        self.each_child_mut(&mut |child| child.each_span_mut(f));
    }

    /// Calls `f` on each direct subexpression, mutably, in evaluation order.
    pub fn each_child_mut<'a>(&'a mut self, f: &mut dyn FnMut(&'a mut Expr)) {
        match &mut self.kind {
            ExprKind::Dicts(inner, _)
            | ExprKind::Abstract(_, inner)
            | ExprKind::Field(inner, _)
            | ExprKind::Not(inner)
            | ExprKind::Unwrap(inner)
            | ExprKind::Neg(_, inner)
            | ExprKind::Ignore(inner)
            | ExprKind::Await(inner)
            | ExprKind::Task(inner)
            | ExprKind::Within(_, inner)
            | ExprKind::Lift(inner, _)
            | ExprKind::Lambda { body: inner, .. }
            | ExprKind::Yield(inner) => f(inner),
            ExprKind::Generate { body, limit, .. }
            | ExprKind::ControlLoop {
                body,
                condition: limit,
                ..
            } => {
                if let Some(limit) = limit {
                    f(limit);
                }
                f(body);
            }
            kind @ (ExprKind::LoopExit { .. } | ExprKind::Loop { .. } | ExprKind::Each { .. }) => {
                kind.each_loop_child_mut(f);
            }
            ExprKind::App {
                func,
                arg,
                arg_first,
                ..
            } => {
                let (first, second) = if *arg_first { (arg, func) } else { (func, arg) };
                f(first);
                f(second);
            }
            ExprKind::Block(stmts, result) => {
                for stmt in stmts {
                    match stmt {
                        Stmt::Let { value: v, .. }
                        | Stmt::Var { value: v, .. }
                        | Stmt::Assign(_, v)
                        | Stmt::Expr(v)
                        | Stmt::Fun { value: v, .. } => f(v),
                    }
                }
                f(result);
            }
            ExprKind::If(c, t, e) => {
                f(c);
                f(t);
                f(e);
            }
            ExprKind::Match(s, arms) => {
                f(s);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        f(g);
                    }
                    f(&mut arm.body);
                }
            }
            ExprKind::Tuple(items) | ExprKind::List(items) => {
                for item in items {
                    f(item);
                }
            }
            ExprKind::Record(fields) | ExprKind::Dictionary(fields) => {
                for (_, v) in fields {
                    f(v);
                }
            }
            ExprKind::Update(r, fields) => {
                f(r);
                for (_, v) in fields {
                    f(v);
                }
            }
            ExprKind::Binary(_, l, r)
            | ExprKind::RecordOverlay(l, r)
            | ExprKind::WithOwnerEvidence(l, r) => {
                f(l);
                f(r);
            }
            ExprKind::Storage(storage) => storage.operands.iter_mut().for_each(f),
            ExprKind::Handle(h) => h.each_child_mut(f),
            ExprKind::Lit(_)
            | ExprKind::ReadOwnerEvidence
            | ExprKind::Var(_)
            | ExprKind::Local(_)
            | ExprKind::Global { .. }
            | ExprKind::Method { .. }
            | ExprKind::Con(_)
            | ExprKind::Perform { .. }
            | ExprKind::ServiceTag(_)
            | ExprKind::Label(_) => {}
        }
    }
}

impl Expr {
    fn each_loop_child<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        match &self.kind {
            ExprKind::LoopExit { value, .. } => {
                if let Some(value) = value {
                    f(value);
                }
            }
            ExprKind::Loop { condition, body } => {
                f(condition);
                f(body);
            }
            ExprKind::Each {
                source, body, stop, ..
            } => {
                f(source);
                if let Some(stop) = stop {
                    f(stop);
                }
                f(body);
            }
            _ => unreachable!("loop traversal"),
        }
    }
}

impl ExprKind {
    fn each_loop_child_mut<'a>(&'a mut self, f: &mut dyn FnMut(&'a mut Expr)) {
        match self {
            ExprKind::LoopExit { value, .. } => {
                if let Some(value) = value {
                    f(value);
                }
            }
            ExprKind::Loop { condition, body } => {
                f(condition);
                f(body);
            }
            ExprKind::Each {
                source, body, stop, ..
            } => {
                f(source);
                if let Some(stop) = stop {
                    f(stop);
                }
                f(body);
            }
            _ => unreachable!("loop traversal"),
        }
    }
}

#[cfg(test)]
mod tests;
