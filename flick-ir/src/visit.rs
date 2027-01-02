//! Traversal of direct children and source spans in evaluation order.
use std::mem;

use crate::{Dict, Expr, ExprKind, Item, ItemKind, Lit, Module, Span, Stage, Stmt};

impl Expr {
    /// Calls `f` on `self` and every subexpression in pre-order (evaluation
    /// order), using an explicit heap stack so deeply nested trees cannot
    /// overflow the call stack.
    pub fn walk_preorder<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        f(self);
        let mut children: Vec<&'a Expr> = Vec::new();
        self.each_child(&mut |c| children.push(c));
        if children.is_empty() {
            return;
        }
        let mut stack: Vec<&'a Expr> = Vec::with_capacity(children.len());
        stack.extend(children.drain(..).rev());
        while let Some(expr) = stack.pop() {
            f(expr);
            expr.each_child(&mut |c| children.push(c));
            stack.extend(children.drain(..).rev());
        }
    }

    /// Calls `f` on `self` and every subexpression mutably in pre-order
    /// (evaluation order), using an explicit heap stack.
    pub fn walk_preorder_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        f(self);
        let mut children: Vec<&mut Expr> = Vec::new();
        self.each_child_mut(&mut |c| children.push(c));
        if children.is_empty() {
            return;
        }
        let mut stack: Vec<&mut Expr> = Vec::with_capacity(children.len());
        stack.extend(children.drain(..).rev());
        while let Some(expr) = stack.pop() {
            f(expr);
            expr.each_child_mut(&mut |c| children.push(c));
            stack.extend(children.drain(..).rev());
        }
    }

    /// Returns whether any node in `self` satisfies `pred`, using an explicit
    /// heap stack with zero allocation for leaf expressions.
    pub fn any_node(&self, pred: &mut dyn FnMut(&Expr) -> bool) -> bool {
        if pred(self) {
            return true;
        }
        let mut stack: Vec<&Expr> = Vec::new();
        self.each_child(&mut |c| stack.push(c));
        while let Some(expr) = stack.pop() {
            if pred(expr) {
                return true;
            }
            expr.each_child(&mut |c| stack.push(c));
        }
        false
    }

    /// Calls `f` on every subexpression of `self` and then on `self` mutably
    /// in post-order (children visited in evaluation order), using an explicit
    /// heap stack so deeply nested trees cannot overflow the call stack.
    pub fn walk_postorder_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        let mut children: Vec<Expr> = Vec::new();
        self.each_child_mut(&mut |c| {
            let span = c.span;
            children.push(mem::replace(c, Expr::new(ExprKind::Lit(Lit::Unit), span)));
        });
        if children.is_empty() {
            f(self);
            return;
        }
        let dummy = Expr::new(ExprKind::Lit(Lit::Unit), self.span);
        let root = mem::replace(self, dummy);
        // `true` = enter top of `enters`; `false` = exit top of `parents`.
        let mut ops: Vec<bool> = Vec::with_capacity(children.len() + 1);
        let mut enters: Vec<Expr> = Vec::with_capacity(children.len());
        let mut parents: Vec<(Expr, usize)> = vec![(root, children.len())];
        let mut done: Vec<Expr> = Vec::new();
        ops.push(false);
        for child in children.drain(..).rev() {
            enters.push(child);
            ops.push(true);
        }
        while let Some(is_enter) = ops.pop() {
            if is_enter {
                let mut expr = enters.pop().expect("matching enter");
                expr.each_child_mut(&mut |c| {
                    let span = c.span;
                    children.push(mem::replace(c, Expr::new(ExprKind::Lit(Lit::Unit), span)));
                });
                let child_count = children.len();
                if child_count == 0 {
                    f(&mut expr);
                    done.push(expr);
                } else {
                    parents.push((expr, child_count));
                    ops.push(false);
                    for child in children.drain(..).rev() {
                        enters.push(child);
                        ops.push(true);
                    }
                }
            } else {
                let (mut parent, child_count) = parents.pop().expect("matching parent");
                let start = done.len() - child_count;
                let mut iter = done.drain(start..);
                parent.each_child_mut(&mut |c| {
                    *c = iter.next().expect("child count matches each_child_mut");
                });
                debug_assert!(iter.next().is_none());
                drop(iter);
                f(&mut parent);
                done.push(parent);
            }
        }
        *self = done.pop().expect("root restored");
        debug_assert!(done.is_empty());
        debug_assert!(enters.is_empty());
        debug_assert!(parents.is_empty());
    }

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
        let mut n = 0;
        self.walk_preorder(&mut |expr| {
            if matches!(&expr.kind, ExprKind::Local(l) | ExprKind::Within(l, _) if l == name) {
                n += 1;
            }
            n += match &expr.kind {
                ExprKind::Method { dict, .. } => dictionary(dict, name),
                ExprKind::Dicts(_, dicts) => dicts.iter().map(|dict| dictionary(dict, name)).sum(),
                _ => 0,
            };
        });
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
        self.kind.each_child(f);
    }
}

impl ExprKind {
    pub(crate) fn each_child<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        match self {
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
    /// Calls `f` on the span of every item, preamble, host export, `@no_alloc`, and expression.
    pub fn each_span(&self, f: &mut dyn FnMut(Span)) {
        for preamble in &self.preambles {
            f(preamble.span);
        }
        for export in &self.exports.host {
            f(export.span);
        }
        for demand in &self.exports.no_alloc {
            f(demand.span);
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

    /// Calls `f` on the span of every item, preamble, host export, `@no_alloc`, and expression.
    pub fn each_span_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        for preamble in &mut self.preambles {
            f(&mut preamble.span);
        }
        for export in &mut self.exports.host {
            f(&mut export.span);
        }
        for demand in &mut self.exports.no_alloc {
            f(&mut demand.span);
        }
        for item in &mut self.items {
            item.each_span_mut(f);
        }
    }
}

impl Item {
    /// Calls `f` on the span of the item and of every expression inside.
    pub fn each_span_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        f(&mut self.span);
        match &mut self.kind {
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

impl Expr {
    /// Calls `f` on the span of this expression and of every one inside.
    pub fn each_span(&self, f: &mut dyn FnMut(Span)) {
        self.walk_preorder(&mut |expr| f(expr.span));
    }

    /// Calls `f` on the span of this expression and of every one inside.
    pub fn each_span_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        self.walk_preorder_mut(&mut |expr| f(&mut expr.span));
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

impl ExprKind {
    fn each_loop_child<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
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
