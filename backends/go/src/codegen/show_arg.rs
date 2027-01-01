//! Elision of `Instances.show_arg` when the formatted argument is statically
//! known to never be wrapped in parentheses.
//!
//! `Instances.show_arg` returns `text` unchanged whenever `text` starts with
//! `[`, `(`, `{`, or `"` or contains no ASCII space (`' '`). Built-in `Show`
//! outputs for scalars, `Unit`, `Ordering`, `List`, structural tuples/records,
//! and compiler-derived nullary-only ADTs satisfy this invariant unconditionally.

use flick_ir::{BinOp, Dict, Expr, ExprKind, IrType, Lang, Lit, Rep, Stage};

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed, unfold_head};
use super::scalar_ops::ScalarMethod;
use super::tuple::is_ordering_type;
use crate::specialize::home;

impl<'a> Gen<'a> {
    /// Elides a saturated pure call to `Instances.show_arg` when its argument
    /// expression is guaranteed to pass through `show_arg` unchanged.
    pub(super) fn try_elide_show_arg(
        &mut self,
        head: &Expr,
        args: &[(&Expr, Stage)],
        first: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        if !self.is_instances_show_arg(head) {
            return None;
        }
        let str_ty = GoType::Scalar(Native::String);
        match (args, first) {
            ([(arg, Stage::Pure)], None) if self.is_non_wrapping_show_expr(arg) => Some(Typed {
                code: self.expr_into(arg, Some(&str_ty)),
                ty: Some(str_ty),
            }),
            ([], Some((val, Stage::Pure)))
                if piped_expr.is_some_and(|e| self.is_non_wrapping_show_expr(e)) =>
            {
                Some(Typed {
                    code: self.coerce(val.clone(), Some(&str_ty)),
                    ty: Some(str_ty),
                })
            }
            _ => None,
        }
    }

    fn is_instances_show_arg(&self, head: &Expr) -> bool {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return false;
        };
        name == "show_arg"
            && self
                .input
                .lang
                .get(Lang::Instances)
                .is_some_and(|(m, _)| m == module)
    }

    fn is_non_wrapping_show_expr(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Lit(Lit::String(s)) => text_needs_no_wrap(s),
            ExprKind::Block(_, res) => self.is_non_wrapping_show_expr(res),
            ExprKind::If(_, then_e, else_e) => {
                self.is_non_wrapping_show_expr(then_e) && self.is_non_wrapping_show_expr(else_e)
            }
            ExprKind::Match(_, arms) => {
                !arms.is_empty() && arms.iter().all(|a| self.is_non_wrapping_show_expr(&a.body))
            }
            ExprKind::Binary(BinOp::Concat, lhs, _) => starts_with_show_opener(lhs),
            ExprKind::App { .. } => self.is_non_wrapping_show_app(expr),
            _ => false,
        }
    }

    fn is_non_wrapping_show_app(&self, expr: &Expr) -> bool {
        let mut head = expr;
        let mut piped = None;
        if let ExprKind::App {
            func,
            arg,
            arg_first: true,
            stage,
        } = &expr.kind
        {
            if *stage != Stage::Pure {
                return false;
            }
            piped = Some(arg.as_ref());
            head = func;
        }
        let (head, args) = head.spine();
        if args.iter().any(|(_, s)| *s != Stage::Pure) {
            return false;
        }
        let total = args.len() + usize::from(piped.is_some());
        let first_arg = args.first().map(|(a, _)| *a).or(piped);
        let lang = self.input.lang;

        if total == 1 && matches!(self.scalar_method_head(head), Some(ScalarMethod::Show(_))) {
            return true;
        }
        let show_method = lang.get(Lang::ShowMethod).map(|(_, m)| m);
        match &head.kind {
            ExprKind::Method { dict, name, .. }
                if total == 1 && show_method == Some(name.as_str()) =>
            {
                self.is_non_wrapping_show_dict(dict)
            }
            ExprKind::Global { module, name, .. } => {
                self.is_non_wrapping_show_global(module, name, total, first_arg)
            }
            ExprKind::Dicts(inner, _) => {
                let ExprKind::Global { module, name, .. } = &inner.kind else {
                    return false;
                };
                self.is_non_wrapping_show_global(module, name, total, first_arg)
            }
            _ => false,
        }
    }

    fn is_non_wrapping_show_global(
        &self,
        module: &str,
        name: &str,
        total_args: usize,
        first_arg: Option<&Expr>,
    ) -> bool {
        let lang = self.input.lang;
        if lang.get(Lang::Instances).is_some_and(|(m, _)| m == module) {
            match (name, total_args) {
                ("show_int64" | "show_uint64" | "show_arg", 1) | ("show_list", 2) => return true,
                ("show_prim", 1) => {
                    return first_arg.is_some_and(|a| self.is_atom_show_prim_arg(a));
                }
                _ => {}
            }
        }
        if total_args == 1
            && let Some((_, show_method)) = lang.get(Lang::ShowMethod)
            && let Some(inst_name) = strip_method_instance_name(name, show_method)
        {
            return self.is_non_wrapping_show_instance(home(module, name), inst_name);
        }
        false
    }

    fn is_atom_show_prim_arg(&self, arg: &Expr) -> bool {
        if let Some(gt) = self
            .predict_go_type(arg, &[])
            .or_else(|| self.go_type_of(arg.ty.as_deref()))
        {
            return matches!(gt, GoType::Scalar(_) | GoType::Ordering);
        }
        let Some(ty) = arg.ty.as_deref() else {
            return false;
        };
        let unfolded = match self.decls {
            Some(decls) => unfold_head(decls, ty).ok(),
            None => None,
        };
        let ty = unfolded.as_deref().unwrap_or(ty);
        if Native::of(self.input.lang, Some(ty)).is_some() {
            return true;
        }
        let IrType::Named { module, name, args } = ty else {
            return false;
        };
        args.is_empty()
            && (self.input.lang.is(Lang::Unit, module, name)
                || is_ordering_type(self.input.lang, module, name))
    }

    fn is_non_wrapping_show_dict(&self, dict: &Dict) -> bool {
        let lang = self.input.lang;
        let Some((_, show_cls)) = lang.get(Lang::Show) else {
            return false;
        };
        match dict {
            Dict::Structural { class, .. } => class.rsplit('.').next() == Some(show_cls),
            Dict::Instance { module, name, .. } => self.is_non_wrapping_show_instance(module, name),
            _ => false,
        }
    }

    fn is_non_wrapping_show_instance(&self, module: &str, inst_name: &str) -> bool {
        let lang = self.input.lang;
        if lang.get(Lang::Instances).is_some_and(|(m, _)| m == module)
            && let Some((_, show_cls)) = lang.get(Lang::Show)
            && let Some((cls, tail)) = inst_name.split_once(' ')
            && cls == show_cls
        {
            const ATOM_LANGS: [Lang; 14] = [
                Lang::Int,
                Lang::Float,
                Lang::Bool,
                Lang::String,
                Lang::Int8,
                Lang::Int16,
                Lang::Int64,
                Lang::UInt8,
                Lang::UInt16,
                Lang::UInt32,
                Lang::UInt64,
                Lang::Float32,
                Lang::BigInt,
                Lang::Unit,
            ];
            if tail == "Ordering"
                || ATOM_LANGS
                    .iter()
                    .any(|&role| lang.get(role).is_some_and(|(_, n)| n == tail))
            {
                return true;
            }
            if let Some((_, list_name)) = lang.get(Lang::List)
                && tail
                    .strip_prefix('(')
                    .and_then(|s| s.strip_suffix(')'))
                    .and_then(|s| s.strip_prefix(list_name))
                    .is_some_and(|rest| rest.starts_with(' '))
            {
                return true;
            }
            return false;
        }
        self.is_derived_nullary_show(module, inst_name)
    }

    fn is_derived_nullary_show(&self, module: &str, inst_name: &str) -> bool {
        let Some(derived) = self.derived else {
            return false;
        };
        let Some(decls) = self.decls else {
            return false;
        };
        let Some(entry) = derived.get(&(module.to_owned(), inst_name.to_owned())) else {
            return false;
        };
        if entry.class != Lang::Show || entry.constructors.is_empty() {
            return false;
        }
        entry.constructors.iter().all(|(c_mod, c_ty, c_name)| {
            let display = c_name.rsplit('$').next().unwrap_or(c_name);
            if display.contains(' ') {
                return false;
            }
            decls
                .get(&(c_mod.as_str(), c_ty.as_str()))
                .and_then(|info| info.decl.constructors.iter().find(|c| c.name == *c_name))
                .is_some_and(|ctor| ctor.rep == Rep::Tagged && ctor.fields.is_empty())
        })
    }
}

fn starts_with_show_opener(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Lit(Lit::String(s)) => s.starts_with(['[', '(', '{', '"']),
        ExprKind::Block(_, res) => starts_with_show_opener(res),
        ExprKind::Binary(BinOp::Concat, lhs, _) => starts_with_show_opener(lhs),
        _ => false,
    }
}

fn text_needs_no_wrap(s: &str) -> bool {
    s.is_empty() || s.starts_with(['[', '(', '{', '"']) || !s.contains(' ')
}

/// Extracts `<instance_name>` from `<instance_name>$<method>` or its
/// specialized copy `<instance_name>$<method>$m_<hash>` / `$s_<hash>`.
fn strip_method_instance_name<'a>(global_name: &'a str, method: &str) -> Option<&'a str> {
    let suffix = format!("${method}");
    if let Some(inst) = global_name.strip_suffix(&suffix) {
        return Some(inst);
    }
    let marker = format!("${method}$");
    let (inst, rest) = global_name.split_once(&marker)?;
    (rest.starts_with("m_") || rest.starts_with("s_")).then_some(inst)
}
