//! Pre-specialization pipeline fusion pass for `flick/native` (`#2561`).
//!
//! Runs `flick_backend_support::opt::fuse_list::fuse_with_report` over user
//! module bodies before polymorphic specialization so `List`, `Bytes`,
//! `OwnedArray`/`Slice`, and `Seq` pipelines lower directly into single-pass
//! allocation-free LLVM scalar loops when optimizations are enabled
//! (`policy.flick_opt`), while leaving `--profile debug` builds unfused.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::mem;

use flick_backend_support::Known;
use flick_backend_support::opt::fuse_list::{self, FuseMode, FusionReport};
use flick_backend_support::opt::{droppable, each_use, exits, rename, size};
use flick_ir::{Expr, ExprKind, Item, ItemKind, Lit, Module, Param, Pat, Program, Stage, Stmt};

/// Maximum AST node count for inlining a non-recursive pure same-module helper
/// into pipeline callbacks before fusion.
const MAX_HELPER_INLINE_NODES: usize = 96;

/// Runs pipeline fusion on non-stdlib modules of `program` when `enabled`.
///
/// Mutates `program` in place when owned, or clones only when at least one
/// user body is rewritten. Always returns the deterministic [`FusionReport`].
pub(super) fn maybe_fuse_program(
    mut program: Cow<'_, Program>,
    enabled: bool,
) -> (Cow<'_, Program>, FusionReport) {
    if !enabled {
        return (program, FusionReport::default());
    }
    let (rewritten_modules, report) = {
        let program_ref = program.as_ref();
        let has_builtin_flag = program_ref.modules.iter().any(|m| m.builtin);
        let has_std_pkg = program_ref
            .modules
            .iter()
            .any(|m| m.package.as_deref() == Some("std"));
        let own: Vec<&str> = program_ref
            .modules
            .iter()
            .filter(|m| is_user_module(m, has_builtin_flag, has_std_pkg))
            .map(|m| m.name.as_str())
            .collect();
        let known = Known::of_program(&program_ref.lang, &own);

        let mut report = FusionReport::default();
        let mut fresh = 0usize;
        let mut rewritten_modules: Vec<(usize, Module)> = Vec::new();

        for (mod_idx, module) in program_ref.modules.iter().enumerate() {
            if !is_user_module(module, has_builtin_flag, has_std_pkg)
                || is_fused_stdlib_module(&module.name)
            {
                continue;
            }
            let helpers = collect_pure_leaf_helpers(module);
            let mut cloned_mod: Option<Module> = None;
            for (item_idx, item) in module.items.iter().enumerate() {
                if !item.allows_optimization() {
                    continue;
                }
                let Some(new_item) = fuse_item(
                    item,
                    &module.name,
                    &helpers,
                    &mut fresh,
                    &known,
                    &mut report,
                ) else {
                    continue;
                };
                let target = cloned_mod.get_or_insert_with(|| module.clone());
                target.items[item_idx] = new_item;
            }
            if let Some(m) = cloned_mod {
                rewritten_modules.push((mod_idx, m));
            }
        }
        (rewritten_modules, report)
    };

    if !rewritten_modules.is_empty() {
        let out = program.to_mut();
        for (idx, module) in rewritten_modules {
            out.modules[idx] = module;
        }
    }
    (program, report)
}

fn fuse_item(
    item: &Item,
    module_name: &str,
    helpers: &BTreeMap<String, PureHelper>,
    fresh: &mut usize,
    known: &Known<'_>,
    report: &mut FusionReport,
) -> Option<Item> {
    match &item.kind {
        ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
            let mut body_copy = body.clone();
            let pre_changed =
                pre_inline_pipeline_helpers(&mut body_copy, module_name, helpers, fresh, known);
            let fuse_changed = fuse_list::fuse_with_report(
                &mut body_copy,
                fresh,
                known,
                FuseMode::All,
                Some(report),
            );
            if pre_changed || fuse_changed {
                let mut out = item.clone();
                match &mut out.kind {
                    ItemKind::Value { body: dst, .. } | ItemKind::Destructure { body: dst, .. } => {
                        *dst = body_copy;
                    }
                    _ => unreachable!(),
                }
                Some(out)
            } else {
                None
            }
        }
        ItemKind::Instance { methods, .. } => {
            let mut changed = false;
            let mut new_methods: Vec<(String, Expr)> = Vec::with_capacity(methods.len());
            for (name, body) in methods {
                let mut body_copy = body.clone();
                changed |=
                    pre_inline_pipeline_helpers(&mut body_copy, module_name, helpers, fresh, known);
                if fuse_list::fuse_with_report(
                    &mut body_copy,
                    fresh,
                    known,
                    FuseMode::All,
                    Some(report),
                ) {
                    changed = true;
                }
                new_methods.push((name.clone(), body_copy));
            }
            if changed {
                let mut out = item.clone();
                if let ItemKind::Instance { methods: dst, .. } = &mut out.kind {
                    *dst = new_methods;
                }
                Some(out)
            } else {
                None
            }
        }
        ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => None,
    }
}

struct PureHelper {
    params: Vec<Param>,
    body: Expr,
    full_lambda: Expr,
}

fn collect_pure_leaf_helpers(module: &Module) -> BTreeMap<String, PureHelper> {
    let mut map = BTreeMap::new();
    for item in &module.items {
        let ItemKind::Value {
            name, dicts, body, ..
        } = &item.kind
        else {
            continue;
        };
        if !dicts.is_empty() || !item.allows_optimization() {
            continue;
        }
        let ExprKind::Lambda {
            params,
            body: inner,
        } = &body.kind
        else {
            continue;
        };
        if params.is_empty()
            || !params
                .iter()
                .all(|p| p.stage == Stage::Pure && matches!(p.pat, Pat::Bind(_) | Pat::Wild))
            || exits(inner)
            || size(inner) > MAX_HELPER_INLINE_NODES
            || mentions_module_global(inner, &module.name)
        {
            continue;
        }
        map.insert(
            name.clone(),
            PureHelper {
                params: params.clone(),
                body: (**inner).clone(),
                full_lambda: body.clone(),
            },
        );
    }
    map
}

fn mentions_module_global(expr: &Expr, module_name: &str) -> bool {
    let mut found = false;
    expr.walk_preorder(&mut |node| {
        if let ExprKind::Global { module, .. } = &node.kind
            && module == module_name
        {
            found = true;
        }
    });
    found
}

fn pre_inline_pipeline_helpers(
    expr: &mut Expr,
    module_name: &str,
    helpers: &BTreeMap<String, PureHelper>,
    fresh: &mut usize,
    known: &Known<'_>,
) -> bool {
    let mut changed = false;
    // 1. Expand pure non-recursive lambda-factory calls with droppable args
    //    (e.g. `let transform = make_transform 3 13` -> `let transform = fun sig -> ...`).
    expr.walk_postorder_mut(&mut |node| {
        if let Some(expanded) = try_expand_lambda_factory(node, module_name, helpers, fresh) {
            *node = expanded;
            changed = true;
            return;
        }
        // 1b. Inline pure consumer helpers applied to a fusable List producer
        //     (e.g. `sum (List.map .value rows)` -> `List.fold_left ... (List.map .value rows)`).
        if let Some(expanded) =
            try_inline_pipeline_consumer_helper(node, module_name, helpers, fresh, known)
        {
            *node = expanded;
            changed = true;
            return;
        }
        // 2. Inline bare pure leaf helpers passed as direct callbacks to fusable List ops
        //    (e.g. `List.initialize n make_signal` -> `List.initialize n (fun i -> ...)`).
        if try_inline_pipeline_callback_global(node, module_name, helpers, fresh, known) {
            changed = true;
        }
    });
    // 3. Substitute single-use pure `let f = fun ... -> ...` bindings into pipeline callbacks
    //    so `fuse_list` sees the lambda directly and proves totality.
    expr.walk_postorder_mut(&mut |node| {
        if let ExprKind::Block(stmts, tail) = &mut node.kind {
            changed |= inline_single_use_lambda_lets(stmts, tail);
        }
    });
    changed
}

fn try_expand_lambda_factory(
    node: &Expr,
    module_name: &str,
    helpers: &BTreeMap<String, PureHelper>,
    fresh: &mut usize,
) -> Option<Expr> {
    let (head, args) = node.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if module != module_name || args.is_empty() {
        return None;
    }
    let helper = helpers.get(name)?;
    if args.len() != helper.params.len() || !matches!(helper.body.kind, ExprKind::Lambda { .. }) {
        return None;
    }
    if !args
        .iter()
        .all(|a| matches!(a.kind, ExprKind::Lit(_) | ExprKind::Local(_)))
    {
        return None;
    }
    let mut body = helper.body.clone();
    let suffix = format!("$pi{}", next_id(fresh));
    rename(&mut body, &suffix);
    let mut subst = HashMap::new();
    for (param, arg) in helper.params.iter().zip(args.iter()) {
        if let Pat::Bind(p) = &param.pat {
            subst.insert(p.clone(), (*arg).clone());
        }
    }
    subst_locals(&mut body, &subst);
    body.span = node.span;
    if body.ty.is_none() {
        body.ty.clone_from(&node.ty);
    }
    Some(body)
}

fn is_fusable_list_producer(expr: &Expr, known: &Known<'_>) -> bool {
    let (head, args) = expr.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return false;
    };
    if args.is_empty() {
        return false;
    }
    known.is(flick_ir::Lang::ListMap, module, name)
        || known.is(flick_ir::Lang::ListFilter, module, name)
        || known.is(flick_ir::Lang::ListFilterMap, module, name)
        || (matches!(module.as_str(), "List" | "List.Core")
            && known.builtin(module)
            && matches!(name.as_str(), "range" | "initialize" | "zip" | "reverse"))
}

fn body_contains_list_consumer(expr: &Expr, known: &Known<'_>) -> bool {
    let mut found = false;
    expr.walk_preorder(&mut |node| {
        if let ExprKind::Global { module, name, .. } = &node.kind
            && (known.is(flick_ir::Lang::ListFoldLeft, module, name)
                || known.is(flick_ir::Lang::ListMap, module, name)
                || known.is(flick_ir::Lang::ListFilter, module, name)
                || known.is(flick_ir::Lang::ListFilterMap, module, name)
                || (matches!(module.as_str(), "List" | "List.Core")
                    && known.builtin(module)
                    && matches!(name.as_str(), "all" | "any" | "count_by" | "length")))
        {
            found = true;
        }
    });
    found
}

fn try_inline_pipeline_consumer_helper(
    node: &Expr,
    module_name: &str,
    helpers: &BTreeMap<String, PureHelper>,
    fresh: &mut usize,
    known: &Known<'_>,
) -> Option<Expr> {
    let (head, args) = node.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if module != module_name || args.len() != 1 {
        return None;
    }
    let helper = helpers.get(name)?;
    if helper.params.len() != 1 || !is_fusable_list_producer(args[0], known) {
        return None;
    }
    if !body_contains_list_consumer(&helper.body, known) {
        return None;
    }
    let Pat::Bind(pname) = &helper.params[0].pat else {
        return None;
    };
    let mut uses = 0usize;
    each_use(&helper.body, &mut |u| {
        if u == pname {
            uses += 1;
        }
    });
    if uses != 1 {
        return None;
    }
    let mut body = helper.body.clone();
    let suffix = format!("$pi{}", next_id(fresh));
    rename(&mut body, &suffix);
    let mut subst = HashMap::new();
    subst.insert(pname.clone(), args[0].clone());
    subst_locals(&mut body, &subst);
    body.span = node.span;
    if body.ty.is_none() {
        body.ty.clone_from(&node.ty);
    }
    Some(body)
}

fn try_inline_pipeline_callback_global(
    node: &mut Expr,
    module_name: &str,
    helpers: &BTreeMap<String, PureHelper>,
    fresh: &mut usize,
    known: &Known<'_>,
) -> bool {
    let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        ..
    } = &mut node.kind
    else {
        return false;
    };
    let (head_mod, head_name, arg_index) = {
        let (head, prefix_args) = func.pure_spine();
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return false;
        };
        (module.clone(), name.clone(), prefix_args.len())
    };
    let is_cb_pos = (matches!(head_mod.as_str(), "List" | "List.Core")
        && known.builtin(&head_mod)
        && head_name == "initialize"
        && arg_index == 1)
        || (known.is(flick_ir::Lang::ListMap, &head_mod, &head_name) && arg_index == 0)
        || (known.is(flick_ir::Lang::ListFilter, &head_mod, &head_name) && arg_index == 0)
        || (known.is(flick_ir::Lang::ListFilterMap, &head_mod, &head_name) && arg_index == 0)
        || (known.is(flick_ir::Lang::ListFoldLeft, &head_mod, &head_name) && arg_index == 0);
    if !is_cb_pos {
        return false;
    }
    let ExprKind::Global { module, name, .. } = &arg.kind else {
        return false;
    };
    if module != module_name {
        return false;
    }
    let Some(helper) = helpers.get(name) else {
        return false;
    };
    let mut lam = helper.full_lambda.clone();
    let suffix = format!("$pi{}", next_id(fresh));
    rename(&mut lam, &suffix);
    lam.span = arg.span;
    if lam.ty.is_none() {
        lam.ty.clone_from(&arg.ty);
    }
    **arg = lam;
    true
}

fn inline_single_use_lambda_lets(stmts: &mut Vec<Stmt>, tail: &mut Expr) -> bool {
    let mut changed = false;
    let mut i = 0usize;
    while i < stmts.len() {
        let candidate = match &stmts[i] {
            Stmt::Let {
                pat: Pat::Bind(name),
                value,
                ..
            } if matches!(value.kind, ExprKind::Lambda { .. }) && droppable(value) => {
                Some(name.clone())
            }
            _ => None,
        };
        let Some(name) = candidate else {
            i += 1;
            continue;
        };
        let mut uses = 0usize;
        let mut shadowed = false;
        for stmt in &stmts[i + 1..] {
            count_stmt_uses(stmt, &name, &mut uses);
            if stmt_shadows(stmt, &name) {
                shadowed = true;
                break;
            }
        }
        if !shadowed {
            each_use(tail, &mut |u| {
                if u == name {
                    uses += 1;
                }
            });
        }
        if uses != 1 {
            i += 1;
            continue;
        }
        let Stmt::Let { value: lam, .. } = mem::replace(
            &mut stmts[i],
            Stmt::Expr(Expr::new(ExprKind::Lit(Lit::Unit), tail.span)),
        ) else {
            unreachable!();
        };
        let mut repl = Some(lam);
        for stmt in &mut stmts[i + 1..] {
            substitute_once_stmt(stmt, &name, &mut repl);
            if repl.is_none() || stmt_shadows(stmt, &name) {
                break;
            }
        }
        if repl.is_some() {
            substitute_once_expr(tail, &name, &mut repl);
        }
        stmts.remove(i);
        changed = true;
    }
    changed
}

fn count_stmt_uses(stmt: &Stmt, name: &str, uses: &mut usize) {
    let value = match stmt {
        Stmt::Let { value, .. }
        | Stmt::Var { value, .. }
        | Stmt::Assign(_, value)
        | Stmt::Expr(value)
        | Stmt::Fun { value, .. } => value,
    };
    each_use(value, &mut |u| {
        if u == name {
            *uses += 1;
        }
    });
}

fn stmt_shadows(stmt: &Stmt, name: &str) -> bool {
    match stmt {
        Stmt::Let { pat, .. } => {
            let mut bs = Vec::new();
            pat.binders(&mut bs);
            bs.contains(&name)
        }
        Stmt::Var { name: n, .. } | Stmt::Fun { name: n, .. } => n == name,
        Stmt::Assign(..) | Stmt::Expr(_) => false,
    }
}

fn substitute_once_stmt(stmt: &mut Stmt, name: &str, repl: &mut Option<Expr>) {
    let value = match stmt {
        Stmt::Let { value, .. }
        | Stmt::Var { value, .. }
        | Stmt::Assign(_, value)
        | Stmt::Expr(value)
        | Stmt::Fun { value, .. } => value,
    };
    substitute_once_expr(value, name, repl);
}

fn substitute_once_expr(expr: &mut Expr, name: &str, repl: &mut Option<Expr>) {
    if repl.is_none() {
        return;
    }
    if let ExprKind::Local(l) = &expr.kind
        && l == name
        && let Some(val) = repl.take()
    {
        *expr = val;
        return;
    }
    expr.each_child_mut(&mut |c| substitute_once_expr(c, name, repl));
}

fn subst_locals(expr: &mut Expr, map: &HashMap<String, Expr>) {
    if let ExprKind::Local(l) = &expr.kind
        && let Some(rep) = map.get(l)
    {
        let span = expr.span;
        let ty = expr.ty.clone();
        *expr = rep.clone();
        expr.span = span;
        if expr.ty.is_none() {
            expr.ty = ty;
        }
        return;
    }
    expr.each_child_mut(&mut |c| subst_locals(c, map));
}

fn next_id(fresh: &mut usize) -> usize {
    let id = *fresh;
    *fresh += 1;
    id
}

fn is_user_module(module: &Module, has_builtin_flag: bool, has_std_pkg: bool) -> bool {
    if module.builtin || module.package.as_deref() == Some("std") {
        return false;
    }
    if has_builtin_flag || has_std_pkg {
        return true;
    }
    !is_known_stdlib_name(&module.name)
}

fn is_fused_stdlib_module(name: &str) -> bool {
    matches!(name, "List" | "OwnedArray.Core" | "Seq")
        || name.starts_with("List.")
        || name.starts_with("Seq.")
}

fn is_known_stdlib_name(name: &str) -> bool {
    matches!(
        name,
        "Prelude"
            | "Core"
            | "Instances"
            | "Option"
            | "Result"
            | "Int"
            | "Float"
            | "String"
            | "Bool"
            | "Collections"
            | "Proven"
            | "List"
            | "Bytes"
            | "OwnedArray"
            | "Seq"
            | "Ref"
            | "Atomic"
            | "Scope"
            | "Effect"
            | "Local"
    ) || name.starts_with("List.")
        || name.starts_with("OwnedArray.")
        || name.starts_with("Seq.")
        || name.starts_with("Std.")
        || name.starts_with("Local.")
}
