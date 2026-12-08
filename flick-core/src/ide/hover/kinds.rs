use std::ptr;

use super::{Ide, as_written, tree};
use crate::iface::Namespace;
use crate::project::Analyzed;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{
    Form, Instance, Kind, Type, TypeDef, Variance, format_parameter_markdown, is_type, show_type,
};

const ROW_KIND_DESCRIPTION: &str = "The kind of rows whose entries have kind `k`. `Row Type` is the kind of record field rows (also written `FieldRow`); it is separate from service, error and capture rows.";
const ARROW_KIND_DESCRIPTION: &str = "A kind arrow describes a type constructor: it takes an argument of the kind on the left and produces a result of the kind on the right. `List` has kind `Type -> Type`.";
const FUN_KIND_DESCRIPTION: &str = "The kind of a type-level function: it can be applied, but not matched or taken apart as a type constructor can.";
const OPTION_KIND_DESCRIPTION: &str =
    "An optional type-level index, with members `None` and `Some x` from `Row`.";

#[inline(never)]
fn fenced(code: &str, note: &str) -> String {
    let mut out = String::with_capacity(code.len() + note.len() + 16);
    out.push_str("```flick\n");
    out.push_str(code);
    out.push_str("\n```");
    if !note.is_empty() {
        out.push_str("\n\n");
        out.push_str(note);
    }
    out
}

/// Adding a `Kind` variant must also give it a hover description.
pub(super) fn kind_description(kind: &Kind) -> &'static str {
    match kind {
        Kind::Type => {
            "The kind of ordinary value types, such as `String` and `List String`. A type constructor can take type arguments: `List` has kind `Type -> Type`."
        }
        Kind::Module => {
            "The kind of a structural `type module` contract. A named static module can satisfy it, and `Module Sig` can carry a matching module as a value."
        }
        Kind::ServiceRow => {
            "A row of service identities, used for the requirements of computations such as `Eff r e a` and for the inputs and outputs of layers. `none` is the empty row."
        }
        Kind::ErrorRow => {
            "A row of errors a computation may fail with. Its entries come from `type error` declarations; `none` means no declared errors."
        }
        Kind::CaptureRow => {
            "A row of regions a value may capture, written in a qualifier such as `T^c`. Captures are checked statically and are separate from effect rows."
        }
        Kind::Symbol => {
            "The kind of type-level string labels such as `\"name\"`, used to identify fields and other named entries."
        }
        Kind::Region => {
            "The kind of a region identity, used to tie a resource to its lifetime, as in `File s` where `s : Region`."
        }
        Kind::Constraint => {
            "The kind of type-class constraints, such as `Eq a`, which can appear before `=>` in a signature."
        }
        Kind::Service => {
            "The kind of a service identity. Service rows contain these identities; a service such as `Clock` contributes one to a row."
        }
        Kind::Row(element) if **element == Kind::Type => {
            "The kind of record field rows, equivalent to `Row Type`. An open record can have a field-row tail such as `{ name : String | rest }`."
        }
        Kind::Row(_) => ROW_KIND_DESCRIPTION,
        Kind::Named { .. } | Kind::App(..) => {
            "A kind defined by a `kind` declaration and its members. Use one of them as a type-level argument."
        }
        Kind::Nat => "The kind of exact non-negative type-level numbers: `0`, `1`, … and `Succ n`.",
        Kind::Int => "The kind of exact signed type-level numbers, such as `-1`.",
        Kind::Char => "The kind of one Unicode scalar at the type level, such as `'a'`.",
        Kind::List(_) => {
            "The kind of type-level lists, such as `[1, 2]`; the type `List a` of values is a different thing."
        }
        Kind::Tuple(_) => "The kind of a type-level tuple, such as `(1, 'a')`.",
        Kind::Var(_) => {
            "A kind variable of a kind signature: each use of the declaration chooses its kind."
        }
        Kind::Arrow(_, _) => ARROW_KIND_DESCRIPTION,
        Kind::Fun(_, _) => FUN_KIND_DESCRIPTION,
        Kind::Meta(_) => {
            "A kind still being inferred from how its type variable is used. If nothing determines it, the kind becomes `Type`."
        }
    }
}

impl Ide<'_> {
    /// The checked kind of a declaration parameter, kind variable, or signature
    /// variable, both where it is bound and where it is used in that declaration.
    #[inline(never)]
    fn variable_kind_hover(&self, file: FileId, offset: u32) -> Option<(String, (u32, u32))> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let (node, token) = path.iter().rev().find_map(|node| {
            if !matches!(
                node.kind,
                K::TypeParam | K::VarPat | K::ForallType | K::NameType | K::Fundep
            ) {
                return None;
            }
            node.child_tokens()
                .find(|t| t.kind == K::Ident && t.start <= offset && offset < t.end)
                .map(|t| (*node, t))
        })?;

        let name = token.text(text);
        let at = (token.start, token.end);

        // Kind parameters of `kind Tree k = Leaf k` and `forall k.` in `type F : forall k. …`.
        if let Some(note) = kind_variable_hover(&path, name, text) {
            return Some((fenced(&format!("{name} : Kind"), note), at));
        }

        // An annotation's kind syntax is handled by `kind_hover` itself.
        if (path.iter().any(|n| n.kind == K::TypeParam) && node.kind == K::NameType)
            || kind_syntax_container(&path, offset).is_some()
        {
            return None;
        }
        // Only treat `VarPat` as a type-level parameter when inside a `TypeLetDecl`.
        if node.kind == K::VarPat && !path.iter().any(|n| n.kind == K::TypeLetDecl) {
            return None;
        }

        let signature = path.iter().rev().find(|n| n.kind == K::Signature);
        let (kind, constraints, variance) = signature
            .and_then(|sig| self.signature_variable_info(m, &path, sig, name))
            .map(|(k, c)| (k, c, None))
            .or_else(|| Self::instance_parameter_info(m, &path, name).map(|(k, c)| (k, c, None)))
            .or_else(|| self.declaration_parameter_info(m, &path, name))?;
        let prefix = match constraints.as_slice() {
            [] => String::new(),
            [constraint] => format!("{constraint} => "),
            _ => format!("({}) => ", constraints.join(", ")),
        };
        let code = format!("{prefix}{name} : {kind}");
        let mut body = if kind == Kind::Type {
            String::new()
        } else {
            kind_description(&kind).to_owned()
        };
        if let Some(variance) = variance {
            if !body.is_empty() {
                body.push_str("\n\n");
            }
            body.push_str("Variance: ");
            body.push_str(&format_parameter_markdown(None, variance));
        }
        Some((fenced(&code, &body), at))
    }

    fn signature_variable_info(
        &self,
        m: &Analyzed,
        path: &[&Node],
        signature: &Node,
        name: &str,
    ) -> Option<(Kind, Vec<String>)> {
        forall_info(
            signature_scheme(m, path, signature, self.text(m.file))?,
            name,
        )
    }

    fn instance_parameter_info(
        m: &Analyzed,
        path: &[&Node],
        name: &str,
    ) -> Option<(Kind, Vec<String>)> {
        let inst = instance_of(m, path.iter().rev().find(|n| n.kind == K::InstanceDecl)?)?;
        let var = inst.vars.iter().find(|v| v.name == name)?;
        Some((var.kind.clone(), constraints_for(&inst.context, name)))
    }

    fn declaration_parameter_info(
        &self,
        m: &Analyzed,
        path: &[&Node],
        name: &str,
    ) -> Option<(Kind, Vec<String>, Option<Variance>)> {
        let text = self.text(m.file);
        let decl = path.iter().rev().find(|n| {
            matches!(
                n.kind,
                K::TypeDecl | K::TypeLetDecl | K::ErrorDecl | K::ClassDecl | K::ServiceDecl
            )
        })?;
        let (params, def) = decl_params(m, decl, text)?;
        let (index, (_, p_kind)) = params
            .into_iter()
            .enumerate()
            .find(|(_, (p_name, _))| p_name == name)?;
        let (constraints, variance) = if decl.kind == K::TypeLetDecl {
            (Vec::new(), None)
        } else {
            let cs = match &def.form {
                Form::Class { supers, .. } => constraints_for(supers, name),
                _ => Vec::new(),
            };
            (cs, def.variance.get(index).copied())
        };
        Some((p_kind, constraints, variance))
    }

    /// Kinds in `(parameter : Kind)` annotations, `type F : Kind` signatures,
    /// and `kind K = …` variant fields.
    #[inline(never)]
    pub(super) fn kind_hover(&self, file: FileId, offset: u32) -> Option<(String, (u32, u32))> {
        if let Some(hover) = self.variable_kind_hover(file, offset) {
            return Some(hover);
        }
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let _container = kind_syntax_container(&path, offset)?;

        if let Some((arrow, token)) = path.iter().rev().find_map(|node| {
            if node.kind != K::ArrowType {
                return None;
            }
            node.child_tokens()
                .find(|t| t.kind == K::Arrow && t.start <= offset && offset < t.end)
                .map(|token| (*node, token))
        }) {
            let is_fun_arrow = path
                .iter()
                .find(|n| n.kind == K::KindSignature)
                .and_then(|sig| tree::name_of(sig, K::Con, text))
                .is_some_and(|sig_name| {
                    m.tree.nodes().any(|d| {
                        d.kind == K::TypeLetDecl && tree::name_of(d, K::Con, text) == Some(sig_name)
                    })
                });
            let desc = if is_fun_arrow {
                FUN_KIND_DESCRIPTION
            } else {
                ARROW_KIND_DESCRIPTION
            };
            return Some((
                fenced(&as_written(arrow, text), desc),
                (token.start, token.end),
            ));
        }

        let name = path.iter().rev().find(|n| n.kind == K::NameType)?;
        let token = name
            .child_tokens()
            .find(|t| t.kind == K::Con && t.start <= offset && offset < t.end)?;
        if name.child_tokens().filter(|t| t.kind == K::Con).count() != 1 {
            return None;
        }
        let at = (token.start, token.end);
        let word = token.text(text);
        let applied_head = path.iter().any(|n| {
            n.kind == K::AppType && n.nodes().next().is_some_and(|head| ptr::eq(head, *name))
        });
        let (code, note) = if word == "Row" && applied_head {
            ("Row k", ROW_KIND_DESCRIPTION)
        } else if word == "List" && applied_head {
            (
                "List k",
                kind_description(&Kind::List(Box::new(Kind::Type))),
            )
        } else if word == "Option" && applied_head {
            ("Option k", OPTION_KIND_DESCRIPTION)
        } else {
            let kind = Kind::builtin(word)?;
            (word, kind_description(&kind))
        };
        Some((fenced(code, note), at))
    }
}

/// Collects all enclosing lexical rigid type variables `(name, kind)` in scope at `path`.
pub(super) fn enclosing_rigid_vars(
    ide: &Ide<'_>,
    m: &Analyzed,
    path: &[&Node],
) -> Vec<(String, Kind)> {
    let text = ide.text(m.file);
    let mut vars: Vec<(String, Kind)> = Vec::new();
    let mut push = |name: String, kind: Kind| {
        if let Some(existing) = vars.iter_mut().find(|(n, _)| *n == name) {
            existing.1 = kind;
        } else {
            vars.push((name, kind));
        }
    };

    for node in path {
        match node.kind {
            K::TypeDecl | K::TypeLetDecl | K::ErrorDecl | K::ClassDecl | K::ServiceDecl => {
                if let Some((params, _)) = decl_params(m, node, text) {
                    for (n, k) in params {
                        push(n, k);
                    }
                }
            }
            K::InstanceDecl => {
                if let Some(inst) = instance_of(m, node) {
                    for v in &inst.vars {
                        push(v.name.clone(), v.kind.clone());
                    }
                }
            }
            K::Signature => {
                if let Some(scheme) = signature_scheme(m, path, node, text) {
                    scheme.visit(&mut |ty| {
                        if let Type::Forall { vars: fv, .. } = ty {
                            for b in fv {
                                push(b.name.clone(), b.kind.clone());
                            }
                        }
                    });
                }
            }
            K::ForallType if !path.iter().any(|n| n.kind == K::Signature) => {
                for t in node.child_tokens().filter(|t| t.kind == K::Ident) {
                    push(t.text(text).to_owned(), Kind::Type);
                }
                for p in node.nodes().filter(|n| n.kind == K::TypeParam) {
                    if let Some(t) = p.child_tokens().find(|t| t.kind == K::Ident) {
                        push(t.text(text).to_owned(), Kind::Type);
                    }
                }
            }
            _ => {}
        }
    }
    vars
}

fn instance_of<'a>(m: &'a Analyzed, decl: &Node) -> Option<&'a Instance> {
    let info = m.typing.instances.iter().find(|i| i.span == decl.range())?;
    m.typing
        .declarations
        .instances
        .iter()
        .find(|i| i.module == m.name && i.name == info.name)
}

fn signature_scheme<'a>(
    m: &'a Analyzed,
    path: &[&Node],
    signature: &Node,
    text: &str,
) -> Option<&'a Type> {
    let member = tree::name_of(signature, K::Ident, text)?;
    if let Some(ty) = signature.nodes().next()
        && let Some(scheme) = m.typing.signature_types.get(&ty.range())
    {
        return Some(scheme);
    }
    let parent = path
        .iter()
        .rev()
        .find(|n| matches!(n.kind, K::ClassDecl | K::ServiceDecl));
    match parent {
        Some(decl) if decl.kind == K::ServiceDecl => {
            let owner = tree::name_of(decl, K::Con, text)?;
            let def = m
                .typing
                .declarations
                .find(Namespace::Type, owner)?
                .definition
                .as_ref()?;
            let Form::Service { operations, .. } = &def.form else {
                return None;
            };
            Some(&operations.iter().find(|op| op.name == member)?.ty)
        }
        _ => m
            .typing
            .declarations
            .find(Namespace::Value, member)?
            .scheme
            .as_ref(),
    }
}

fn kind_syntax_container<'a>(path: &[&'a Node], offset: u32) -> Option<&'a Node> {
    if let Some(param) = path.iter().find(|n| n.kind == K::TypeParam) {
        let ann = param.nodes().next()?;
        if ann.range().0 <= offset && offset < ann.range().1 {
            return Some(ann);
        }
    }
    if let Some(sig) = path.iter().find(|n| n.kind == K::KindSignature) {
        let kind_node = sig.nodes().last()?;
        if kind_node.range().0 <= offset && offset < kind_node.range().1 {
            return Some(kind_node);
        }
    }
    if path.iter().any(|n| n.kind == K::KindDecl)
        && let Some(variant) = path.iter().find(|n| n.kind == K::Variant)
        && let Some(field) = variant
            .nodes()
            .find(|f| is_type(f.kind) && f.range().0 <= offset && offset < f.range().1)
    {
        return Some(field);
    }
    None
}

fn kind_variable_hover(path: &[&Node], name: &str, text: &str) -> Option<&'static str> {
    if let Some(decl) = path.iter().find(|n| n.kind == K::KindDecl) {
        let is_param = decl
            .nodes()
            .filter(|n| n.kind == K::TypeParam)
            .any(|p| tree::name_of(p, K::Ident, text) == Some(name));
        if is_param {
            return Some(
                "A kind parameter of this `kind` declaration: each member quantifies over it.",
            );
        }
    }
    if let Some(sig) = path.iter().find(|n| n.kind == K::KindSignature)
        && let Some(forall) = sig.nodes().find(|n| n.kind == K::ForallType)
        && forall
            .child_tokens()
            .any(|t| t.kind == K::Ident && t.text(text) == name)
    {
        return Some(kind_description(&Kind::Var(String::new())));
    }
    None
}

fn decl_params<'a>(
    m: &'a Analyzed,
    decl: &Node,
    text: &str,
) -> Option<(Vec<(String, Kind)>, &'a TypeDef)> {
    let owner = tree::name_of(decl, K::Con, text)?;
    let def = m
        .typing
        .declarations
        .find(Namespace::Type, owner)?
        .definition
        .as_ref()?;
    let mut k = &def.kind;
    let mut params = Vec::new();
    if decl.kind == K::TypeLetDecl {
        for param in decl
            .nodes()
            .filter(|n| n.kind == K::Params)
            .flat_map(Node::nodes)
        {
            let (Kind::Arrow(arg, rest) | Kind::Fun(arg, rest)) = k else {
                break;
            };
            collect_pattern_vars(param, arg, text, &mut params);
            k = rest;
        }
    } else {
        for param in decl.nodes().filter(|n| n.kind == K::TypeParam) {
            let (Kind::Arrow(arg, rest) | Kind::Fun(arg, rest)) = k else {
                break;
            };
            if let Some(p_name) = tree::name_of(param, K::Ident, text) {
                params.push((p_name.to_owned(), (**arg).clone()));
            }
            k = rest;
        }
    }
    Some((params, def))
}

fn collect_pattern_vars(param: &Node, kind: &Kind, text: &str, out: &mut Vec<(String, Kind)>) {
    match param.kind {
        K::VarPat => {
            if let Some(t) = param.child_tokens().find(|t| t.kind == K::Ident) {
                out.push((t.text(text).to_owned(), kind.clone()));
            }
        }
        K::ParenPat => {
            if let Some(inner) = param.nodes().next() {
                collect_pattern_vars(inner, kind, text, out);
            }
        }
        K::TuplePat => {
            if let Kind::Tuple(parts) = kind {
                for (sub, sub_k) in param.nodes().zip(parts) {
                    collect_pattern_vars(sub, sub_k, text, out);
                }
            }
        }
        _ => {}
    }
}

fn forall_info(ty: &Type, name: &str) -> Option<(Kind, Vec<String>)> {
    let mut found = None;
    ty.visit(&mut |ty| {
        if found.is_none()
            && let Type::Forall {
                vars, constraints, ..
            } = ty
            && let Some(var) = vars.iter().find(|v| v.name == name)
        {
            found = Some((var.kind.clone(), constraints_for(constraints, name)));
        }
    });
    found
}

fn constraints_for(constraints: &[Type], name: &str) -> Vec<String> {
    constraints
        .iter()
        .filter(|constraint| constraint.contains(&mut |ty| matches!(ty, Type::Var(v) if v == name)))
        .map(show_type)
        .collect()
}
