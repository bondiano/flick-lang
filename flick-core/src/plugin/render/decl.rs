//! Generated declarations as text: each on a line of its own at column 1,
//! the members of an `instance` one level in, every expression and type in
//! them on one line as the rest of generated code is.

use std::mem;

use flick_plugin::{Case, Decl, Fundep, Hole, HoleKind, Kind, NodeId, OpModifier, Operation, Span};

use super::{Names, Printer, Role};
use crate::syntax::heads::{CHECKED_BY, INVARIANT_OF};

impl Printer<'_> {
    pub(super) fn decl(&mut self, decl: &Decl, depth: u32) -> Result<(), String> {
        let d = depth + 1;
        match decl {
            // a group of none declares nothing, as a migration that only alters a table
            Decl::Group(decls) => {
                for (i, &id) in decls.iter().enumerate() {
                    if i > 0 {
                        self.push("\n");
                    }
                    self.node(id, Role::Decl, d)?;
                }
            }
            Decl::Let {
                name,
                params,
                ty,
                body,
                rec,
            } => self.let_decl(name, params, *ty, *body, *rec, d)?,
            Decl::Signature { name, ty } => {
                self.value(name)?;
                self.push(" : ");
                self.node(*ty, Role::Ty, d)?;
            }
            Decl::Alias { name, params, ty } => {
                self.push("type alias ");
                self.type_head(name, params)?;
                self.push(" = ");
                self.node(*ty, Role::Ty, d)?;
            }
            Decl::Adt {
                name,
                params,
                cases,
                deriving,
                unboxed,
            } => {
                if *unboxed {
                    self.push("unboxed ");
                }
                self.adt(name, params, cases, deriving, d)?;
            }
            Decl::Instance {
                context,
                head,
                members,
            } => self.instance(context, *head, members, d)?,
            Decl::Hole(span) => self.decl_hole(*span)?,
            Decl::Doc { text, decl } => self.doc_decl(text, *decl, d)?,
            // an attribute only generated code writes, before the function
            Decl::Checked { by, decl } => {
                self.push(CHECKED_BY);
                self.push(" ");
                self.value(by)?;
                self.push("\n");
                self.node(*decl, Role::Decl, d)?;
            }
            // an attribute only generated code writes, before the type
            Decl::Invariant {
                check,
                value,
                prove,
                decl,
            } => self.invariant_decl(check, value, prove, *decl, d)?,
            Decl::Service {
                name,
                params,
                operations,
                effect,
            } => self.service(name, params, operations, *effect, d)?,
            Decl::Error {
                name,
                params,
                fields,
                deriving,
            } => self.error_decl(name, params, fields, deriving, d)?,
            Decl::Class {
                context,
                name,
                params,
                fundeps,
                members,
            } => self.class_decl(context, name, params, fundeps, members, d)?,
        }
        Ok(())
    }

    fn let_decl(
        &mut self,
        name: &str,
        params: &[NodeId],
        ty: Option<NodeId>,
        body: NodeId,
        rec: bool,
        d: u32,
    ) -> Result<(), String> {
        self.push(if rec { "let rec " } else { "let " });
        self.value(name)?;
        for &p in params {
            self.push(" ");
            self.node(p, Role::Pat, d)?;
        }
        if let Some(ty) = ty {
            self.push(" : ");
            self.node(ty, Role::Ty, d)?;
        }
        self.push(" = ");
        self.node(body, Role::Body, d)
    }

    fn doc_decl(&mut self, text: &str, decl: NodeId, d: u32) -> Result<(), String> {
        for line in text.lines() {
            if line.contains(['\r', '\u{2028}', '\u{2029}']) {
                return Err("a line of documentation that does not end where it is".into());
            }
            self.push("/// ");
            self.push(line);
            self.push("\n");
        }
        self.node(decl, Role::Decl, d)
    }

    fn invariant_decl(
        &mut self,
        check: &str,
        value: &str,
        prove: &str,
        decl: NodeId,
        d: u32,
    ) -> Result<(), String> {
        self.push(INVARIANT_OF);
        for member in [check, value, prove] {
            if !is_member(member) {
                return Err(format!("`{member}` is no member of a type"));
            }
            self.push(" ");
            self.push(member);
        }
        self.push("\n");
        self.node(decl, Role::Decl, d)
    }

    /// `type Name params = A fields | … deriving C, …`; the checker says
    /// what an `unboxed` one may be.
    fn adt(
        &mut self,
        name: &str,
        params: &[String],
        cases: &[Case],
        deriving: &[String],
        d: u32,
    ) -> Result<(), String> {
        if cases.is_empty() {
            return Err(format!("the type `{name}` has no constructor"));
        }
        self.push("type ");
        self.type_head(name, params)?;
        self.push(" =");
        for (i, case) in cases.iter().enumerate() {
            self.push(if i == 0 { " " } else { " | " });
            self.declared(&case.name, Names::Constructor)?;
            for &field in &case.fields {
                self.push(" ");
                self.node(field, Role::Ty, d)?;
            }
        }
        for (i, class) in deriving.iter().enumerate() {
            self.push(if i == 0 { " deriving " } else { ", " });
            self.name(class, Names::Type)?;
        }
        Ok(())
    }

    /// `instance context => head =` and its members, one level in.
    fn instance(
        &mut self,
        context: &[NodeId],
        head: NodeId,
        members: &[NodeId],
        d: u32,
    ) -> Result<(), String> {
        self.push("instance ");
        self.context(context, d)?;
        self.node(head, Role::Ty, d)?;
        self.members(members, "an instance", d)
    }

    /// `service Name params = …` (or `effect Name params = …`).
    fn service(
        &mut self,
        name: &str,
        params: &[String],
        operations: &[Operation],
        effect: bool,
        d: u32,
    ) -> Result<(), String> {
        self.push(if effect { "effect " } else { "service " });
        self.type_head(name, params)?;
        if operations.is_empty() {
            return Ok(());
        }
        self.push(" =");
        for op in operations {
            self.push("\n  ");
            if let Some(modifier) = op.modifier {
                self.push(match modifier {
                    OpModifier::Tail => "tail ",
                    OpModifier::Abort => "abort ",
                    OpModifier::Control => "control ",
                });
            }
            self.name(&op.name, Names::Label)?;
            self.push(" : ");
            let outer = mem::replace(&mut self.indent, 2);
            self.node(op.ty, Role::Ty, d)?;
            self.indent = outer;
        }
        Ok(())
    }

    /// `type error Name params [= Name fields…] [deriving C, …]`.
    fn error_decl(
        &mut self,
        name: &str,
        params: &[String],
        fields: &[NodeId],
        deriving: &[String],
        d: u32,
    ) -> Result<(), String> {
        self.push("type error ");
        self.type_head(name, params)?;
        if !fields.is_empty() {
            self.push(" = ");
            self.declared(name, Names::Constructor)?;
            for &field in fields {
                self.push(" ");
                self.node(field, Role::Ty, d)?;
            }
        }
        for (i, class) in deriving.iter().enumerate() {
            self.push(if i == 0 { " deriving " } else { ", " });
            self.name(class, Names::Type)?;
        }
        Ok(())
    }

    /// `class [context =>] Name params [| fundeps] [= members]`.
    fn class_decl(
        &mut self,
        context: &[NodeId],
        name: &str,
        params: &[String],
        fundeps: &[Fundep],
        members: &[NodeId],
        d: u32,
    ) -> Result<(), String> {
        self.push("class ");
        self.context(context, d)?;
        self.type_head(name, params)?;
        for (i, fd) in fundeps.iter().enumerate() {
            if fd.to.is_empty() {
                return Err("a functional dependency without target parameters".into());
            }
            self.push(if i == 0 { " | " } else { ", " });
            for (j, p) in fd.from.iter().enumerate() {
                if j > 0 {
                    self.push(" ");
                }
                self.name(p, Names::Label)?;
            }
            if !fd.from.is_empty() {
                self.push(" ");
            }
            self.push("->");
            for p in &fd.to {
                self.push(" ");
                self.name(p, Names::Label)?;
            }
        }
        self.members(members, "a class", d)
    }

    /// Optional constraint prefix `C => ` or `(C1, C2) => `.
    fn context(&mut self, context: &[NodeId], d: u32) -> Result<(), String> {
        match context {
            [] => {}
            [one] => {
                self.node(*one, Role::Ty, d)?;
                self.push(" => ");
            }
            several => {
                self.push("(");
                for (i, &c) in several.iter().enumerate() {
                    if i > 0 {
                        self.push(", ");
                    }
                    self.node(c, Role::Ty, d)?;
                }
                self.push(") => ");
            }
        }
        Ok(())
    }

    /// ` =` followed by indented `let` or signature members of a class or instance.
    fn members(&mut self, members: &[NodeId], owner: &str, d: u32) -> Result<(), String> {
        if members.is_empty() {
            return Ok(());
        }
        self.push(" =");
        for &member in members {
            let method = matches!(
                self.arena.nodes.get(member as usize).map(|n| &n.kind),
                Some(Kind::Decl(Decl::Let { .. } | Decl::Signature { .. }))
            );
            if !method {
                return Err(format!(
                    "member {member} of {owner} is no `let` or signature"
                ));
            }
            self.push("\n  ");
            let outer = mem::replace(&mut self.indent, 2);
            self.node(member, Role::Decl, d)?;
            self.indent = outer;
        }
        Ok(())
    }

    /// `Name a b`: a name declared here, unqualified, and its parameters.
    fn type_head(&mut self, name: &str, params: &[String]) -> Result<(), String> {
        self.declared(name, Names::Constructor)?;
        for p in params {
            self.push(" ");
            self.name(p, Names::Label)?;
        }
        Ok(())
    }

    /// The value a `let` or a signature declares: a name, or `Owner.member`,
    /// a companion of the type `Owner`, which only generated code writes as
    /// `Owner$member`.
    fn value(&mut self, name: &str) -> Result<(), String> {
        match name.split_once('.') {
            Some((owner, member)) => {
                self.declared(owner, Names::Constructor)?;
                // a member may spell a keyword, as `schema`: `Owner$member` is one name
                if !is_member(member) {
                    return Err(format!("`{member}` is not a lowercase name"));
                }
                self.push("$");
                self.push(member);
                Ok(())
            }
            None => self.name(name, Names::Label),
        }
    }

    /// A name a declaration declares: of `names`, without a module.
    fn declared(&mut self, name: &str, names: Names) -> Result<(), String> {
        if name.contains('.') {
            return Err(format!("`{name}` is declared here, so it has no module"));
        }
        self.name(name, names)
    }

    /// The placeholder of the user's declaration: a `let` of its own, which
    /// the splice replaces by the declaration at `span`.
    fn decl_hole(&mut self, span: Span) -> Result<(), String> {
        self.within(span, "a hole")?;
        if span.start == span.end {
            return Err("an empty hole".into());
        }
        let at = self.offset();
        self.holes.push((
            at,
            Hole {
                kind: HoleKind::Decl,
                span,
            },
        ));
        self.push(DECL_PLACEHOLDER);
        Ok(())
    }
}

/// The text a hole of a declaration stands as until the splice.
pub const DECL_PLACEHOLDER: &str = "let hole = ()";

/// Whether `member` is a lowercase name, as a companion's member is.
fn is_member(member: &str) -> bool {
    member.starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        && member
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
}
