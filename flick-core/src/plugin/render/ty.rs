//! Generated type expressions as text: parenthesized compounds, effectful
//! arrows (`a ->{s; e} b`), closed/open rows (`{A, B | r}` / `{r}`), and
//! capture qualifiers (`T^c`).

use flick_plugin::{HoleKind, Kind, NodeId, Ty};

use super::super::source::signed;
use super::{MAX_DEPTH, MAX_TEXT, Names, Printer, Role};

impl Printer<'_> {
    pub(super) fn ty(&mut self, ty: &Ty, depth: u32) -> Result<(), String> {
        let d = depth + 1;
        match ty {
            Ty::Name(name) => self.name(name, Names::Type)?,
            Ty::Apply {
                function,
                arguments,
            } => self.apply(*function, arguments, Role::Ty, d)?,
            Ty::Record(fields) => self.record(fields, " : ", Role::Ty, d)?,
            Ty::Function {
                input,
                output,
                services,
                errors,
            } => {
                self.push("(");
                self.node(*input, Role::Ty, d)?;
                match (services, errors) {
                    (None, None) => self.push(" -> "),
                    (Some(s), None) => {
                        self.push(" ->{");
                        self.effect_row(*s, d)?;
                        self.push("} ");
                    }
                    (None, Some(e)) => {
                        self.push(" ->{; ");
                        self.effect_row(*e, d)?;
                        self.push("} ");
                    }
                    (Some(s), Some(e)) => {
                        self.push(" ->{");
                        self.effect_row(*s, d)?;
                        self.push("; ");
                        self.effect_row(*e, d)?;
                        self.push("} ");
                    }
                }
                self.node(*output, Role::Ty, d)?;
                self.push(")");
            }
            Ty::Text(text) => self.string(text),
            Ty::Wildcard => self.push("_"),
            Ty::Hole(span) => self.hole(HoleKind::Ty, *span, "Hole")?,
            Ty::Signed(span) => {
                if span.start >= span.end {
                    return Err("an empty hole".into());
                }
                self.placeholder(signed(*span), "Hole");
            }
            Ty::Tuple(items) => {
                if items.len() < 2 {
                    return Err("a tuple of fewer than two items".into());
                }
                self.sequence("(", items, ")", Role::Ty, d)?;
            }
            Ty::Forall { vars, body } => {
                if vars.is_empty() {
                    return Err("a `forall` of no variables".into());
                }
                self.push("(forall");
                for v in vars {
                    self.push(" ");
                    self.name(v, Names::Label)?;
                }
                self.push(". ");
                self.node(*body, Role::Ty, d)?;
                self.push(")");
            }
            Ty::Row { items, tail } => {
                self.push("{");
                self.row_items(items, *tail, d)?;
                self.push("}");
            }
            Ty::Captured { ty, capture } => {
                self.push("(");
                self.node(*ty, Role::Ty, d)?;
                self.push("^");
                let needs_parens = match self.arena.nodes.get(*capture as usize).map(|n| &n.kind) {
                    Some(Kind::Ty(Ty::Name(name))) => !Names::Label.accept(name),
                    Some(Kind::Ty(Ty::Wildcard | Ty::Text(_))) => true,
                    Some(Kind::Ty(Ty::Apply { arguments, .. })) if arguments.is_empty() => true,
                    _ => false,
                };
                if needs_parens {
                    self.around("(", *capture, Role::Ty, ")", d)?;
                } else {
                    self.node(*capture, Role::Ty, d)?;
                }
                self.push(")");
            }
        }
        Ok(())
    }

    /// One side of an effect annotation (`->{services; errors}`): a [`Ty::Row`]
    /// renders its items and optional tail without outer braces; any other type
    /// prints directly as a single row item or row variable.
    fn effect_row(&mut self, id: NodeId, depth: u32) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(format!("nested deeper than {MAX_DEPTH}"));
        }
        let node = self
            .arena
            .nodes
            .get(id as usize)
            .ok_or_else(|| format!("no node {id}"))?;
        if node.kind.children().iter().any(|&child| child >= id) {
            return Err(format!("node {id} refers to a node after it"));
        }
        self.within(node.origin, "the origin of a node")?;
        let start = self.offset();
        match &node.kind {
            Kind::Ty(Ty::Row { items, tail }) => self.row_items(items, *tail, depth + 1)?,
            Kind::Ty(ty) => self.ty(ty, depth)?,
            _ => return Err(format!("node {id} is not a {:?}", Role::Ty)),
        }
        if self.text.len() > MAX_TEXT {
            return Err(format!("longer than {MAX_TEXT} bytes"));
        }
        self.origins.push(((start, self.offset()), node.origin));
        Ok(())
    }

    fn row_items(&mut self, items: &[NodeId], tail: Option<NodeId>, d: u32) -> Result<(), String> {
        for (i, &item) in items.iter().enumerate() {
            if i > 0 {
                self.push(", ");
            }
            self.node(item, Role::Ty, d)?;
        }
        if let Some(tail) = tail {
            if !items.is_empty() {
                self.push(" | ");
            }
            self.node(tail, Role::Ty, d)?;
        }
        Ok(())
    }
}
