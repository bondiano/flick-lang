use std::fmt::{self, Write as _};

use anyhow::{Context, Result, bail};
use wit_parser::{Resolve, Type, TypeDefKind, TypeId};

use crate::{Names, field_name};

pub(crate) struct Types<'a> {
    pub resolve: &'a Resolve,
    pub names: &'a Names,
}

impl Types<'_> {
    /// A named type is already atomic. A type application needs parentheses
    /// only when used as another type constructor's argument.
    pub(crate) fn reference(&self, ty: Type, argument: bool) -> Result<String> {
        Ok(match ty {
            Type::Bool => "Bool".into(),
            Type::U8 => "UInt8".into(),
            Type::U16 => "UInt16".into(),
            // WIT char is a Unicode scalar, represented by its code point.
            Type::U32 | Type::Char => "UInt32".into(),
            Type::U64 => "UInt64".into(),
            Type::S8 => "Int8".into(),
            Type::S16 => "Int16".into(),
            Type::S32 => "Int32".into(),
            Type::S64 => "Int64".into(),
            Type::F32 => "Float32".into(),
            Type::F64 => "Float".into(),
            Type::String => "String".into(),
            Type::ErrorContext => bail!("WIT error-context is outside the synchronous value ABI"),
            Type::Id(id) => {
                if let Some(name) = self.names.ty(id) {
                    return Ok(name.to_owned());
                }
                self.alias(&self.resolve.types[id].kind, argument)?
            }
        })
    }

    fn alias(&self, kind: &TypeDefKind, argument: bool) -> Result<String> {
        let application = match kind {
            TypeDefKind::Type(ty) => return self.reference(*ty, argument),
            kind if is_bytes(self.resolve, kind) => return Ok("Bytes.Bytes".into()),
            TypeDefKind::List(t) => format!("List {}", self.reference(*t, true)?),
            TypeDefKind::Option(t) => format!("Option {}", self.reference(*t, true)?),
            TypeDefKind::Result(r) => {
                let parameter = |ty: Option<Type>| {
                    ty.map_or_else(|| Ok("Unit".into()), |t| self.reference(t, true))
                };
                format!("Result {} {}", parameter(r.err)?, parameter(r.ok)?)
            }
            TypeDefKind::Tuple(tuple) => {
                match tuple.types.as_slice() {
                    [] => return Ok("Unit".into()),
                    [only] => return self.reference(*only, argument),
                    _ => {}
                }
                let items = tuple
                    .types
                    .iter()
                    .map(|t| self.reference(*t, false))
                    .collect::<Result<Vec<_>>>()?;
                return Ok(format!("({})", items.join(", ")));
            }
            _ => bail!("WIT {} is outside the synchronous value ABI", kind.as_str()),
        };
        Ok(if argument {
            format!("({application})")
        } else {
            application
        })
    }

    pub(crate) fn declare(&self, source: &mut String, id: TypeId) -> Result<()> {
        let def = &self.resolve.types[id];
        let name = self
            .names
            .ty(id)
            .context("named declaration without a Flick name")?;
        match &def.kind {
            TypeDefKind::Record(r) => {
                writeln!(source, "type alias {name} = {{")?;
                for field in &r.fields {
                    writeln!(
                        source,
                        "  {} : {}",
                        field_name(&field.name),
                        self.reference(field.ty, false)?
                    )?;
                }
                writeln!(source, "}}")?;
            }
            TypeDefKind::Flags(flags) => {
                writeln!(source, "type alias {name} = {{")?;
                for flag in &flags.flags {
                    writeln!(source, "  {} : Bool", field_name(&flag.name))?;
                }
                writeln!(source, "}}")?;
            }
            TypeDefKind::Variant(v) => {
                let cases = v
                    .cases
                    .iter()
                    .map(|c| {
                        let ctor = self
                            .names
                            .constructor(id, &c.name)
                            .context("missing WIT variant constructor")?;
                        c.ty.map_or_else(
                            || Ok(ctor.to_owned()),
                            |t| Ok(format!("{ctor} {}", self.reference(t, true)?)),
                        )
                    })
                    .collect::<Result<Vec<_>>>()?;
                write_cases(source, name, &cases)?;
            }
            TypeDefKind::Enum(e) => {
                let cases = e
                    .cases
                    .iter()
                    .map(|c| {
                        self.names
                            .constructor(id, &c.name)
                            .context("missing WIT enum constructor")
                    })
                    .collect::<Result<Vec<_>>>()?;
                write_cases(source, name, &cases)?;
            }
            other => writeln!(source, "type alias {name} = {}", self.alias(other, false)?)?,
        }
        Ok(())
    }
}

/// Lists of octets use the packed Flick representation, including aliased octets.
pub fn is_bytes(resolve: &Resolve, kind: &TypeDefKind) -> bool {
    let TypeDefKind::List(mut element) = *kind else {
        return false;
    };
    while let Type::Id(id) = element {
        let TypeDefKind::Type(target) = resolve.types[id].kind else {
            return false;
        };
        element = target;
    }
    element == Type::U8
}

fn write_cases(source: &mut String, name: &str, cases: &[impl AsRef<str>]) -> fmt::Result {
    let labels: Vec<_> = cases.iter().map(AsRef::as_ref).collect();
    let line = format!("type {name} = {}", labels.join(" | "));
    if line.len() <= super::SOURCE_WIDTH {
        writeln!(source, "{line}")
    } else {
        writeln!(source, "type {name} =")?;
        for case in labels {
            writeln!(source, "  | {case}")?;
        }
        Ok(())
    }
}
