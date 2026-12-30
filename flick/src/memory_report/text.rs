//! The report as a person reads it.

use std::fmt::{self, Display, Formatter};

use super::{Allocations, Basis, Figure, Program, Quantity, Region, Report, Stage};

impl Display for Report {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let Self { target, build, .. } = self;
        write!(f, "Memory of the {build} build for `{target}`")?;
        if let Some(profile) = &self.profile {
            write!(f, ", profile {}", &profile[..12])?;
        }
        if let Some(firmware) = &self.firmware {
            write!(f, ", firmware {firmware}")?;
        }
        for it in &self.runtime {
            write!(f, ", {} {}", it.package, it.version)?;
        }
        writeln!(f)?;
        self.programs.iter().try_for_each(|program| program.fmt(f))
    }
}

impl Display for Program {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        writeln!(f)?;
        if let Some(module) = &self.module {
            write!(f, "{module}: ")?;
        }
        match &self.artifact {
            Some(built) => writeln!(
                f,
                "{}, {}, {} bytes, sha256 {}",
                built.path,
                built.stage.name(),
                built.bytes,
                &built.sha256[..12]
            )?,
            None => writeln!(f, "no single file")?,
        }
        if let Some(toolchain) = self.artifact.as_ref().and_then(|it| it.toolchain.as_ref()) {
            writeln!(f, "  Built by {toolchain}")?;
        }
        for (of, title) in [
            (Quantity::File, "In the files"),
            (Quantity::GuestMemory, "In the memory the program sees"),
            (Quantity::TargetMemory, "In the memory of the target"),
        ] {
            let figures: Vec<_> = self.figures.iter().filter(|it| it.of == of).collect();
            if !figures.is_empty() {
                writeln!(f, "  {title}")?;
                figures.into_iter().try_for_each(|figure| figure.fmt(f))?;
            }
        }
        writeln!(f, "  On the heap")?;
        let Allocations {
            count,
            basis,
            source,
            made,
        } = &self.allocations;
        line(f, "allocations", *count, *basis, source)?;
        for (kind, count) in made {
            line(
                f,
                kind,
                Some(*count),
                Basis::Measured,
                "made by the runtime",
            )?;
        }
        self.regions.iter().try_for_each(|region| region.fmt(f))
    }
}

impl Display for Figure {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        line(f, &self.name, self.bytes, self.basis, &self.source)
    }
}

fn line(
    f: &mut Formatter<'_>,
    name: &str,
    number: Option<u64>,
    basis: Basis,
    source: &str,
) -> fmt::Result {
    let number = number.map_or_else(|| "?".into(), |n| n.to_string());
    let basis = match basis {
        Basis::Exact => "",
        Basis::Limit => "limit: ",
        Basis::Measured => "measured: ",
        Basis::Unknown => "unknown: ",
    };
    writeln!(f, "    {name:<28}{number:>12}  {basis}{source}")
}

impl Display for Region {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let fit = &self.fit;
        writeln!(f, "  Region `{}`, {} bytes", fit.region, fit.capacity)?;
        let mut line = |name: &str, bytes: &str, note: &str| {
            writeln!(
                f,
                "{}",
                format!("    {name:<28}{bytes:>12}  {note}").trim_end()
            )
        };
        for entry in &fit.entries {
            let note = if entry.only_at_start {
                "given back before the program runs"
            } else {
                ""
            };
            line(&entry.name, &entry.bytes.to_string(), note)?;
        }
        if fit.padding > 0 {
            line("padding", &fit.padding.to_string(), "")?;
        }
        for it in &fit.unknown {
            line(it.name(), "?", "no limit and no known size")?;
        }
        match (fit.missing(), self.unassigned) {
            (Some(bytes), _) => line("missing", &bytes.to_string(), "does not fit"),
            (None, Some(bytes)) => line("unassigned", &bytes.to_string(), ""),
            (None, None) => line("unassigned", "?", "a size above is unknown"),
        }
    }
}

impl Stage {
    const fn name(self) -> &'static str {
        match self {
            Self::GeneratedSource => "generated source",
            Self::WebAssembly => "WebAssembly",
            Self::VmImage => "VM image",
            #[cfg(feature = "vm")]
            Self::PackedImage => "executable with a VM image",
            Self::LinkedBinary => "linked executable",
        }
    }
}
