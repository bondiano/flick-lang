//! Whether the modules of a project keep to what its environment has, told of
//! each one alone. A check of a project that does needs the code of none.

use super::Checking;
use super::facts::{ENVIRONMENT, MODE, Setting, Shape, Source, WORLD};
use super::order::imports;
use super::queries::{Exported, Lowering, Read};
use crate::project::target_preflight::{Missing, ModuleUses};
use crate::project::{Host, Project};
use crate::query::{Engine, Fingerprint, Kind, Providers, Query, Stopped};

pub(super) fn with_all<'a>(others: Providers<Checking<'a>>) -> Providers<Checking<'a>> {
    (others.with::<Uses>().with::<Clear>())
        .with::<SavedCode>()
        .with::<SavedClear>()
}

/// What the module at a path uses, and whether it has names for its host;
/// none for one that was not lowered.
pub(super) struct Uses;

impl<'a> Query<Checking<'a>> for Uses {
    type Value = Option<(ModuleUses, bool)>;
    const NAME: &'static str = "uses";
    const VERSION: u32 = 1;

    fn run(reads: &Read<'_, 'a>, path: &str) -> Result<Self::Value, Stopped> {
        let body = reads.get::<Lowering>(path)?;
        let ir = body.ir.get().filter(|_| body.refused.is_empty());
        Ok(ir.map(|ir| (ir.uses().clone(), !ir.exports().host.is_empty())))
    }

    fn fingerprint(value: &Self::Value) -> Option<Fingerprint> {
        let bytes = serde_json::to_vec(value).expect("names as JSON");
        Some(Fingerprint::of(&bytes))
    }
}

/// Whether the module at a path, without the others, leads to nothing that
/// its environment lacks.
pub(super) struct Clear;

impl<'a> Query<Checking<'a>> for Clear {
    type Value = bool;
    const NAME: &'static str = "clear";
    const VERSION: u32 = 1;
    const INLINE: bool = true;

    fn run(reads: &Read<'_, 'a>, path: &str) -> Result<bool, Stopped> {
        let checking = reads.context;
        let loaded = checking.at(path);
        for label in [ENVIRONMENT, WORLD, MODE] {
            reads.fingerprint::<Setting>(label)?;
        }
        let uses = reads.get::<Uses>(path)?;
        let exported = reads.get::<Exported>(&loaded.name)?;
        // names for a host have to differ among all modules
        let (Some((uses, false)), Some(interface)) = (&*uses, &*exported) else {
            return Ok(false);
        };
        let missing = checking.missing();
        let text = if missing.has_facades() {
            reads.fingerprint::<Source>(path)?;
            reads.fingerprint::<Shape>(path)?;
            checking.text_of(loaded)
        } else {
            ""
        };
        let names = imports(loaded).map(|import| import.module.as_str());
        Ok(!missing.concerns(interface.outline(), uses, text, names))
    }

    fn fingerprint(value: &bool) -> Option<Fingerprint> {
        Some(Fingerprint::of(&[u8::from(*value)]))
    }

    fn encode(value: &bool) -> Option<Vec<u8>> {
        Some(vec![u8::from(*value)])
    }

    fn decode(_: &Checking<'a>, _: &str, bytes: Vec<u8>) -> Option<bool> {
        Some(bytes == [1])
    }
}

/// The key of the package of a saved module: all that its code follows from.
pub(super) struct SavedCode;

impl<'a> Query<Checking<'a>> for SavedCode {
    type Value = String;
    const NAME: &'static str = "saved-code";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;
    const INLINE: bool = true;

    fn run(reads: &Read<'_, 'a>, name: &str) -> Result<String, Stopped> {
        let precompiled = reads.context.precompiled;
        let package = precompiled.package_of(name);
        let key = package.and_then(|package| precompiled.packages.get(package));
        Ok(key.map(|(key, _)| key.clone()).unwrap_or_default())
    }

    fn fingerprint(key: &String) -> Option<Fingerprint> {
        Some(Fingerprint::of(key.as_bytes()))
    }
}

/// The same as [`Clear`] of the saved module of a package.
pub(super) struct SavedClear;

impl<'a> Query<Checking<'a>> for SavedClear {
    type Value = bool;
    const NAME: &'static str = "saved-clear";
    const VERSION: u32 = 1;
    const INLINE: bool = true;

    fn run(reads: &Read<'_, 'a>, name: &str) -> Result<bool, Stopped> {
        let checking = reads.context;
        for label in [ENVIRONMENT, WORLD, MODE] {
            reads.fingerprint::<Setting>(label)?;
        }
        reads.fingerprint::<SavedCode>(name)?;
        let Some((_, module)) = checking.precompiled.saved.get(name) else {
            return Ok(false);
        };
        let missing = checking.missing();
        let Some(text) =
            (module.source_text.as_deref()).or_else(|| (!missing.has_facades()).then_some(""))
        else {
            return Ok(false);
        };
        let names = module.imports.iter().map(String::as_str);
        let uses = ModuleUses::of(&module.ir);
        Ok(!missing.concerns(&module.interface, &uses, text, names))
    }

    fn fingerprint(value: &bool) -> Option<Fingerprint> {
        Clear::fingerprint(value)
    }

    fn encode(value: &bool) -> Option<Vec<u8>> {
        Clear::encode(value)
    }

    fn decode(checking: &Checking<'a>, name: &str, bytes: Vec<u8>) -> Option<bool> {
        Clear::decode(checking, name, bytes)
    }
}

impl<'a> Checking<'a> {
    fn missing(&self) -> &Missing {
        let environment = self.env_ctx.resolved.as_ref().expect("an environment");
        (self.known.missing).get_or_init(|| Missing::of(environment, self.stages_by_class))
    }

    /// Whether the run may ask of each module alone if it is [`Clear`]: for a
    /// project without an entry that a runner starts or a service to handle,
    /// whose packages are saved and clear themselves.
    /// shortcut: one module with a name for the host is enough to read the
    /// code of all; worth more when checks of libraries are too slow.
    pub(super) fn may_be_clear(&self, engine: &Engine<'_, Self>, host: &dyn Host) -> bool {
        let meets = |when: &String| {
            let environment = self.env_ctx.resolved.as_ref();
            environment.is_some_and(|environment| environment.matches(when))
        };
        let plain = |project: &Project| {
            (project.config.entries.iter()).all(|entry| entry.runner.is_none() && !entry.client)
        };
        (self.env_ctx.resolved.as_ref()).is_some_and(|environment| {
            !environment.explicit_environment && !host.checks_programs(&environment.backend_id)
        }) && self.project.is_some_and(plain)
            && self.package_when.values().all(meets)
            && self
                .own_package_when
                .is_none_or(|when| meets(&when.to_owned()))
            && !(self.modules.iter()).any(|m| self.precompiled.saves(&m.root))
            && (self.precompiled.used.iter()).all(|name| {
                (engine.ask(self, self.stop).get::<SavedClear>(name)).is_ok_and(|clear| *clear)
            })
    }
}
