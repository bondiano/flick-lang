//! The check of a module as queries: what each finds is kept with what it
//! read, so a later run checks only the modules whose reads are others.

use std::cell::{Cell, RefCell};
use std::sync::{Arc, Mutex, PoisonError};

use super::super::shared::Shared;
#[cfg(test)]
use super::Shown;
#[cfg(feature = "native-project")]
use super::clear;
use super::facts::{
    CONFIG, File, Foreign, Item, Lemmas, MODE, Outside, Owned, PACKAGE, PLUGINS, SEP, Setting,
    Shape, Site, Source, Untold, WORLD, alike, exported_digest,
};
use super::look::{Look, Owner};
use super::order::{Before, imports};
#[cfg(feature = "native-project")]
use super::stored;
use super::world::World;
use super::{
    Checking, Diagnostic, FileId, Interface, Loaded, Output, Root, Severity, ir, private_view,
};
use crate::project::{KeptInterface, ModuleIr};
use crate::query::{Fingerprint, Providers, Query, Reads, Stopped};
#[cfg(test)]
use crate::types::named::pruned;
use crate::types::named::{Parts, Words};

pub(super) type Read<'r, 'a> = Reads<'r, Checking<'a>>;

/// The queries that say whether a run checked and lowered a module.
pub(super) const CHECKED: &str = <Module as Query<Checking<'static>>>::NAME;
pub(super) const LOWERED: &str = <Lowering as Query<Checking<'static>>>::NAME;

/// Whether the keys of `query` are paths of modules.
pub(super) fn by_path(query: &str) -> bool {
    matches!(
        query,
        "source"
            | "file"
            | "shape"
            | "words"
            | "world"
            | "module"
            | "said"
            | "lowered"
            | "uses"
            | "clear"
    )
}

pub(super) fn providers<'a>() -> Providers<Checking<'a>> {
    let all = (Providers::new()
        .with::<Source>()
        .with::<File>()
        .with::<Shape>())
    .with::<Setting>()
    .with::<Foreign>()
    .with::<Owned>()
    .with::<Site>()
    .with::<Before>()
    .with::<Outside>()
    .with::<Item>()
    .with::<Lemmas>()
    .with::<Untold>()
    .with::<Module>()
    .with::<Said>()
    .with::<Exported>()
    .with::<Private>()
    .with::<Lowering>();
    #[cfg(feature = "native-project")]
    let all = clear::with_all(all);
    if BY_NAME {
        (all.with::<Names>().with::<Values>().with::<Named>()).with::<World>()
    } else {
        all
    }
}

/// Whether modules read the values of others by name: not on a web page,
/// whose projects are small, for the size of the code.
pub(super) const BY_NAME: bool = cfg!(feature = "native-project");

/// The check of the module at a path. What others read of it are queries of
/// their own, so its answer only says whether it was checked again.
pub(super) struct Module;

impl<'a> Query<Checking<'a>> for Module {
    type Value = Output;
    const NAME: &'static str = "module";
    const VERSION: u32 = 1;

    fn run(reads: &Read<'_, 'a>, path: &str) -> Result<Output, Stopped> {
        checked(reads, path)
    }

    fn fingerprint(_: &Output) -> Option<Fingerprint> {
        None
    }
}

/// Checks the module at `path`, reading what is around it through `reads`.
fn checked(reads: &Read<'_, '_>, path: &str) -> Result<Output, Stopped> {
    let checking = reads.context;
    let loaded = checking.at(path);
    reads.fingerprint::<Source>(path)?;
    if !checking.stores() {
        reads.fingerprint::<File>(path)?;
    }
    for label in [CONFIG, MODE, PLUGINS] {
        reads.fingerprint::<Setting>(label)?;
    }
    let by_name = BY_NAME && checking.takes_by_name(loaded);
    if by_name {
        reads.fingerprint::<World>(path)?;
    } else {
        reads.fingerprint::<Setting>(WORLD)?;
    }
    reads.fingerprint::<Foreign>(&checking.condition(loaded))?;
    reads.fingerprint::<Shape>(path)?;
    if checking.untold(loaded) {
        reads.fingerprint::<Untold>("")?;
    }
    let look = Tracked {
        reads,
        path,
        loaded,
        by_name,
        named: RefCell::default(),
        stopped: Cell::new(None),
    };
    reads.run_to_end();
    #[cfg(test)]
    checking.stop_at(loaded);
    let output = checking.module(loaded, &look);
    if let Some(stopped) = look.stopped.take() {
        return Err(stopped);
    }
    // what is wrong with a name may be said with all the others in mind
    if (output.diagnostics.iter()).any(|d| d.severity == Severity::Error) {
        for name in look.named.take() {
            reads.fingerprint::<Exported>(&name)?;
        }
        if by_name {
            reads.fingerprint::<Setting>(WORLD)?;
        }
    }
    Ok(output)
}

/// The answers of the graph, each of which it records as a read of the
/// module that asks.
struct Tracked<'r, 'a> {
    reads: &'r Read<'r, 'a>,
    path: &'r str,
    loaded: &'r Loaded,
    /// It takes of other modules only the values its text names.
    by_name: bool,
    /// The modules it did so of.
    named: RefCell<Vec<String>>,
    /// The first request that got no answer, after which the check only
    /// runs to its end.
    stopped: Cell<Option<Stopped>>,
}

impl Tracked<'_, '_> {
    fn or_stop<T>(&self, answer: Result<T, Stopped>) -> Option<T> {
        match answer {
            Ok(answer) => Some(answer),
            Err(stopped) => {
                self.stopped
                    .set(Some(self.stopped.take().unwrap_or(stopped)));
                None
            }
        }
    }

    /// Whether the module `name` is checked by now. For an import, the
    /// [`Shape`] of the module already says so.
    fn is_before(&self, name: &str) -> Result<bool, Stopped> {
        if !imports(self.loaded).any(|import| import.module == name) {
            let key = format!("{name}{SEP}{}", self.path);
            self.reads.fingerprint::<Before>(&key)?;
        }
        Ok(self.reads.context.is_before(name, self.path))
    }

    fn interface(&self, name: &str) -> Result<Option<Shared>, Stopped> {
        if !self.is_before(name)? {
            return Ok(None);
        }
        #[cfg(test)]
        if self
            .reads
            .context
            .cache
            .is_some_and(|cache| cache.shown == Shown::Unrecorded)
        {
            return Ok((*self.reads.peek::<Exported>(name)?).clone());
        }
        let interface = (*self.reads.peek::<Exported>(name)?).clone();
        let parts = BY_NAME
            && self.by_name
            && matches!(interface, Some(Shared::Counted(_)))
            && self.reads.peek::<Values>(name)?.is_some();
        if parts {
            let key = format!("{}{SEP}{name}", self.path);
            self.reads.fingerprint::<Named>(&key)?;
            self.named.borrow_mut().push(name.to_owned());
        } else {
            self.reads.fingerprint::<Exported>(name)?;
        }
        Ok(interface)
    }
}

impl Look for Tracked<'_, '_> {
    fn exported(&self, name: &str) -> Option<Shared> {
        let interface = self.or_stop(self.interface(name)).flatten()?;
        let placed = self.reads.context.placed_export(name, interface, &|owner| {
            let owner = self.reads.peek::<Exported>(owner);
            self.or_stop(owner)
                .and_then(|interface| (*interface).clone())
        });
        #[cfg(test)]
        if self
            .reads
            .context
            .cache
            .is_some_and(|cache| cache.shown == Shown::Named)
            && (self.named.borrow().iter().any(|named| named == name)
                || (self.by_name && matches!(placed, Shared::BuiltIn(_))))
        {
            let words = self.or_stop(self.reads.peek::<Names>(self.path))?;
            return Some(pruned(&placed, &words).into());
        }
        Some(placed)
    }

    fn private(&self, name: &str) -> Option<Shared> {
        if !self.or_stop(self.is_before(name))? {
            return None;
        }
        let view = self.or_stop(self.reads.get::<Private>(name))?;
        view.as_ref()
            .clone()
            .map(|view| Shared::Counted(view.into()))
    }

    fn owner(&self, name: &str) -> Option<Owner> {
        (*self.or_stop(self.reads.get::<Owned>(name))?).clone()
    }

    fn loaded(&self, name: &str) -> Option<usize> {
        let path = self.or_stop(self.reads.get::<Site>(name))?;
        Some(self.reads.context.known.by_path[path.as_ref().as_ref()?])
    }

    fn source(&self, name: &str) -> Option<usize> {
        let path = self.or_stop(self.reads.get::<Site>(name))?;
        let path = path.as_ref().as_ref()?;
        self.or_stop(self.reads.fingerprint::<Source>(path))?;
        self.or_stop(self.reads.fingerprint::<File>(path))?;
        Some(self.reads.context.known.by_path[path])
    }

    fn proof_item(&self, kind: ir::ProofLookup, module: &str, name: &str) {
        let kind = match kind {
            ir::ProofLookup::Value => "value",
            ir::ProofLookup::Instance => "instance",
        };
        let key = format!("{kind}{SEP}{module}{SEP}{name}");
        self.or_stop(self.reads.fingerprint::<Item>(&key));
    }

    fn proof_module(&self, name: &str) {
        self.or_stop(self.reads.fingerprint::<Lemmas>(name));
    }

    fn untracked(&self) {
        self.or_stop(self.reads.fingerprint::<Untold>(""));
    }
}

/// What a check reported of its module, apart from why it was not lowered.
pub(super) struct Said;

pub(super) struct Report {
    pub(super) diagnostics: Vec<Diagnostic>,
    /// The file of the module, when another process may take the report.
    #[cfg_attr(not(feature = "native-project"), expect(dead_code))]
    kept: Option<FileId>,
}

impl<'a> Query<Checking<'a>> for Said {
    type Value = Report;
    const NAME: &'static str = "said";
    const VERSION: u32 = 1;
    const INLINE: bool = true;

    fn run(reads: &Read<'_, 'a>, path: &str) -> Result<Report, Stopped> {
        let output = reads.get::<Module>(path)?;
        let diagnostics = output.diagnostics.clone();
        let fails = diagnostics.iter().any(|d| d.severity == Severity::Error);
        Ok(Report {
            diagnostics,
            kept: (!fails && output.refused.is_empty()).then(|| reads.context.at(path).file),
        })
    }

    fn fingerprint(_: &Report) -> Option<Fingerprint> {
        None
    }

    #[cfg(feature = "native-project")]
    fn encode(value: &Report) -> Option<Vec<u8>> {
        stored::encode_warnings(value.kept?, &value.diagnostics)
    }

    #[cfg(feature = "native-project")]
    fn decode(checking: &Checking<'a>, path: &str, bytes: Vec<u8>) -> Option<Report> {
        let file = checking.at(path).file;
        Some(Report {
            diagnostics: stored::decode_warnings(file, &bytes)?,
            kept: Some(file),
        })
    }
}

/// What importers see of a module, by its name.
pub(super) struct Exported;

impl<'a> Query<Checking<'a>> for Exported {
    type Value = Option<Shared>;
    const NAME: &'static str = "exported";
    const VERSION: u32 = 1;
    const COMPARED: bool = true;

    fn run(reads: &Read<'_, 'a>, name: &str) -> Result<Option<Shared>, Stopped> {
        match reads.get::<Site>(name)?.as_ref() {
            Some(path) => {
                let output = reads.get::<Module>(path)?;
                Ok(Some(Shared::Counted(Arc::clone(&output.exported).into())))
            }
            None => Ok(reads.get::<Outside>(name)?.interface.clone()),
        }
    }

    fn same(before: &Option<Shared>, now: &Option<Shared>) -> bool {
        alike(before.as_ref(), now.as_ref())
    }

    fn fingerprint(value: &Option<Shared>) -> Option<Fingerprint> {
        Some(match value {
            None => Fingerprint::of(b"absent"),
            Some(Shared::BuiltIn(_)) => Fingerprint::of(b"built-in"),
            Some(Shared::Counted(interface)) => exported_digest(interface),
        })
    }

    #[cfg(feature = "native-project")]
    fn encode(value: &Option<Shared>) -> Option<Vec<u8>> {
        match value {
            Some(Shared::Counted(interface)) => interface.encode(),
            _ => None,
        }
    }

    #[cfg(feature = "native-project")]
    fn decode(_: &Checking<'a>, _: &str, bytes: Vec<u8>) -> Option<Option<Shared>> {
        KeptInterface::decode(bytes).map(|interface| Some(Shared::Counted(interface)))
    }
}

/// All that a module declares, for its test companion and for a REPL that
/// works inside it.
pub(super) struct Private;

impl<'a> Query<Checking<'a>> for Private {
    type Value = Option<Arc<Interface>>;
    const NAME: &'static str = "private";
    const VERSION: u32 = 1;
    const COMPARED: bool = true;

    fn run(reads: &Read<'_, 'a>, name: &str) -> Result<Option<Arc<Interface>>, Stopped> {
        match reads.get::<Site>(name)?.as_ref() {
            Some(path) => {
                let output = reads.get::<Module>(path)?;
                Ok(Some(Arc::new(private_view(&output))))
            }
            None => Ok(reads.get::<Outside>(name)?.private.clone()),
        }
    }

    fn same(before: &Option<Arc<Interface>>, now: &Option<Arc<Interface>>) -> bool {
        let shared =
            |view: &Option<Arc<Interface>>| view.clone().map(|view| Shared::Counted(view.into()));
        alike(shared(before).as_ref(), shared(now).as_ref())
    }

    fn fingerprint(value: &Option<Arc<Interface>>) -> Option<Fingerprint> {
        Some(match value {
            None => Fingerprint::of(b"absent"),
            Some(view) => exported_digest(view),
        })
    }

    #[cfg(feature = "native-project")]
    fn encode(value: &Option<Arc<Interface>>) -> Option<Vec<u8>> {
        serde_json::to_vec(value.as_deref()?).ok()
    }

    #[cfg(feature = "native-project")]
    fn decode(_: &Checking<'a>, _: &str, bytes: Vec<u8>) -> Option<Option<Arc<Interface>>> {
        serde_json::from_slice(&bytes).ok().map(Some)
    }
}

/// The names a module may call values of others by, by its path.
pub(super) struct Names;

impl<'a> Query<Checking<'a>> for Names {
    type Value = Words;
    const NAME: &'static str = "words";
    const VERSION: u32 = 1;

    fn run(reads: &Read<'_, 'a>, path: &str) -> Result<Words, Stopped> {
        reads.fingerprint::<Source>(path)?;
        reads.fingerprint::<Shape>(path)?;
        let checking = reads.context;
        Ok(Words::of(checking.text_of(checking.at(path))))
    }

    fn fingerprint(value: &Words) -> Option<Fingerprint> {
        Some(value.fingerprint())
    }
}

/// [`Exported`] taken apart, once for all who read some of its values.
pub(super) struct Values;

/// Of an interface that is only read whole.
const WHOLE: &[u8] = b"whole";

impl<'a> Query<Checking<'a>> for Values {
    type Value = Option<Parts>;
    const NAME: &'static str = "values";
    const VERSION: u32 = 1;

    fn run(reads: &Read<'_, 'a>, name: &str) -> Result<Option<Parts>, Stopped> {
        let interface = reads.get::<Exported>(name)?;
        Ok(interface.as_ref().as_ref().and_then(|i| Parts::of(i)))
    }

    fn fingerprint(value: &Option<Parts>) -> Option<Fingerprint> {
        Some((value.as_ref()).map_or_else(|| Fingerprint::of(WHOLE), Parts::fingerprint))
    }
}

/// What the module at a path can tell of another one, by both: a value it
/// has no name for may come, go and change.
pub(super) struct Named;

impl<'a> Query<Checking<'a>> for Named {
    type Value = Fingerprint;
    const NAME: &'static str = "named";
    const VERSION: u32 = 2;

    fn run(reads: &Read<'_, 'a>, key: &str) -> Result<Fingerprint, Stopped> {
        let (path, name) = key.split_once(SEP).expect("a path and a name");
        let words = reads.get::<Names>(path)?;
        let parts = reads.get::<Values>(name)?;
        Ok((parts.as_ref().as_ref()).map_or_else(
            || Fingerprint::of(WHOLE),
            |parts| parts.seen_by(|value| words.has(value)),
        ))
    }

    fn fingerprint(value: &Fingerprint) -> Option<Fingerprint> {
        Some(*value)
    }
}

/// The IR of a module, which a run that is not kept takes out.
#[derive(Default)]
pub(in crate::project::load) struct Kept(Mutex<Option<ModuleIr>>);

impl Kept {
    pub(super) fn new(ir: Option<ModuleIr>) -> Arc<Self> {
        Arc::new(Self(Mutex::new(ir)))
    }

    pub(super) fn get(&self) -> Option<ModuleIr> {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    pub(super) fn take(&self) -> Option<ModuleIr> {
        (self.0.lock().unwrap_or_else(PoisonError::into_inner)).take()
    }

    pub(super) fn put(&self, ir: Option<ModuleIr>) {
        *self.0.lock().unwrap_or_else(PoisonError::into_inner) = ir;
    }
}

/// The module at a path, lowered. A run asks for it only while no error
/// stops it from lowering.
pub(super) struct Lowering;

pub(super) struct Body {
    #[cfg_attr(not(feature = "native-project"), expect(dead_code))]
    pub(super) file: FileId,
    pub(super) ir: Arc<Kept>,
    /// Every top-level entity with its type, for the reference model.
    pub(super) declarations: KeptInterface,
    /// The proofs it declares, which a proof of an importer replays.
    pub(super) proofs: Vec<ir::Proven>,
    pub(super) projections: Vec<flick_plugin::ProjectionFact>,
    /// Why it was not lowered.
    pub(super) refused: Vec<Diagnostic>,
}

impl Body {
    /// What `checking` found of `loaded`, its IR with what a build adds.
    pub(super) fn of(checking: &Checking<'_>, loaded: &Loaded, output: &Output) -> Self {
        if let Some(mut ir) = output.kept.take() {
            let module = ir.make_mut();
            ir::fill_exports(module, &output.exported);
            module.package = loaded.package(checking.own_package).map(str::to_owned);
            #[cfg(not(slim))]
            if checking.stores() {
                ir.abi(&output.exported);
                // one that cannot be published is an error of a build
                #[cfg(feature = "native-project")]
                let _ = ir.print(&output.exported);
            }
            output.kept.put(Some(ir));
        }
        Self {
            file: loaded.file,
            ir: Arc::clone(&output.kept),
            declarations: Arc::clone(&output.declarations).into(),
            proofs: output.proofs.clone(),
            projections: output.projections.clone(),
            refused: output.refused.clone(),
        }
    }
}

impl<'a> Query<Checking<'a>> for Lowering {
    type Value = Body;
    const NAME: &'static str = "lowered";
    const VERSION: u32 = 2;

    fn run(reads: &Read<'_, 'a>, path: &str) -> Result<Body, Stopped> {
        let mut output = reads.get::<Module>(path)?;
        if !output.lowering {
            // it was checked by a run that did not lower
            output = Arc::new(checked(reads, path)?);
        }
        let checking = reads.context;
        let loaded = checking.at(path);
        if !matches!(loaded.root, Root::Package(_)) {
            reads.fingerprint::<Setting>(PACKAGE)?;
        }
        Ok(Body::of(checking, loaded, &output))
    }

    fn fingerprint(_: &Body) -> Option<Fingerprint> {
        None
    }

    #[cfg(feature = "native-project")]
    fn encode(value: &Body) -> Option<Vec<u8>> {
        stored::encode_body(value)
    }

    #[cfg(feature = "native-project")]
    fn decode(checking: &Checking<'a>, path: &str, bytes: Vec<u8>) -> Option<Body> {
        stored::decode_body(checking.at(path).file, bytes)
    }
}

impl Checking<'_> {
    /// The IR this run has of a module, its own or one checked before.
    pub(super) fn lowered(&self, name: &str) -> Option<&ir::Module> {
        (self.by_name.get(name))
            .and_then(|&i| self.known.ir[i].get().map(|ir| &**ir))
            .or_else(|| self.precompiled.ir(name).map(|ir| &**ir))
    }

    /// The proofs of a module this run lowered.
    pub(super) fn proofs_of(&self, name: &str) -> Option<&[ir::Proven]> {
        let &i = self.by_name.get(name)?;
        self.known.ir[i].get()?;
        self.known.outputs[i]
            .get()
            .map(|output| output.proofs.as_slice())
    }
}
