//! The image of a debug build, put together from definitions lowered each on
//! its own. Those of the modules that did not change come from the build
//! before; the image is the one that a build without them makes.

use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use flick_core::iface::Interface;
use flick_core::ir::Exports;
use flick_core::ir::memory::{Name, Program};
use flick_core::parallel::parallel;
use flick_core::project::cache::Key;
use flick_core::project::{Compilation, Project};
use flick_core::repl::memory_lower::apart::{Library, lower_definitions, outline, stands_apart};
use flick_vm::image::{BundledVmPlugin, ImageError, ImageParts, interface_part, program_part};
use flick_vm::runtime::Runtime;
use flick_vm::runtime::requirements::requirements;
use tracing::debug;

use crate::cache::packs::Packs;
use crate::{static_areas, timings};
use kept::{Kept, Keys, Part};

mod kept;

/// What an image is made from.
pub(super) struct Request<'a> {
    pub project: Option<&'a Project>,
    pub compilation: &'a Compilation,
    pub roots: &'a [Name],
    pub entry: Option<Name>,
    pub runtime: Runtime,
    pub vm_plugins: Vec<BundledVmPlugin>,
    /// Whether the build takes what the one before kept, and keeps its own.
    pub keeps: bool,
}

/// The bytes of the image, or `None` when the program has to be lowered as a
/// whole, be it only to tell what is wrong with it.
pub(super) fn image(request: Request<'_>) -> Result<Option<Vec<u8>>, ImageError> {
    let compilation = request.compilation;
    if !stands_apart(compilation) {
        return Ok(None);
    }
    let Some(keys) = Keys::new(compilation) else {
        return Ok(None);
    };
    let packs = request.project.filter(|_| request.keeps).map(|project| {
        timings::timed("vm parts: read", || {
            Packs::open(&project.root, Key::default(), |key| {
                key.action_key("flick/vm-definitions/v1")
            })
        })
    });
    let lowered = timings::timed("vm parts: lower", || {
        let mut build = Build::new(compilation, &keys, packs.as_ref())?;
        let reached = build.lower(request.roots)?;
        Some((build, reached))
    });
    let Some((build, reached)) = lowered else {
        return Ok(None);
    };
    if !build.runs_on(request.runtime, &reached) {
        return Ok(None);
    }
    let bytes = timings::timed("vm parts: link", || build.link(request, &reached))?;
    timings::timed("vm parts: keep", || build.keep());
    drop(build);
    if let Some(packs) = packs {
        timings::timed("vm parts: write", || packs.save());
    }
    Ok(Some(bytes))
}

struct Build<'a> {
    compilation: &'a Compilation,
    keys: &'a Keys,
    packs: Option<&'a Packs>,
    /// The places of the modules of the project by their names.
    own: HashMap<&'a str, usize>,
    /// What is known of each module of the project, and of those of the
    /// library that it uses.
    parts: BTreeMap<String, Part<'a>>,
    /// The layer of the services of the host.
    root: Option<Name>,
}

/// Which definitions of each part the program uses, by the place of both.
type Reached = Vec<Vec<bool>>;

impl<'a> Build<'a> {
    /// What is kept of the modules, each that changed with its outline alone.
    fn new(compilation: &'a Compilation, keys: &'a Keys, packs: Option<&'a Packs>) -> Option<Self> {
        let modules = &compilation.modules;
        let places = modules.iter().enumerate();
        let own: HashMap<&str, usize> = places.map(|(i, m)| (m.name.as_str(), i)).collect();
        let exports = |module: &str| own.get(module).map(|&i| modules[i].ir.exports());
        let all: Vec<usize> = (0..modules.len()).collect();
        let parts = parallel(&all, |i| {
            let (module, key) = (&modules[i], keys.module(&modules[i]));
            let kept = packs.and_then(|packs| packs.loaded(&module.name, &key));
            let kept = kept.and_then(|bytes| Part::read(key.clone(), bytes));
            let holds = |part: &Part<'_>| {
                let mut reads = part.kept.reads.iter();
                reads.all(|(module, item, known)| ownership(exports(module), item) == *known)
            };
            if let Some(part) = kept.filter(holds) {
                return Some((module.name.clone(), part));
            }
            let outline = outline(module)?;
            let kept = Kept {
                library: outline.library,
                sole_tags: outline.sole_tags,
                ..Kept::default()
            };
            Some((module.name.clone(), Part::new(key, kept)))
        });
        let mut parts: BTreeMap<_, _> = parts.into_iter().collect::<Option<_>>()?;
        let changed = parts.values().filter(|part: &&Part<'_>| part.changed);
        count("emission modules", modules.len());
        count("emission modules summarized", changed.count());
        parts.extend(packs.map_or_default(|packs| library_parts(keys, packs)));
        Some(Self {
            compilation,
            keys,
            packs,
            own,
            parts,
            root: None,
        })
    }

    /// Lowers what is not kept of all that the program uses.
    fn lower(&mut self, roots: &[Name]) -> Option<Reached> {
        let names = self.parts.values().flat_map(|part| &part.kept.library);
        let names: BTreeSet<String> = names.cloned().collect();
        let natives = self.compilation.native_overrides.as_ref();
        let (read, once) = (|| Library::reached_by(&names, natives), OnceCell::new());
        // most edits ask nothing new of the library
        let library = || once.get_or_init(read);
        self.root = self.root_layer(&names, &library);
        let roots: Vec<Name> = roots.iter().chain(&self.root).cloned().collect();
        let mut made = 0;
        let mut at_hand = BTreeSet::new();
        loop {
            let (reached, missing) = self.walk(&roots);
            if missing.is_empty() {
                if self.add_constructed(&reached, &library) {
                    continue;
                }
                let used = reached.iter().flatten().filter(|used| **used).count();
                count("emission units", used);
                count("emission units emitted", made);
                return Some(reached);
            }
            let asked = missing
                .iter()
                .filter_map(|name| self.own.get(name.module.as_str()));
            at_hand.extend(asked.copied());
            made += self.lower_missing(library(), &at_hand, missing)?;
        }
    }

    /// Whether a program that names these modules of the library has a layer
    /// of host services, which takes the whole library it reaches to tell.
    fn root_layer<'l>(
        &self,
        names: &BTreeSet<String>,
        library: &dyn Fn() -> &'l Library,
    ) -> Option<Name> {
        let listed: Vec<&str> = names.iter().map(String::as_str).collect();
        let key = self.keys.of("host services of", listed.join("\n"));
        if let Some(packs) = self.packs
            && let Some(kept) = packs.loaded("", &key)
            && let Ok(root) = serde_json::from_slice(kept)
        {
            packs.keep_for("", &key, None);
            return root;
        }
        let root = library().root();
        if let Some(packs) = self.packs {
            let kept = serde_json::to_vec(&root).expect("a name as JSON");
            packs.keep_for("", &key, Some(kept));
        }
        root
    }

    /// The definitions that `roots` use, as far as they are known, and the
    /// names of those that are not.
    fn walk(&self, roots: &[Name]) -> (Reached, Vec<Name>) {
        let mut places = HashMap::new();
        let mut reached = Vec::with_capacity(self.parts.len());
        let parts: Vec<_> = self.parts.iter().collect();
        for (at, (module, part)) in parts.iter().enumerate() {
            let definitions = &part.kept.definitions;
            reached.push(vec![false; definitions.len()]);
            for (i, definition) in definitions.iter().enumerate() {
                for name in &definition.names {
                    places.insert((module.as_str(), name.as_str()), (at, i));
                }
            }
        }
        let mut missing = HashSet::new();
        let mut waiting: Vec<(&str, &str)> = (roots.iter())
            .map(|root| (root.module.as_str(), root.name.as_str()))
            .collect();
        while let Some(name) = waiting.pop() {
            let Some(&(at, i)) = places.get(&name) else {
                missing.insert(name);
                continue;
            };
            if !reached[at][i] {
                reached[at][i] = true;
                let asks = parts[at].1.kept.definitions[i].asks.iter();
                waiting.extend(asks.map(|(module, name)| (module.as_str(), name.as_str())));
            }
        }
        let missing = missing.iter().map(|(module, name)| Name::new(module, name));
        (reached, missing.collect())
    }

    /// Lowers `missing` and what they use in turn, as far as it is in the
    /// library or the modules `at_hand`. Returns how many definitions it made.
    fn lower_missing(
        &mut self,
        library: &Library,
        at_hand: &BTreeSet<usize>,
        missing: Vec<Name>,
    ) -> Option<usize> {
        let has: HashSet<(&str, &str)> = (self.parts.iter())
            .flat_map(|(module, part)| {
                let names = part.kept.definitions.iter().flat_map(|d| &d.names);
                names.map(|name| (module.as_str(), name.as_str()))
            })
            .collect();
        let skip = |name: &Name| {
            let module = name.module.as_str();
            let elsewhere = self.own.get(module).is_some_and(|i| !at_hand.contains(i));
            elsewhere || has.contains(&(module, name.name.as_str()))
        };
        let at_hand: Vec<usize> = at_hand.iter().copied().collect();
        let lowered =
            lower_definitions(self.compilation, library, &at_hand, missing, &skip).ok()?;
        let all: Vec<usize> = (0..lowered.definitions.len()).collect();
        let encoded = parallel(&all, |i| {
            let program = &lowered.definitions[i].program;
            let services = requirements(program, None).into_iter().map(|r| r.service);
            Some((program_part(program).ok()?, services.collect::<Vec<_>>()))
        });
        for (module, reads) in lowered.reads {
            let known = reads.into_iter().map(|(other, item)| {
                let exports = self.own.get(other.as_str());
                let exports = exports.map(|&i| self.compilation.modules[i].ir.exports());
                let known = ownership(exports, &item);
                (other, item, known)
            });
            let known = known.collect();
            self.part(&module, library).kept.reads = known;
        }
        for (definition, encoded) in lowered.definitions.iter().zip(encoded) {
            let (program, services) = encoded?;
            let part = self.part(&definition.names[0].module, library);
            part.add(definition, program, services);
        }
        Some(lowered.definitions.len())
    }

    /// The part of `module`, which for one of the library may be a new one.
    fn part(&mut self, module: &str, library: &Library) -> &mut Part<'a> {
        let made = || {
            let kept = Kept {
                sole_tags: library.sole_tags(module),
                ..Kept::default()
            };
            Part::new(self.keys.of("library module", module), kept)
        };
        (self.parts.entry(module.to_owned())).or_insert_with(made)
    }

    /// Adds the parts of the modules whose constructors the code applies, for
    /// what they tell of those. Returns whether any is new, which moves the
    /// places of the others.
    fn add_constructed<'l>(
        &mut self,
        reached: &Reached,
        library: &dyn Fn() -> &'l Library,
    ) -> bool {
        let definitions = self
            .reached(reached)
            .map(|(_, part, i)| &part.kept.definitions[i]);
        let unknown: BTreeSet<String> = (definitions.flat_map(|definition| &definition.constructs))
            .filter(|module| !self.parts.contains_key(*module))
            .cloned()
            .collect();
        for module in &unknown {
            self.part(module, library());
        }
        !unknown.is_empty()
    }

    fn runs_on(&self, runtime: Runtime, reached: &Reached) -> bool {
        let needed = self
            .reached(reached)
            .flat_map(|(_, part, i)| &part.kept.definitions[i].services);
        needed.into_iter().all(|service| runtime.has(*service))
    }

    /// The module, its part and the place in it of each definition reached.
    fn reached(&self, reached: &Reached) -> impl Iterator<Item = (&str, &Part<'a>, usize)> {
        let parts = self.parts.iter().zip(reached);
        parts.flat_map(|((module, part), reached)| {
            let places = reached.iter().enumerate().filter(|(_, reached)| **reached);
            places.map(move |(i, _)| (module.as_str(), part, i))
        })
    }

    fn link(&self, request: Request<'_>, reached: &Reached) -> Result<Vec<u8>, ImageError> {
        let mut globals = HashSet::new();
        let mut modules: BTreeSet<&str> = self.own.keys().copied().collect();
        let mut constructs = BTreeSet::new();
        for (module, part, i) in self.reached(reached) {
            let definition = &part.kept.definitions[i];
            globals.extend(definition.names.iter().map(|name| (module, name.as_str())));
            modules.insert(module);
            constructs.insert(module);
            constructs.extend(definition.constructs.iter().map(String::as_str));
        }
        let mut sole_tags: Vec<String> = (constructs.iter())
            .filter_map(|module| self.parts.get(*module))
            .flat_map(|part| part.kept.sole_tags.iter().cloned())
            .collect();
        sole_tags.sort_unstable();
        let first = Program {
            sole_tags,
            ..Program::default()
        };
        let mut program = program_part(&first)?;
        for (_, part, i) in self.reached(reached) {
            program.extend_from_slice(&part.programs[i]);
        }
        let areas = static_areas::declared(&self.compilation.modules);
        let static_areas = areas
            .filter(|((module, name), _)| globals.contains(&(module.as_str(), name.as_str())))
            .map(|((module, name), bytes)| (Name::new(&module, &name), bytes))
            .collect();
        ImageParts {
            entry: request.entry,
            root_layer: self.root.clone(),
            modules: modules.iter().map(|&name| name.to_owned()).collect(),
            interfaces: self.interfaces(&modules)?,
            program,
            static_areas,
            vm_plugins: request.vm_plugins,
        }
        .encode()
    }

    /// The records of `modules`, one after another; those of the library are
    /// empty.
    fn interfaces(&self, modules: &BTreeSet<&str>) -> Result<Vec<u8>, ImageError> {
        let modules: Vec<&str> = modules.iter().copied().collect();
        let all: Vec<usize> = (0..modules.len()).collect();
        let records = parallel(&all, |i| {
            let Some(&own) = self.own.get(modules[i]) else {
                let empty = Interface {
                    module: modules[i].to_owned(),
                    ..Interface::default()
                };
                return interface_part(&empty).map(Cow::Owned);
            };
            let interface = &self.compilation.modules[own].interface;
            let text = (interface.text()).map_or_else(
                || serde_json::to_vec(&**interface).map(Cow::Owned),
                |text| Ok(Cow::Borrowed(text.as_bytes())),
            );
            let Some((packs, text)) = self.packs.zip(text.ok()) else {
                return interface_part(interface).map(Cow::Owned);
            };
            let key = self.keys.of("interface", text);
            if let Some(kept) = packs.loaded(modules[i], &key) {
                packs.keep_for(modules[i], &key, None);
                return Ok(Cow::Borrowed(kept));
            }
            let made = interface_part(interface)?;
            packs.keep_for(modules[i], &key, Some(made.clone()));
            Ok(Cow::Owned(made))
        });
        records.into_iter().try_fold(Vec::new(), |mut all, record| {
            all.extend_from_slice(&record?);
            Ok(all)
        })
    }

    /// Hands all that is known to the next build.
    fn keep(&self) {
        let Some(packs) = self.packs else {
            return;
        };
        for (module, part) in &self.parts {
            packs.keep_for(module, &part.key, part.changed.then(|| part.write()));
        }
        let library = self
            .parts
            .keys()
            .filter(|name| !self.own.contains_key(name.as_str()));
        let library = serde_json::to_vec(&library.collect::<Vec<_>>()).expect("names as JSON");
        packs.keep_for("", &self.keys.of("library", ""), Some(library));
    }
}

/// What earlier builds kept of the library, by its modules.
fn library_parts<'a>(keys: &Keys, packs: &'a Packs) -> Vec<(String, Part<'a>)> {
    let modules = packs.loaded("", &keys.of("library", ""));
    let modules = modules.and_then(|names| serde_json::from_slice::<Vec<String>>(names).ok());
    let modules = modules.unwrap_or_default();
    let all: Vec<usize> = (0..modules.len()).collect();
    let parts = parallel(&all, |i| {
        let key = keys.of("library module", modules[i].as_str());
        let kept = packs.loaded(&modules[i], &key)?;
        Some((modules[i].clone(), Part::read(key, kept)?))
    });
    parts.into_iter().flatten().collect()
}

fn count(counter: &str, n: usize) {
    debug!(counter, count = n as u64);
}

/// What is known of the ownership of `item`, one of `exports`, as text.
fn ownership(exports: Option<&Exports>, item: &str) -> String {
    let values = exports.map_or_default(|exports| exports.values.as_slice());
    let value = values.iter().find(|value| value.name == item);
    let known = value.and_then(|value| value.ownership.as_ref());
    serde_json::to_string(&known).expect("ownership as JSON")
}
