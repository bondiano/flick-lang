//! The image of a program, put together from definitions lowered each on its
//! own. Those that read nothing that changed come from the build before; the
//! image is the one that a build without them makes.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use flick_core::ir::memory::Name;
use flick_core::parallel::parallel;
use flick_core::project::cache::Key;
use flick_core::project::{self, Compilation};
use flick_core::repl::memory_lower::apart::{
    Indices, Library, Work, is_copy, lower_definitions, outline, stands_apart, too_many_copies,
};
use flick_vm::image::{BundledVmPlugin, ImageError, program_part};
use flick_vm::runtime::Runtime;
use flick_vm::runtime::requirements::requirements;
use tracing::debug;

use crate::cache::packs::Packs;
use crate::timings;
use kept::{Kept, Keys, Part};
use modules::Project;
use reads::Tells;

mod kept;
mod link;
mod modules;
mod reads;

/// What an image is made from.
pub(super) struct Request<'a> {
    pub project: Option<&'a project::Project>,
    pub compilation: &'a Compilation,
    pub roots: &'a [Name],
    pub entry: Option<Name>,
    pub runtime: Runtime,
    pub vm_plugins: Vec<BundledVmPlugin>,
    /// Whether the code is optimized, and copied for the types and instances
    /// it is used with.
    pub release: bool,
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
    let Some(keys) = Keys::new(compilation, request.release) else {
        return Ok(None);
    };
    let packs = request.project.filter(|_| request.keeps).map(|project| {
        timings::timed("vm parts: read", || {
            let mut key = Key::default();
            key.add("release", [u8::from(request.release)]);
            Packs::open(&project.root, key, |key| {
                key.action_key("flick/vm-definitions/v2")
            })
        })
    });
    let optimized = || {
        timings::timed("vm parts: optimize", || {
            Project::of_release(compilation, &keys, packs.as_ref())
        })
    };
    let project = if request.release {
        match optimized() {
            Some(project) => project,
            None => return Ok(None),
        }
    } else {
        Project::of_debug(compilation, &keys)
    };
    let lowered = timings::timed("vm parts: lower", || {
        let mut build = Build::new(compilation, &project, &keys, packs.as_ref())?;
        let reached = build.lower(request.roots, request.release)?;
        Some((build, reached))
    });
    let Some((build, reached)) = lowered else {
        return Ok(None);
    };
    if !build.runs_on(request.runtime, &reached) {
        return Ok(None);
    }
    let bytes = timings::timed("vm parts: link", || build.link(request, &reached))?;
    timings::timed("vm parts: keep", || build.keep(&reached));
    drop(build);
    drop(project);
    if let Some(packs) = packs {
        timings::timed("vm parts: write", || packs.save());
    }
    Ok(Some(bytes))
}

struct Build<'a, 'p> {
    compilation: &'a Compilation,
    project: &'a Project<'p>,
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

/// The place of a part, of a definition in it and of one of its asks.
type Ask = (usize, usize, usize);

/// A definition by its name, with the work that gives it when it is a copy of
/// a function.
type Wanted = (Name, Option<Work>);

impl<'a, 'p> Build<'a, 'p> {
    /// What is kept of the modules, each that changed with its outline alone.
    fn new(
        compilation: &'a Compilation,
        project: &'a Project<'p>,
        keys: &'a Keys,
        packs: Option<&'a Packs>,
    ) -> Option<Self> {
        let modules = &compilation.modules;
        let all: Vec<usize> = (0..modules.len()).collect();
        let parts = parallel(&all, |i| {
            let (module, key) = (&modules[i], project.keys[i].clone());
            let kept = packs.and_then(|packs| packs.loaded(&module.name, &key));
            let kept = kept.and_then(|bytes| Part::read(key.clone(), bytes, &project.tells));
            if let Some(part) = kept {
                return Some((module.name.clone(), part));
            }
            let outline = outline(&project.modules.0[&*module.name], &module.declarations)?;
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
        parts.extend(packs.map_or_default(|packs| library_parts(keys, packs, &project.tells)));
        Some(Self {
            compilation,
            project,
            keys,
            packs,
            own: (modules.iter().zip(0..))
                .map(|(m, i)| (m.name.as_str(), i))
                .collect(),
            parts,
            root: None,
        })
    }

    /// Lowers what is not kept of all that the program uses.
    fn lower(&mut self, roots: &[Name], release: bool) -> Option<Reached> {
        let names = self.parts.values().flat_map(|part| &part.kept.library);
        let names: BTreeSet<String> = names.cloned().collect();
        let natives = self.compilation.native_overrides.as_ref();
        let (read, once) = (|| Library::reached_by(&names, natives), OnceCell::new());
        // most edits ask nothing new of the library
        let library = || once.get_or_init(read);
        let project = self.project;
        let indices = OnceCell::new();
        let indices = || indices.get_or_init(|| Indices::new(&project.modules, library()));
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
                let used = || {
                    self.reached(&reached)
                        .map(|(_, part, i)| &part.kept.definitions[i])
                };
                let copies = used().filter(|definition| is_copy(&definition.names[0]));
                if too_many_copies(copies.count()) {
                    return None;
                }
                count("emission units", used().count());
                count("emission units emitted", made);
                return Some(reached);
            }
            let asked = missing.iter().map(|(name, _)| &name.module);
            let asked = asked.filter(|module| self.own.contains_key(module.as_str()));
            at_hand.extend(asked.cloned());
            made += self.lower_missing(library(), release.then(indices), &at_hand, missing)?;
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
    fn walk(&self, roots: &[Name]) -> (Reached, Vec<Wanted>) {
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
        // each with a definition that asks for it
        let mut missing = HashMap::new();
        let roots = (roots.iter()).map(|root| (root.module.as_str(), root.name.as_str()));
        let mut waiting: Vec<(_, Option<Ask>)> = roots.map(|root| (root, None)).collect();
        while let Some((name, asker)) = waiting.pop() {
            let Some(&(at, i)) = places.get(&name) else {
                missing.insert(name, asker);
                continue;
            };
            if !reached[at][i] {
                reached[at][i] = true;
                let asks = parts[at].1.kept.definitions[i].asks.iter().enumerate();
                let asks = asks.map(|(ask, (module, name))| {
                    ((module.as_str(), name.as_str()), Some((at, i, ask)))
                });
                waiting.extend(asks);
            }
        }
        let missing = missing.into_iter().map(|((module, name), asker)| {
            let asker = asker.filter(|_| is_copy(name));
            let work = asker.and_then(|(at, i, ask)| parts[at].1.work(i, ask));
            (Name::new(module, name), work)
        });
        (reached, missing.collect())
    }

    /// Lowers `missing` and what they use in turn, as far as it is in the
    /// library or the modules `at_hand`. Returns how many definitions it made.
    fn lower_missing(
        &mut self,
        library: &Library,
        indices: Option<&Indices<'_>>,
        at_hand: &BTreeSet<String>,
        missing: Vec<Wanted>,
    ) -> Option<usize> {
        let has: HashSet<(&str, &str)> = (self.parts.iter())
            .flat_map(|(module, part)| {
                let names = part.kept.definitions.iter().flat_map(|d| &d.names);
                names.map(|name| (module.as_str(), name.as_str()))
            })
            .collect();
        let skip = |name: &Name| {
            let module = name.module.as_str();
            let elsewhere = self.own.contains_key(module) && !at_hand.contains(module);
            elsewhere || has.contains(&(module, name.name.as_str()))
        };
        let modules = &self.project.modules;
        let lowered = lower_definitions(modules, library, indices, at_hand, missing, &skip).ok()?;
        let all: Vec<usize> = (0..lowered.len()).collect();
        let encoded = parallel(&all, |i| {
            let program = &lowered[i].program;
            let services = requirements(program, None).into_iter().map(|r| r.service);
            Some((program_part(program).ok()?, services.collect::<Vec<_>>()))
        });
        let project = self.project;
        for (definition, encoded) in lowered.iter().zip(encoded) {
            let (program, services) = encoded?;
            let part = self.part(&definition.names[0].module, library);
            part.add(definition, program, services, &project.tells);
        }
        Some(lowered.len())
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

    /// Hands all that is known to the next build.
    fn keep(&self, reached: &Reached) {
        let Some(packs) = self.packs else {
            return;
        };
        let tells = &self.project.tells;
        for ((module, part), reached) in self.parts.iter().zip(reached) {
            let bytes = part.changed.then(|| part.write(tells, reached));
            packs.keep_for(module, &part.key, bytes);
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
fn library_parts<'a>(keys: &Keys, packs: &'a Packs, tells: &Tells<'_>) -> Vec<(String, Part<'a>)> {
    let modules = packs.loaded("", &keys.of("library", ""));
    let modules = modules.and_then(|names| serde_json::from_slice::<Vec<String>>(names).ok());
    let modules = modules.unwrap_or_default();
    let all: Vec<usize> = (0..modules.len()).collect();
    let parts = parallel(&all, |i| {
        let key = keys.of("library module", modules[i].as_str());
        let kept = packs.loaded(&modules[i], &key)?;
        Some((modules[i].clone(), Part::read(key, kept, tells)?))
    });
    parts.into_iter().flatten().collect()
}

fn count(counter: &str, n: usize) {
    debug!(counter, count = n as u64);
}
