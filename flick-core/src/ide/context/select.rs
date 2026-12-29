//! Which module and declarations a question is about, and what they use.

use std::collections::{BTreeMap, BTreeSet};

use super::describe::operations;
use super::impact::Way;
use super::{ContextOptions, Graph, Miss, ModuleContext, Name, NameKind, Standing, cut, graph};
use crate::diagnostics::Diagnostic;
use crate::diagnostics::suggest::closest_all;
use crate::ide::{Ide, Symbol};
use crate::iface::Namespace;
use crate::project::Analyzed;
use crate::types::{builtins, written};

impl<'a> Ide<'a> {
    /// The project module `name` names: its whole path or, when only one
    /// module ends so, the last parts of it.
    pub fn project_module(&self, name: &str) -> Result<&'a Analyzed, Miss> {
        let own = || {
            (self.analysis.modules.iter())
                .filter(|m| m.package.is_none() && !m.inline)
                .map(|m| (written(&m.name), m))
        };
        if let Some((_, m)) = own().find(|(path, _)| path == name) {
            return Ok(m);
        }
        let mut found: Vec<_> = own()
            .filter(|(path, _)| path.strip_suffix(name).is_some_and(|p| p.ends_with('.')))
            .collect();
        found.sort_by(|(a, _), (b, _)| a.cmp(b));
        match found[..] {
            [(_, m)] => Ok(m),
            [] => {
                // a short name is compared with the last part of each path
                let parts = name.split('.').count();
                let short = |path: &str| {
                    let skipped = path.split('.').count().saturating_sub(parts);
                    path.split('.').skip(skipped).collect::<Vec<_>>().join(".")
                };
                let paths: Vec<(String, String)> = own()
                    .map(|(path, _)| (short(&path), path.into_owned()))
                    .collect();
                let near: Vec<_> =
                    closest_all(name, paths.iter().map(|(short, _)| short.as_str())).collect();
                let mut near: Vec<String> = (paths.iter())
                    .filter(|(short, _)| near.contains(&short.as_str()))
                    .map(|(_, path)| path.clone())
                    .collect();
                near.sort();
                Err(Miss::Unknown(near))
            }
            _ => Err(Miss::Ambiguous(
                found.iter().map(|(path, _)| path.to_string()).collect(),
            )),
        }
    }

    /// `m`, or the one declaration of it `options` asks for.
    pub fn context(
        &self,
        graph: &Graph,
        m: &Analyzed,
        options: ContextOptions<'_>,
    ) -> Result<ModuleContext, Miss> {
        let own = graph.modules.get(&m.name);
        let selected: Vec<Name> = match options.symbol {
            Some(symbol) => vec![member(graph, m, symbol)?],
            None => (own.iter().flat_map(|m| &m.definitions))
                .filter(|d| !d.name.name.contains('$'))
                .map(|d| d.name.clone())
                .collect(),
        };
        let declarations: Vec<_> = (selected.iter())
            .map(|name| self.declaration(graph, name, options.limit))
            .collect();
        let (used, omitted_dependencies) =
            self.used(graph, &selected, options.depth, options.limit);
        let dependencies: Vec<_> = (used.iter())
            .map(|(name, _)| self.declaration(graph, name, options.limit))
            .collect();
        let partial = own.is_none_or(|m| m.loose)
            || (declarations.iter().chain(&dependencies)).any(|d| d.standing != Standing::Checked);
        Ok(ModuleContext {
            module: written(&m.name).into_owned(),
            path: self.sources.get(m.file).path.clone(),
            partial,
            declarations,
            dependencies,
            omitted_dependencies,
        })
    }

    /// The declaration the name at `offset` of `m` is or belongs to; `None`
    /// for a local, a module and what no declaration of its own has.
    pub fn declaration_at(&self, m: &Analyzed, offset: u32) -> Option<Name> {
        let (symbol, _) = self.symbol_at(m.file, offset)?;
        match symbol {
            Symbol::Operation {
                module,
                service,
                name,
            } => {
                let operation = format!("{service}.{name}");
                Some(Name::new(&module, &operation, NameKind::Operation))
            }
            Symbol::Entity(e) => match e.namespace {
                Namespace::Value => Some(Name::new(&e.module, &e.name, NameKind::Value)),
                Namespace::Type => Some(Name::new(&e.module, &e.name, NameKind::Type)),
                Namespace::Constructor => graph::constructed(self, m, &e.module, &e.name)
                    .map(|ty| Name::new(&e.module, &ty, NameKind::Type)),
            },
            _ => None,
        }
    }

    /// The errors an answer about `m` can depend on: those of the manifest,
    /// of `m` and of the project modules it imports at any distance.
    pub fn errors_behind(&self, graph: &Graph, m: &Analyzed) -> Vec<&'a Diagnostic> {
        let mut reached = BTreeSet::from([m.name.as_str()]);
        let mut pending = vec![m.name.as_str()];
        while let Some(module) = pending.pop() {
            for import in (graph.modules.get(module).iter()).flat_map(|m| &m.imports) {
                if graph.modules.contains_key(import) && reached.insert(import) {
                    pending.push(import);
                }
            }
        }
        (self.analysis.diagnostics.iter())
            .filter(|d| graph::is_error(d))
            .filter(|d| {
                (d.span.and_then(|s| self.analysis.by_file(s.file)))
                    .is_none_or(|m| reached.contains(m.name.as_str()))
            })
            .collect()
    }

    /// Up to `limit` names the selected ones reach in `depth` steps, nearest
    /// first, each with how, and how many more were met.
    pub(super) fn used(
        &self,
        graph: &Graph,
        selected: &[Name],
        depth: usize,
        limit: usize,
    ) -> (Vec<(Name, Way)>, usize) {
        let mut seen: BTreeSet<Name> = selected.iter().cloned().collect();
        let mut out: Vec<(Name, Way)> = Vec::new();
        let mut omitted = 0;
        let mut step = selected.to_vec();
        for distance in 1..=depth {
            let mut from: BTreeMap<Name, &Name> = BTreeMap::new();
            let mut next: Vec<Name> = Vec::new();
            for user in &step {
                for name in self.uses(graph, user) {
                    if seen.insert(name.clone()) {
                        from.insert(name.clone(), user);
                        next.push(name);
                    }
                }
            }
            self.order(&mut next);
            omitted += cut(&mut next, limit - out.len());
            out.extend(next.iter().filter_map(|name| {
                let via = (*from.get(name)?).clone();
                let (_, user) = graph.definition(&via)?;
                let (at, _) = user.uses.iter().find(|(_, used)| used == name)?;
                Some((
                    name.clone(),
                    Way {
                        distance,
                        via,
                        at: *at,
                    },
                ))
            }));
            step = next;
            if step.is_empty() {
                break;
            }
        }
        (out, omitted)
    }

    /// What `name` uses directly, each once: types and instances built into
    /// the language are left out, as every program uses them.
    pub(super) fn uses(&self, graph: &Graph, name: &Name) -> Vec<Name> {
        let uses = graph.definition(name).map(|(_, d)| d.uses.iter());
        let mut names: Vec<Name> = (uses.into_iter().flatten())
            .map(|(_, used)| used)
            .filter(|used| {
                matches!(used.kind, NameKind::Value | NameKind::Operation)
                    || !self.built_in(&used.module)
            })
            .cloned()
            .collect();
        self.order(&mut names);
        names.dedup();
        names
    }

    /// The project's own names first, then those of its packages, then the
    /// built-in ones, by module and name.
    fn order(&self, names: &mut [Name]) {
        names.sort_by_cached_key(|name| {
            let rank = match self.analysis.by_id(&name.module) {
                Some(m) if m.package.is_none() => 0,
                _ if self.built_in(&name.module) => 2,
                _ => 1,
            };
            (rank, name.clone())
        });
    }

    fn built_in(&self, module: &str) -> bool {
        self.analysis.by_id(module).is_none() && builtins().iter().any(|i| i.module == module)
    }
}

/// The declaration of `m` that `symbol` names.
fn member(graph: &Graph, m: &Analyzed, symbol: &str) -> Result<Name, Miss> {
    let path = written(&m.name);
    let symbol = (symbol.strip_prefix(&*path))
        .and_then(|rest| rest.strip_prefix('.'))
        .unwrap_or(symbol);
    let mut members: BTreeMap<String, BTreeSet<Name>> = BTreeMap::new();
    let mut add = |spelling: &str, name: Name| {
        members.entry(spelling.to_owned()).or_default().insert(name);
    };
    for d in graph
        .modules
        .get(&m.name)
        .iter()
        .flat_map(|m| &m.definitions)
    {
        add(&d.name.name.replace('$', "."), d.name.clone());
    }
    let exports = m.typing.declarations.exports.iter();
    for export in exports.filter(|e| e.entity.module == m.name) {
        let name = &export.entity.name;
        match (&export.parent, export.entity.namespace) {
            // a constructor is told with its type
            (Some(ty), Namespace::Constructor) => {
                add(name, Name::new(&m.name, ty, NameKind::Type));
            }
            (Some(_), Namespace::Value) => {
                add(name, Name::new(&m.name, name, NameKind::Value));
            }
            _ => {}
        }
        for operation in operations(export) {
            let full = format!("{name}.{}", operation.name);
            let member = Name::new(&m.name, &full, NameKind::Operation);
            add(&full, member.clone());
            add(&operation.name, member);
        }
    }
    let Some(found) = members.get(symbol) else {
        let near = closest_all(symbol, members.keys().map(String::as_str));
        return Err(Miss::Unknown(near.map(str::to_owned).collect()));
    };
    // a type and its constructor of one name are one declaration
    match found.iter().collect::<Vec<_>>()[..] {
        [name] => Ok(name.clone()),
        _ => Err(Miss::Ambiguous(
            (found.iter())
                .map(|n| format!("{path}.{}", n.name.replace('$', ".")))
                .collect(),
        )),
    }
}
