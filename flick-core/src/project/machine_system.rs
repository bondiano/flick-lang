//! What a spec is checked on, whole, for a tool that makes the check again in
//! a language of its own or goes through what was found: the first state, the
//! inputs that a search gives, the operations that the code calls, and what is
//! asked. Where the source has a part is kept beside it.

use std::collections::BTreeMap;

use flick_explore::tla::{Exported, export, export_rules};
use flick_explore::{Explored, Fairness, Given, Search, Spec, Statement, Subject, digest, inputs};
use flick_ir::{ItemKind, TypeDecl, TypeRef};
use flick_spec::{Channel, Place, Reader, SEMANTICS, Term, Unsupported, declared};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::machine_claims::KnownSpec;
use super::machine_source::{MachineSource, Range};
use super::machines::{Marked, calls};
use crate::source::{FileId, SourceMap};

pub const FORMAT: &str = "flick-system";
pub const VERSION: u32 = 1;

/// What writes a module: the model, its spec by name, the digest of the
/// description and the names of the inputs.
type Write<T> = fn(
    Explored<'_>,
    &mut Reader<'_>,
    (&str, &Spec),
    &str,
    &dyn Fn(&Term) -> String,
) -> Result<T, Unsupported>;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SystemDescription {
    /// Always [`FORMAT`].
    pub format: String,
    /// Always [`VERSION`]: a reader of another one refuses the file.
    pub version: u32,
    /// Of `system`, and so of no place in the source.
    pub digest: String,
    pub system: Described,
    pub source: Source,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Described {
    pub spec: Subject,
    pub machine: Subject,
    /// What the machine is checked in as a part, when it is not checked alone.
    pub system: Option<Subject>,
    /// The version of what a description means.
    pub semantics: u32,
    /// The declarations of the types of the values, each with its module.
    pub types: Vec<(String, TypeDecl)>,
    pub state: TypeRef,
    /// The type of what a condition sees of a state.
    pub view: TypeRef,
    pub command: TypeRef,
    /// The first state with all that later steps depend on.
    pub initial: Term,
    /// What a condition sees of it.
    pub shown: Term,
    /// The commands that it asks for when it starts.
    pub commands: Vec<Term>,
    /// The models of services, by the fields that the system takes them in.
    pub models: Vec<Model>,
    /// What a search gives in each state.
    pub inputs: Vec<Input>,
    /// The fields whose values the spec gives.
    pub domains: Vec<Domain>,
    /// The inputs that no search gives, since their values cannot be listed.
    pub untried: Vec<String>,
    /// The operations that the code of the system calls, that of the library
    /// too, as `App.Client.Wire.receive`. Each has an answer: the type of a
    /// system leaves no call open.
    pub calls: Vec<String>,
    pub max_depth: Option<i32>,
    pub max_states: Option<i32>,
    pub properties: Vec<Statement>,
    pub fairness: Vec<Fairness>,
    /// Code of the machine that no term says. A property is unknown where a
    /// search comes to it.
    pub unsupported: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Model {
    pub name: String,
    /// The names it has for its choices, as `deliver`.
    pub choices: Vec<String>,
}

/// The inputs with one name.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    /// `Publish`, and `Wire.Deliver` where a model of a service has the choice.
    pub id: String,
    pub channel: Channel,
    /// The model whose choice it is.
    pub model: Option<String>,
    /// How many there are, by the values that they hold.
    pub values: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Domain {
    /// As `Append.count`.
    pub field: String,
    pub values: Vec<Term>,
    /// Whether the type of the field has no other value.
    pub complete: bool,
}

/// Where the source has what the description names.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Source {
    /// The files with the SHA-256 of the text that the places are of. In
    /// another text they say nothing.
    pub files: BTreeMap<String, String>,
    pub places: Vec<Named>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Named {
    pub kind: Kind,
    pub name: String,
    pub file: String,
    pub range: Range,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    Spec,
    Machine,
    System,
    /// A rule of the machine, by the name that its graph has for it.
    Rule,
    /// A call of an operation. One operation may be called in many places.
    Call,
    Property,
    Fairness,
}

impl KnownSpec<'_> {
    /// Describes what the spec is checked on. An error is of code that the
    /// first state or a model depends on.
    pub fn described(
        &self,
        reader: &mut Reader<'_>,
        sources: &SourceMap,
    ) -> Result<SystemDescription, Unsupported> {
        let model = Explored::of(self.machine, &self.spec);
        let models = self.models(reader)?;
        let given = inputs(model, &self.spec.domains);
        let mut all: Vec<Input> = Vec::new();
        for (channel, input) in &given.all {
            let (id, of) = name(&models, input);
            match (all.iter_mut()).find(|one| one.id == id && one.channel == *channel) {
                Some(one) => one.values += 1,
                None => all.push(Input {
                    id,
                    channel: *channel,
                    model: of,
                    values: 1,
                }),
            }
        }
        let claims: Vec<_> = (self.spec.properties.iter())
            .map(|property| self.claim(property, reader))
            .collect();
        let of = self.of;
        let (mut called, mut places) = (Vec::new(), Vec::new());
        let whole = self.system().unwrap_or(&self.found.value);
        for (operation, at) in calls(reader, whole) {
            places.push((Kind::Call, operation.clone(), Place(Some(at))));
            called.push(operation);
        }
        called.sort();
        called.dedup();
        let [state, view, command] = model.values().map(TypeRef::clone);
        let spec = of.value.subject(of.digest.as_ref());
        let system = Described {
            fairness: Fairness::all(&spec, &self.spec, reader),
            spec,
            machine: self.found.value.subject(self.found.digest.as_ref()),
            system: (of.system.as_ref()).map(|one| one.value.subject(one.digest.as_ref())),
            semantics: SEMANTICS,
            types: model.types().to_vec(),
            state,
            view,
            command,
            initial: model.initial().clone(),
            shown: model.show(reader, model.initial())?,
            commands: model.asked()?,
            models,
            inputs: all,
            domains: given.given.into_iter().map(Domain::from).collect(),
            untried: given.missing.into_iter().chain(given.crowded).collect(),
            calls: called,
            max_depth: self.spec.depth,
            max_states: self.spec.states,
            properties: claims.into_iter().map(|claim| claim.property).collect(),
            unsupported: (self.machine.unsupported())
                .filter(|_| self.system().is_none())
                .map(|why| why.what.clone()),
        };
        let mut value = |kind, value: &Marked| {
            let at = declared(reader, &value.code, &value.name).map(|(_, at)| at);
            places.push((kind, value.named().to_owned(), Place(at)));
        };
        value(Kind::Spec, &of.value);
        value(Kind::Machine, &self.found.value);
        if let Some(system) = self.system() {
            value(Kind::System, system);
        }
        let said = (self.spec.properties.iter())
            .map(|one| (Kind::Property, &one.name, one.at))
            .chain((self.spec.fairness.iter()).map(|one| (Kind::Fairness, &one.name, one.at)));
        places.extend(said.map(|(kind, name, at)| (kind, name.clone(), at)));
        Ok(SystemDescription {
            format: FORMAT.to_owned(),
            version: VERSION,
            digest: digest(&system),
            system,
            source: Source::new(places, MachineSource::new(self.machine, sources), sources),
        })
    }

    /// The spec as a module of TLA+, with its description and the search that
    /// has its states. An error says what keeps it from being one.
    pub fn exported(
        &self,
        reader: &mut Reader<'_>,
        sources: &SourceMap,
    ) -> Result<(SystemDescription, Exported, Search), Unsupported> {
        self.module(reader, sources, export)
            .map(|(described, (exported, found))| (described, exported, found))
    }

    /// The same with the rules in place of the states, which nobody searches.
    pub fn exported_rules(
        &self,
        reader: &mut Reader<'_>,
        sources: &SourceMap,
    ) -> Result<(SystemDescription, Exported), Unsupported> {
        self.module(reader, sources, export_rules)
    }

    fn module<T>(
        &self,
        reader: &mut Reader<'_>,
        sources: &SourceMap,
        write: Write<T>,
    ) -> Result<(SystemDescription, T), Unsupported> {
        let described = self.described(reader, sources)?;
        let model = Explored::of(self.machine, &self.spec);
        let of = (self.of.value.named(), &self.spec);
        let names = |input: &Term| name(&described.system.models, input).0;
        let written = write(model, reader, of, &described.digest, &names)?;
        Ok((described, written))
    }

    /// The models that the spec gives the system, read from the value that
    /// the block keeps them in.
    fn models(&self, reader: &mut Reader<'_>) -> Result<Vec<Model>, Unsupported> {
        let of = &self.of.value;
        let name = format!("{}$models", of.named());
        let items = reader.module(&of.code).map(|module| &module.items);
        let kept = items
            .into_iter()
            .flatten()
            .find(|item| matches!(&item.kind, ItemKind::Value { name: n, .. } if *n == name));
        let Some(at) = kept.map(|item| item.span) else {
            return Ok(Vec::new());
        };
        reader.refresh();
        let unread = |term: Term, what: String| {
            let why = term.unknown().cloned();
            why.unwrap_or(Unsupported {
                what,
                at: Place(Some(at)),
            })
        };
        let fields = match reader.global(&of.code, &name, at) {
            Term::Record(fields) => fields,
            other => return Err(unread(other, "models that are no record".into())),
        };
        (fields.into_iter())
            .map(|(name, model)| match model.part_of_one().field("actions") {
                Term::Record(choices) => Ok(Model {
                    name,
                    choices: choices.into_iter().map(|(name, _)| name).collect(),
                }),
                other => Err(unread(
                    other,
                    format!("the model `{name}`, whose choices have no names to read"),
                )),
            })
            .collect()
    }
}

/// What to call an input: its constructor, and with it the choice, where the
/// constructor has the name of a service with a model.
fn name(models: &[Model], input: &Term) -> (String, Option<String>) {
    let Term::Con(con, fields) = input else {
        return (input.to_string(), None);
    };
    let field = field(&con.name);
    match &fields[..] {
        [Term::Con(choice, _)] if models.iter().any(|model| model.name == field) => {
            (format!("{}.{}", con.name, choice.name), Some(field))
        }
        _ => (con.name.clone(), None),
    }
}

/// The field with the model of a service, as the `spec` block makes it:
/// `http_client` for `HttpClient`.
fn field(service: &str) -> String {
    let mut field = String::new();
    for c in service.chars() {
        if c.is_uppercase() && field.ends_with(|c: char| c != '_') {
            field.push('_');
        }
        field.extend(c.to_lowercase());
    }
    field
}

impl From<Given> for Domain {
    fn from(given: Given) -> Self {
        Domain {
            field: given.field,
            values: given.values,
            complete: given.complete,
        }
    }
}

impl Source {
    fn new(
        places: Vec<(Kind, String, Place)>,
        rules: Option<MachineSource>,
        sources: &SourceMap,
    ) -> Self {
        let mut found = Source::default();
        for (kind, name, at) in places {
            // code of the library is in no file of the project
            let Some(at) = at.0.filter(|at| at.file != FileId::new(u32::MAX)) else {
                continue;
            };
            let file = sources.get(at.file);
            let text = || format!("{:x}", Sha256::digest(file.text.as_bytes()));
            found.files.entry(file.path.clone()).or_insert_with(text);
            found.places.push(Named {
                kind,
                name,
                file: file.path.clone(),
                range: Range::of(file, at),
            });
        }
        if let Some(rules) = rules {
            found
                .places
                .extend(rules.rules.into_iter().map(|(name, rule)| Named {
                    kind: Kind::Rule,
                    name,
                    file: rules.file.clone(),
                    range: rule.all,
                }));
            found.files.insert(rules.file, rules.digest);
        }
        found
    }
}
