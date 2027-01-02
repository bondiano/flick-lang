//! What `flick prove --against` says, as text and as an event: both write one
//! value (`docs/formal/revision-comparison.md`).

use std::fmt;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::render::SCHEMA_VERSION;
use flick_core::logic::{DOMAIN_V2, contract};
use flick_core::project::comparison::{
    Compared, Gives, Obligations, Outcome, Reason, Refusal, Shows, Side, Status, Witness, overall,
};
use flick_core::source::{SourceMap, Span};
use serde::{Serialize, Serializer};
use serde_json::Value;

use crate::command::{plural, slashed};
use crate::toolchain::COMPILER;

/// How many functions a sentence of the text names.
const NAMED: usize = 5;

pub struct Comparison<'a> {
    revision: &'a str,
    commit: &'a str,
    candidate: Candidate,
    scope: Scope,
    pub outcome: Outcome,
    /// Why there is no function to compare.
    reason: Option<Reason>,
    functions: Vec<Compared>,
    /// Of the baseline and of the candidate, where they have no error.
    sources: [Option<&'a SourceMap>; 2],
}

impl<'a> Comparison<'a> {
    /// `baseline` is what the user named the commit by, and its hash.
    pub fn new(
        (revision, commit): (&'a str, &'a str),
        candidate: Candidate,
        scope: Scope,
        functions: Vec<Compared>,
        sources: [Option<&'a SourceMap>; 2],
    ) -> Self {
        let reason = functions.is_empty().then_some(match sources {
            [None, _] => Reason::BaselineBroken,
            [_, None] => Reason::CandidateBroken,
            _ => Reason::EmptySelection,
        });
        Self {
            revision,
            commit,
            candidate,
            scope,
            outcome: overall(&functions),
            reason,
            functions,
            sources,
        }
    }

    fn count(&self, outcome: Outcome) -> usize {
        (self.functions.iter())
            .filter(|f| f.outcome == outcome)
            .count()
    }

    pub fn listed(&self) -> impl Iterator<Item = &Compared> {
        (self.functions.iter()).filter(|f| f.outcome != Outcome::Unchanged)
    }

    /// The file, line and column of a place in the sources of `side`.
    fn place(&self, side: Side, span: Span) -> Option<(&'a str, u32, u32)> {
        let [old, new] = self.sources;
        let sources = match side {
            Side::Baseline => old,
            Side::Candidate => new,
        };
        let file = sources?.get(span.file);
        let (line, column) = file.line_col(span.start);
        Some((&file.path, line + 1, column + 1))
    }
}

impl fmt::Display for Comparison<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Comparing with {}", self.commit)?;
        if self.revision != self.commit {
            write!(f, " ({})", self.revision)?;
        }
        let changes = if self.candidate.dirty {
            "local"
        } else {
            "no local"
        };
        writeln!(f, ", the working tree has {changes} changes")?;

        let listed: Vec<&Compared> = self.listed().collect();
        for functions in listed.chunk_by(|a, b| a.module == b.module) {
            writeln!(f, "\n{}", functions[0].module)?;
            let widths = functions.iter().map(|c| c.name.chars().count());
            let width = widths.max().unwrap_or_default();
            for function in functions {
                let line = format!("  {:<12}{:<width$}", function.outcome.word(), function.name);
                let Some(detail) = detail(function) else {
                    writeln!(f, "{}", line.trim_end())?;
                    continue;
                };
                writeln!(f, "{line}   {detail}")?;
                let refusal = function.refusal.as_ref();
                let place = refusal.and_then(|r| self.place(r.side, r.place?));
                if let Some((file, line, column)) = place {
                    writeln!(f, "{:1$}{file}:{line}:{column}", "", 19 + width)?;
                }
            }
        }

        let unchanged = self.count(Outcome::Unchanged);
        let selected = plural(self.functions.len(), "function");
        let affected = listed.len();
        writeln!(
            f,
            "\n{selected} selected: {affected} affected, {unchanged} unchanged"
        )?;
        let counts: Vec<String> = (COUNTED[1..].iter())
            .map(|outcome| (self.count(*outcome), outcome.word()))
            .filter(|(count, _)| *count > 0)
            .map(|(count, word)| format!("{count} {word}"))
            .collect();
        if !counts.is_empty() {
            writeln!(f, "{}", counts.join(", "))?;
        }
        writeln!(f, "{}", self.conclusion(&listed))
    }
}

/// In the order both reports count them.
const COUNTED: [Outcome; 5] = [
    Outcome::Unchanged,
    Outcome::Preserved,
    Outcome::Changed,
    Outcome::Incomplete,
    Outcome::Added,
];

impl Comparison<'_> {
    fn conclusion(&self, listed: &[&Compared]) -> String {
        if let Some(reason) = self.reason {
            return format!("Not a full comparison: {}.", about(reason));
        }
        let several = listed.iter().any(|c| c.module != listed[0].module);
        let name = |c: &Compared| {
            if several {
                format!("`{}.{}`", c.module, c.name)
            } else {
                format!("`{}`", c.name)
            }
        };
        let of = |outcome| listed.iter().filter(move |c| c.outcome == outcome);
        let mut out = Vec::new();
        let changed: Vec<String> = of(Outcome::Changed)
            .map(|c| format!("{} {}", name(c), c.reason.map_or("", consequence)))
            .collect();
        if !changed.is_empty() {
            out.push(format!("Changed: {}.", some(&changed)));
        }
        let open: Vec<String> = of(Outcome::Incomplete).map(|c| name(c)).collect();
        if !open.is_empty() {
            let were = if open.len() == 1 { "was" } else { "were" };
            out.push(format!(
                "Not a full comparison: {} {were} not compared.",
                some(&open)
            ));
        }
        if out.is_empty() {
            out.push(if of(Outcome::Preserved).next().is_some() {
                "Preserved: each pair gives the same value on every input the baseline allowed."
                    .to_owned()
            } else {
                "Preserved: no function of the baseline is affected.".to_owned()
            });
        }
        out.join(" ")
    }
}

/// The first of `names`, and how many more there are.
fn some(names: &[String]) -> String {
    match names.len().checked_sub(NAMED) {
        None | Some(0) => names.join(", "),
        Some(more) => format!("{} and {more} more", names[..NAMED].join(", ")),
    }
}

/// What the callers of a changed function find.
fn consequence(reason: Reason) -> &'static str {
    match reason {
        Reason::Own => "breaks its contract",
        Reason::Domain => "allows less",
        Reason::Guarantee => "promises less",
        Reason::Removed => "is gone",
        Reason::NoLongerExposed => "is no longer exposed",
        Reason::Signature => "has another signature",
        _ => "gives another result",
    }
}

/// A reason that is no result of an obligation.
fn about(reason: Reason) -> &'static str {
    match reason {
        Reason::NoLongerExposed => "no longer exposed",
        Reason::Signature => "another signature",
        Reason::BaselineBroken => "the baseline has errors",
        Reason::CandidateBroken => "the working tree has errors",
        Reason::DependencyNotIsolated => {
            "it reaches an installed package, and the baseline asks for other packages"
        }
        Reason::EmptySelection => "no function is selected",
        _ => reason.word(),
    }
}

/// What follows the name of a function in the text.
pub fn detail(function: &Compared) -> Option<String> {
    let Some(reason) = function.reason else {
        let wider = function.wider.as_deref()?;
        return Some(format!(
            "it also allows {}, where nothing is compared",
            named(wider)
        ));
    };
    let all = function.obligations.map(Obligations::all);
    let of = |wanted: Status| -> &'static str {
        let mut all = all.iter().flatten();
        all.find(|(_, status)| *status == wanted)
            .map_or("", |(name, _)| *name)
    };
    Some(match (reason, &function.witness, &function.refusal) {
        (_, Some(Witness { arguments, shows }), _) => {
            let at = if arguments.is_empty() {
                String::new()
            } else {
                format!("at {} ", named(arguments))
            };
            format!("{}: {at}{}", reason.word(), shown(reason, shows))
        }
        (Reason::OutsideFragment, _, Some(Refusal { why, .. })) => {
            // a body that is refused is why its contract is
            let body = function
                .obligations
                .is_some_and(|o| o.body == Status::Refused);
            let name = if body { "body" } else { of(Status::Refused) };
            format!("{name}: outside the fragment: {why}")
        }
        (Reason::EmptyDomain, ..) => "own: no input meets what the baseline requires".to_owned(),
        (Reason::Unproved, ..) => {
            format!(
                "{}: neither a proof nor an input that refutes it was found",
                of(Status::Unproved)
            )
        }
        (Reason::Exhausted, ..) => format!("{}: the budget ran out", of(Status::Exhausted)),
        (Reason::InvalidCertificate, ..) => format!(
            "{}: the checker rejected the proof that was found: this is a fault of Flick, please report it",
            of(Status::Invalid)
        ),
        _ => about(reason).to_owned(),
    })
}

fn named(arguments: &[(String, contract::Value)]) -> String {
    let arguments: Vec<String> = (arguments.iter())
        .map(|(name, value)| format!("{name} = {value}"))
        .collect();
    arguments.join(", ")
}

/// What is wrong there.
fn shown(reason: Reason, shows: &Shows) -> String {
    let (baseline, candidate) = match shows {
        Shows::Input => return "the input was allowed and is not any more".to_owned(),
        Shows::Contract(result) => {
            return format!("the contract now also allows the result {result}");
        }
        Shows::Behavior {
            baseline,
            candidate,
        } => (baseline, candidate),
    };
    match (reason, baseline, candidate) {
        (Reason::Own, _, Gives::Value(value)) => {
            format!("it gives {value}, which its contract does not allow")
        }
        (Reason::Own, Gives::Value(value), _) => {
            format!("the baseline gave {value}, which its contract does not allow")
        }
        (Reason::Own, Gives::Nothing, _) => "an `Int` left its range in the baseline".to_owned(),
        (_, Gives::Value(old), Gives::Value(new)) => format!("it gave {old} and gives {new}"),
        (_, Gives::Value(old), _) => format!("it gave {old}, and an `Int` leaves its range"),
        _ => "an `Int` leaves its range".to_owned(),
    }
}

#[derive(Serialize)]
#[serde(rename_all = "kebab-case")]
struct Event<'a> {
    schema_version: u32,
    #[serde(rename = "type")]
    kind: &'static str,
    compiler: &'static str,
    /// The rules of the proofs: another version of them has another name.
    domain: &'static str,
    baseline: Baseline<'a>,
    candidate: &'a Candidate,
    scope: &'a Scope,
    outcome: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<&'static str>,
    selected: usize,
    counts: Fields<usize>,
    functions: Vec<Function<'a>>,
}

#[derive(Serialize)]
struct Baseline<'a> {
    revision: &'a str,
    commit: &'a str,
}

/// The working tree, as it was when it was compared.
#[derive(Serialize)]
pub struct Candidate {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub commit: Option<String>,
    pub dirty: bool,
    /// Of the files the comparison read.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub digest: Option<String>,
}

/// What the command was asked to compare.
#[derive(Serialize)]
pub struct Scope {
    /// From the top of the repository.
    project: String,
    /// From the project, or none for all of it.
    paths: Vec<String>,
}

impl Scope {
    pub fn new(project: &Path, paths: &[PathBuf]) -> Self {
        // the project itself has no name from there
        let named = |path: &Path| match slashed(path) {
            path if path.is_empty() => ".".to_owned(),
            path => path,
        };
        Self {
            project: named(project),
            paths: paths.iter().map(|path| named(path)).collect(),
        }
    }
}

#[derive(Serialize)]
#[serde(rename_all = "kebab-case")]
struct Function<'a> {
    module: &'a str,
    name: &'a str,
    outcome: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    obligations: Option<Fields<&'static str>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    counterexample: Option<Counterexample>,
    /// Arguments that only the candidate allows.
    #[serde(skip_serializing_if = "Option::is_none")]
    also_allows: Option<Fields<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    at: Option<Place<'a>>,
}

#[derive(Serialize)]
struct Counterexample {
    kind: &'static str,
    arguments: Fields<String>,
    /// One that the contract of the candidate allows.
    #[serde(skip_serializing_if = "Option::is_none")]
    result: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    baseline: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    candidate: Option<Value>,
}

#[derive(Serialize)]
struct Place<'a> {
    revision: &'static str,
    file: &'a str,
    line: u32,
    column: u32,
}

/// An object whose fields keep their order.
struct Fields<T>(Vec<(String, T)>);

impl<T: Serialize> Serialize for Fields<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_map(self.0.iter().map(|(name, value)| (name, value)))
    }
}

impl Comparison<'_> {
    /// The event of `--diagnostics json`, on one line.
    pub fn event(&self) -> String {
        serde_json::to_string(&self.event_data()).expect("a comparison serializes")
    }

    /// The same evidence can be nested in a release report.
    pub fn event_data(&self) -> impl Serialize + '_ {
        let counts = COUNTED.map(|outcome| (outcome.word().to_owned(), self.count(outcome)));
        Event {
            schema_version: SCHEMA_VERSION,
            kind: "comparison",
            compiler: COMPILER,
            domain: DOMAIN_V2,
            baseline: Baseline {
                revision: self.revision,
                commit: self.commit,
            },
            candidate: &self.candidate,
            scope: &self.scope,
            outcome: self.outcome.word(),
            reason: self.reason.map(Reason::word),
            selected: self.functions.len(),
            counts: Fields(counts.into()),
            functions: self.listed().map(|c| self.function(c)).collect(),
        }
    }

    fn function<'c>(&'c self, function: &'c Compared) -> Function<'c> {
        let obligations = function.obligations.map(|obligations| {
            let word = |(name, status): (&str, Status)| (name.to_owned(), status.word());
            Fields(obligations.all().map(word).into())
        });
        Function {
            module: &function.module,
            name: &function.name,
            outcome: function.outcome.word(),
            reason: function.reason.map(Reason::word),
            obligations,
            counterexample: function.witness.as_ref().map(counterexample),
            also_allows: function.wider.as_deref().map(arguments),
            detail: function.refusal.as_ref().map(|refusal| &*refusal.why),
            at: (function.refusal.as_ref()).and_then(|r| self.file(r.side, r.place?)),
        }
    }

    fn file(&self, side: Side, span: Span) -> Option<Place<'_>> {
        let (file, line, column) = self.place(side, span)?;
        // `revision` says it
        let bare = file.strip_prefix(self.revision);
        let bare = bare.and_then(|file| file.strip_prefix(':'));
        Some(Place {
            revision: side.word(),
            file: bare.filter(|_| side == Side::Baseline).unwrap_or(file),
            line,
            column,
        })
    }
}

fn arguments(all: &[(String, contract::Value)]) -> Fields<String> {
    let argument = |(name, value): &(String, _)| (name.clone(), ToString::to_string(value));
    Fields(all.iter().map(argument).collect())
}

fn counterexample(witness: &Witness) -> Counterexample {
    let gives = |gives: &Gives| match gives {
        Gives::Unknown => None,
        Gives::Nothing => Some(Value::Null),
        Gives::Value(value) => Some(Value::String(value.to_string())),
    };
    let (kind, result, [baseline, candidate]) = match &witness.shows {
        Shows::Behavior {
            baseline,
            candidate,
        } => ("behavior", None, [baseline, candidate].map(gives)),
        Shows::Input => ("input", None, [None, None]),
        Shows::Contract(result) => ("contract", Some(result.to_string()), [None, None]),
    };
    Counterexample {
        kind,
        arguments: arguments(&witness.arguments),
        result,
        baseline,
        candidate,
    }
}
