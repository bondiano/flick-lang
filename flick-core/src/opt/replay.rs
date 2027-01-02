//! Whether two runs of the release optimizer made the same search.
//!
//! A [`Replay`] is the record of one run on one module. It is the same whenever
//! the request and the policy are, whatever the order of a map, what an earlier
//! module left in memory and how fast the machine is. So two records of one
//! request tell an engine that only got faster from a search that changed.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use flick_backend_support::dict_norm::ModuleSliceLookup;
use flick_backend_support::opt::eval::{EvalConfig, PrimitiveEval};
use flick_backend_support::opt::{
    InlineCost, OptimizeContext, OptimizeTelemetryReport, arity, names_only,
    optimize_with_telemetry,
};
use flick_ir::LangItem;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::codegen::Known;
use crate::ir::identity::{ManifestHash, SemanticRef};
use crate::ir::{Module, lang_items};

/// The record of one run of the optimizer on one module.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct Replay {
    /// The digest of the module and of the program around it.
    pub request: String,
    /// The target's rules and costs, by a name that changes with them.
    pub policy: String,
    pub limits: BTreeMap<String, u64>,
    /// What each pass decided, in the order it did.
    pub decisions: BTreeMap<String, Vec<Value>>,
    /// What was charged to the limits that a module shares.
    pub work: BTreeMap<String, u64>,
    /// How often each limit or refusal stopped the search. Empty when all that
    /// was tried was done.
    pub stopped: BTreeMap<String, u64>,
    /// The digest of the module it left.
    pub output: String,
}

/// What the optimizer is given besides the program. It chooses nothing at random.
#[derive(Clone, Copy)]
pub struct ReplayPolicy<'a> {
    /// A name that changes with the rules and the costs of the target.
    pub name: &'a str,
    pub eval: EvalConfig,
    pub primitives: &'a dyn PrimitiveEval,
    pub cost: &'a dyn InlineCost,
}

/// A program whose modules are optimized one by one, each with its record.
pub struct ReplayProgram<'a> {
    modules: BTreeMap<&'a str, &'a Module>,
    all: &'a [Module],
    lang: Vec<LangItem>,
    digest: String,
}

impl<'a> ReplayProgram<'a> {
    /// The order of the modules means nothing.
    ///
    /// shortcut: an edit of any module is another request, narrow it to the code
    /// a module reaches when records are kept between edits
    ///
    /// # Panics
    ///
    /// Two modules with one name.
    #[must_use]
    pub fn new(all: &'a [Module]) -> Self {
        let modules: BTreeMap<_, _> = (all.iter()).map(|ir| (ir.name.as_str(), ir)).collect();
        assert_eq!(modules.len(), all.len(), "two modules with one name");
        let lang = lang_items();
        // module by module, since the code of all built-in modules is large
        let code: Vec<_> = (modules.iter())
            .map(|(name, ir)| (*name, digest(ir)))
            .collect();
        Self {
            digest: digest(&(code, &lang)),
            modules,
            all,
            lang,
        }
    }

    /// Optimizes `module` as a release build does.
    ///
    /// # Panics
    ///
    /// A module that is not in the program.
    #[must_use]
    pub fn optimize(&self, module: &str, policy: &ReplayPolicy<'_>) -> (Module, Replay) {
        let exports = |owner: &str, name: &str| {
            let of = |ir: &&Module| ir.exports.values.iter().any(|value| value.name == name);
            self.modules.get(owner).is_some_and(of)
        };
        let input = self.modules[module];
        let exported = |name: &str| {
            let prefixes = &input.initialization.prefixes;
            exports(module, name)
                || input.exports.host.iter().any(|host| host.name == name)
                || (prefixes.iter()).any(|prefix| prefix.bindings.iter().any(|n| n == name))
        };
        let of = |owner: &str, name: &str, seen: &dyn Fn(&str) -> bool| {
            names_only(self.modules.get(owner)?, name, seen)
        };
        let arity_of = |owner: &str, name: &str| {
            let items = &self.modules.get(owner)?.items;
            (items.iter().filter_map(arity)).find_map(|(n, arity)| (n == name).then_some(arity))
        };
        let own: Vec<_> = (self.all.iter())
            .filter(|ir| !ir.builtin)
            .map(|ir| ir.name.as_str())
            .collect();
        let ctx = OptimizeContext {
            exported: &exported,
            generics: &|owner: &str, name: &str| of(owner, name, &|name| exports(owner, name)),
            definitions: &|owner: &str, name: &str| of(owner, name, &|_| true),
            arity: &arity_of,
            lang: &Known::of_program(&self.lang, &own),
            builtin: &|owner| self.modules.get(owner).is_some_and(|ir| ir.builtin),
            eval_config: &policy.eval,
            primitives: policy.primitives,
            inline_cost: policy.cost,
            instances: &ModuleSliceLookup::new(self.all, module, exports),
            spans: &|_| {},
        };
        let mut output = input.clone();
        let report = optimize_with_telemetry(&mut output, &ctx);
        let request = digest(&(module, &self.digest));
        let replay = Replay::new(request, policy.name, &ctx, &report, &output);
        (output, replay)
    }
}

fn digest(value: &impl Serialize) -> String {
    let bytes = serde_json::to_vec(value).expect("the IR is written as JSON");
    SemanticRef::from(ManifestHash::from_payload(&bytes)).to_string()
}

impl Replay {
    fn new(
        request: String,
        policy: &str,
        ctx: &OptimizeContext<'_>,
        report: &OptimizeTelemetryReport,
        output: &Module,
    ) -> Self {
        let named = |counts: &[(&str, u64)]| {
            let counts = counts.iter().map(|&(name, count)| (name.to_owned(), count));
            counts.collect::<BTreeMap<_, _>>()
        };
        let telemetry = &report.telemetry;
        let bounds = telemetry.bounds.iter().map(|rewrite| {
            json!({ "module": rewrite.module, "before": rewrite.before, "after": rewrite.after })
        });
        let list = |mut report: Value| match report["decisions"].take() {
            Value::Array(decisions) => decisions,
            _ => Vec::new(),
        };
        let mut stopped = named(&report.report.counters());
        stopped.retain(|name, count| *count > 0 && name.contains("stopped"));
        Self {
            request,
            policy: policy.to_owned(),
            limits: named(&ctx.limits()),
            decisions: BTreeMap::from([
                ("inline".into(), list(telemetry.inline.to_json())),
                ("evaluate".into(), list(telemetry.eval.to_json())),
                ("fuse".into(), list(telemetry.fusion.to_json())),
                ("bounds".into(), bounds.collect()),
            ]),
            work: named(&report.work()),
            stopped,
            output: digest(output),
        }
    }

    /// What this run shows about the optimizer that made it, when `reference`
    /// is from the one before the change.
    #[must_use]
    pub fn against(&self, reference: &Self) -> ReplayVerdict {
        if self.request != reference.request {
            return ReplayVerdict::OtherRequest;
        }
        let mut changes = Vec::new();
        if self.policy != reference.policy {
            changes.push(format!("policy: {} -> {}", reference.policy, self.policy));
        }
        changes.extend(counts("limit", &reference.limits, &self.limits));
        let passes: BTreeSet<_> = (reference.decisions.keys())
            .chain(self.decisions.keys())
            .collect();
        for pass in passes {
            let of = |run: &Self| run.decisions.get(pass).cloned().unwrap_or_default();
            changes.extend(first_difference(pass, &of(reference), &of(self)));
        }
        changes.extend(counts("work", &reference.work, &self.work));
        changes.extend(counts("outcome", &reference.stopped, &self.stopped));
        if !changes.is_empty() {
            ReplayVerdict::Policy(changes)
        } else if self.output == reference.output {
            ReplayVerdict::Equal
        } else {
            ReplayVerdict::Unrecorded
        }
    }
}

/// What a run shows when it is held against the run of the reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReplayVerdict {
    /// The same search with the same result: the change is one of the engine.
    Equal,
    /// The programs differ, so nothing follows.
    OtherRequest,
    /// Another search, by what differs. It is a change of policy, or a rewrite
    /// that the reference cannot make.
    Policy(Vec<String>),
    /// The records agree and the modules do not: a pass that records no
    /// decisions did something else.
    Unrecorded,
}

impl fmt::Display for ReplayVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Equal => f.write_str("the same search"),
            Self::OtherRequest => f.write_str("another request: nothing to compare"),
            Self::Policy(changes) => write!(f, "another search: {}", changes.join("; ")),
            Self::Unrecorded => f.write_str("another module, by a pass that records no decisions"),
        }
    }
}

fn counts<'a>(
    of: &'a str,
    reference: &'a BTreeMap<String, u64>,
    candidate: &'a BTreeMap<String, u64>,
) -> impl Iterator<Item = String> + 'a {
    let names: BTreeSet<_> = reference.keys().chain(candidate.keys()).collect();
    names.into_iter().filter_map(move |name| {
        let count = |counts: &BTreeMap<String, u64>| counts.get(name).copied().unwrap_or(0);
        let (before, after) = (count(reference), count(candidate));
        (before != after).then(|| format!("{of} `{name}`: {before} -> {after}"))
    })
}

/// Where two lists of decisions part. What follows is another search anyway.
fn first_difference(pass: &str, reference: &[Value], candidate: &[Value]) -> Option<String> {
    let at = (0..reference.len().max(candidate.len()))
        .find(|&at| reference.get(at) != candidate.get(at))?;
    let show = |run: &[Value]| {
        run.get(at)
            .map_or_else(|| "nothing".into(), Value::to_string)
    };
    let (before, after) = (show(reference), show(candidate));
    Some(format!("decision {at} of `{pass}`: {before} -> {after}"))
}
