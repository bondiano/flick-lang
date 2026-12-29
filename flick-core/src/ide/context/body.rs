//! What the body of one definition requires where it runs, and what takes a
//! requirement before it leaves: the types the checker gave each name there,
//! and the handlers written around it.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::reader::Reader;
use super::{Definition, Effect, EffectKind, EffectRow, Name, NameKind};
use crate::ide::Ide;
use crate::project::Analyzed;
use crate::types::Range;

/// What takes a service or an error out of the row of the code in it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum HandledBy {
    Catch,
    Try,
    Provide,
    /// `result { … }`, whose errors are its value.
    Result,
    Scope,
    /// A function that takes the task or the callback and requires less.
    Call,
}

#[derive(Debug)]
pub(super) struct Handler {
    pub by: HandledBy,
    /// Its keyword, or the function called.
    pub at: Range,
    /// The code it is around.
    pub body: Range,
    /// What it names, and whether it leaves nothing of it.
    pub named: Vec<(Effect, bool)>,
    pub every_error: bool,
}

impl Handler {
    fn takes(&self, effect: &Effect) -> bool {
        self.every_error && effect.kind == EffectKind::Error
            || self.named.iter().any(|(e, whole)| *whole && e == effect)
    }
}

/// A name that needs a service or fails with an error where it is written.
#[derive(Debug)]
pub(super) struct Site {
    pub at: Range,
    pub name: Name,
    pub needs: Vec<Effect>,
    /// Those of a callback or a task it is given, which are somebody else's.
    pub relayed: Vec<Effect>,
}

/// A place whose requirements come from somewhere the tables do not tell.
#[derive(Debug)]
pub(super) struct Hole {
    pub at: Range,
    /// As the source writes it.
    pub name: String,
    /// `None` when nothing is known of them.
    pub row: Option<EffectRow>,
}

#[derive(Debug, Default)]
pub(super) struct Body {
    /// In source order, as the others.
    pub sites: Vec<Site>,
    pub handlers: Vec<Handler>,
    pub holes: Vec<Hole>,
}

impl Body {
    pub fn of(ide: &Ide<'_>, m: &Analyzed, definition: &Definition) -> Self {
        let mut body = Reader::read(ide, m, definition);
        if !definition.broken
            && let Some(row) = ide.row(&definition.name)
            && row != EffectRow::Unknown
        {
            body.settle(&row);
        }
        body
    }

    /// What takes `effect` at `at` before it leaves the definition.
    pub fn taken(&self, at: Range, effect: &Effect) -> Option<&Handler> {
        (self.handlers.iter())
            .filter(|h| h.body.0 <= at.0 && at.1 <= h.body.1 && h.takes(effect))
            .min_by_key(|h| h.body.1 - h.body.0)
    }

    /// The names that need `effect`, handled here or not.
    pub fn needing(&self, effect: &Effect) -> impl Iterator<Item = &Site> {
        (self.sites.iter()).filter(|s| s.needs.contains(effect) && !s.relayed.contains(effect))
    }

    /// Those whose need of it leaves the definition.
    pub fn bringing(&self, effect: &Effect) -> impl Iterator<Item = &Site> {
        self.needing(effect)
            .filter(|s| self.taken(s.at, effect).is_none())
    }

    /// Everything that may leave the definition by what is written in it.
    pub fn leaving(&self) -> BTreeSet<Effect> {
        let sites = (self.sites.iter()).flat_map(|s| s.needs.iter().map(move |e| (s.at, e)));
        let holes = (self.holes.iter())
            .flat_map(|h| h.row.iter().flat_map(EffectRow::effects).map(|e| (h.at, e)));
        sites
            .map(|(at, e)| (at, e.clone()))
            .chain(holes)
            .filter(|(at, e)| self.taken(*at, e).is_none())
            .map(|(_, e)| e)
            .collect()
    }

    /// The effects `handler` is the one to take, and whether it takes all of
    /// each: those it names, and those the code in it is known to need.
    pub fn handled(&self, handler: &Handler) -> Vec<(Effect, bool)> {
        let met = (self.sites.iter())
            .flat_map(|s| s.needs.iter().map(move |e| (s.at, e)))
            .filter(|(at, e)| {
                (self.taken(*at, e)).is_some_and(|h| (h.by, h.at) == (handler.by, handler.at))
            })
            .map(|(_, e)| (e.clone(), true));
        // of a call and a `scope`, only what is there to take
        let named = (handler.named.iter())
            .filter(|_| !matches!(handler.by, HandledBy::Call | HandledBy::Scope))
            .cloned();
        let all: BTreeMap<Effect, bool> = named.chain(met).collect();
        all.into_iter().collect()
    }

    /// An arm may take every value of an error by patterns this module does
    /// not follow: then the checked row, `row`, is without it.
    fn settle(&mut self, row: &EffectRow) {
        for i in 0..self.handlers.len() {
            let at = self.handlers[i].at;
            let whole: Vec<bool> = (self.handlers[i].named.iter())
                .map(|(e, whole)| *whole || !row.names(e) && self.taken(at, e).is_none())
                .collect();
            for ((_, old), new) in self.handlers[i].named.iter_mut().zip(whole) {
                *old = new;
            }
        }
    }
}

/// The service of an operation, `Mail.send` of `App.Mail`.
pub(super) fn service_of(name: &Name) -> Option<Effect> {
    let (service, _) = name.name.rsplit_once('.')?;
    let label = format!("{}.{service}", name.module);
    (name.kind == NameKind::Operation).then(|| Effect::new(EffectKind::Service, &label))
}
