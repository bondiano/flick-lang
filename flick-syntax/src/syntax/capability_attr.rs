//! `@capability Class [when Class param, …]`: a storage capability that a
//! type whose representation typing cannot see claims, held when each listed
//! parameter has the class listed with it. `@reviewed "<package>@<version>
//! sha256:<digest>"` is the review that vouches for those claims outside the
//! built-in modules.

use super::attr::attr_parts;
use super::cst::Node;
use super::kind::SyntaxKind as K;
use super::literal::string_value;

/// The attribute name of a capability claim.
pub const TAG: &str = "capability";

/// The attribute name of the review of a type's capability claims.
pub const REVIEWED: &str = "reviewed";

/// The classes a claim names, as a source writes them.
pub const CLASSES: [&str; 3] = ["Send", "Share", "DeepImmutable"];

const USAGE: &str = "`@capability` names `Send`, `Share` or `DeepImmutable`, then maybe `when` and the class each parameter needs: `@capability Send when Send k, Send v`";

const REVIEWED_USAGE: &str = "`@reviewed` takes the package and fingerprint the contracts were checked against: `@reviewed \"pkg@1.2.0 sha256:<64 hex digits>\"`";

/// A parsed `@capability` attribute.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim<'a> {
    /// `Send`, `Share` or `DeepImmutable`.
    pub class: &'a str,
    /// Each named parameter with the class it needs, in source order.
    pub when: Vec<(&'a str, &'a str)>,
}

/// Whether `node` is an attribute named `tag`, valid or not.
pub fn is(node: &Node, text: &str, tag: &str) -> bool {
    attr_parts(node, text).is_some_and(|parts| !parts.namespaced && parts.name == tag)
}

/// Reads a `@capability` attribute: `None` for another attribute,
/// `Some(Err(..))` with why when its arguments are not a claim.
pub fn read<'a>(node: &Node, text: &'a str) -> Option<Result<Claim<'a>, String>> {
    let parts = attr_parts(node, text)?;
    if parts.namespaced || parts.name != TAG {
        return None;
    }
    let tokens: Vec<(K, &str)> = node
        .child_tokens()
        .filter(|t| t.start >= parts.name_end)
        .map(|t| (t.kind, t.text(text)))
        .collect();
    Some(claim(&tokens))
}

fn class<'a>(token: Option<&(K, &'a str)>) -> Result<&'a str, String> {
    match token {
        Some(&(K::Con, name)) if CLASSES.contains(&name) => Ok(name),
        Some(&(K::Con | K::Ident, name)) => Err(format!(
            "`@capability` claims `Send`, `Share` or `DeepImmutable`, not `{name}`"
        )),
        _ => Err(USAGE.to_owned()),
    }
}

fn claim<'a>(tokens: &[(K, &'a str)]) -> Result<Claim<'a>, String> {
    let class_of_claim = class(tokens.first())?;
    let when = match &tokens[1..] {
        [] => Vec::new(),
        [(K::Ident, "when"), conditions @ ..] => conditions_of(conditions)?,
        _ => return Err(USAGE.to_owned()),
    };
    Ok(Claim {
        class: class_of_claim,
        when,
    })
}

/// `Class param, Class param, …`, each parameter once.
fn conditions_of<'a>(mut rest: &[(K, &'a str)]) -> Result<Vec<(&'a str, &'a str)>, String> {
    if rest.is_empty() {
        return Err("`when` lists the class each parameter needs: `when Send a`".to_owned());
    }
    let mut out: Vec<(&str, &str)> = Vec::new();
    loop {
        let needed = class(rest.first())?;
        let Some(&(K::Ident, param)) = rest.get(1) else {
            return Err(format!(
                "`when` names a parameter of the type after `{needed}`: `when {needed} a`"
            ));
        };
        if out.iter().any(|&(p, _)| p == param) {
            return Err(format!("`when` lists `{param}` twice"));
        }
        out.push((param, needed));
        rest = &rest[2..];
        match rest {
            [] => return Ok(out),
            [(K::Comma, _)] => return Err("a `when` list does not end with a comma".to_owned()),
            [(K::Comma, _), more @ ..] => rest = more,
            _ => {
                return Err(
                    "commas separate the conditions of `when`: `when Send k, Send v`".to_owned(),
                );
            }
        }
    }
}

/// Reads a `@reviewed` attribute: `None` for another attribute,
/// `Some(Err(..))` when its argument is not one package and fingerprint.
pub fn reviewed(node: &Node, text: &str) -> Option<Result<String, &'static str>> {
    let parts = attr_parts(node, text)?;
    if parts.namespaced || parts.name != REVIEWED {
        return None;
    }
    let mut args = node.child_tokens().filter(|t| t.start >= parts.name_end);
    let value = match (args.next(), args.next()) {
        (Some(arg), None) if arg.kind == K::String => string_value(arg.text(text)),
        _ => return Some(Err(REVIEWED_USAGE)),
    };
    Some(if is_fingerprint(&value) {
        Ok(value)
    } else {
        Err(REVIEWED_USAGE)
    })
}

/// `<package>@<version> sha256:<64 lowercase hex digits>`.
fn is_fingerprint(value: &str) -> bool {
    let mut words = value.split_whitespace();
    let (Some(provenance), Some(digest), None) = (words.next(), words.next(), words.next()) else {
        return false;
    };
    let versioned = provenance
        .rsplit_once('@')
        .is_some_and(|(package, version)| !package.is_empty() && !version.is_empty());
    let hex = digest.strip_prefix("sha256:").is_some_and(|hex| {
        hex.len() == 64
            && hex
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    });
    versioned && hex
}

#[cfg(test)]
#[path = "capability_attr_tests.rs"]
mod tests;
