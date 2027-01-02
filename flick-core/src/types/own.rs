//! Ids of modules. A module path names one module of a package, and the
//! language's modules and those of official packages have the path itself as
//! the id. A module of another package with such a path has an id of its own,
//! `Duration__own` for a project's `Duration`. Code the compiler generates is
//! parsed again, so ids are paths too.

use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::LazyLock;

use super::builtin_sources::{CORE, official_modules};
use super::builtins::STD_PRELUDE;
use crate::implicit_packages::{MOVED, STD};
use flick_backend_support::suites::OWN;

/// Ends the qualifier by which generated code reaches an official module
/// whose path is the qualifier of the package's own.
const OFFICIAL: &str = "__official";

/// The package whose module the id `path` is: an official one of this
/// compiler's release, `std` for the language's modules too.
pub fn owner_of(path: &str) -> Option<&'static str> {
    // a check asks for each import of each module; the last entry counts
    static OWNERS: LazyLock<HashMap<&str, &str>> = LazyLock::new(|| {
        (CORE.iter().map(|(module, _)| (*module, STD)))
            .chain(MOVED.iter().copied())
            .chain(official_modules())
            .chain([(STD_PRELUDE, STD)])
            .collect()
    });
    OWNERS.get(path).copied()
}

/// The id of the module `path` of a package that is not its [`owner_of`].
pub fn own_id(path: &str) -> String {
    format!("{path}{OWN}")
}

/// The official path in the id of a module of another package, and the id
/// with the path itself: `App` and `App.Sub` of `App__own.Sub`.
pub fn own_path(id: &str) -> Option<(&str, String)> {
    let (path, rest) = id.split_once(OWN)?;
    let whole = rest.is_empty() || rest.starts_with(['.', '$']);
    (whole && owner_of(path).is_some()).then(|| (path, format!("{path}{rest}")))
}

/// The qualifier of the official module `path` beside one of the package.
pub fn official_qualifier(path: &str) -> String {
    format!("{path}{OFFICIAL}")
}

/// How a source names the module `id` whatever modules its package has.
pub fn reference(id: &str) -> Cow<'_, str> {
    owner_of(id).map_or(Cow::Borrowed(id), |owner| {
        Cow::Owned(format!("{owner}.{id}"))
    })
}

/// `std.Duration` as the package and the path of the module in it.
pub fn packaged(path: &str) -> Option<(&str, &str)> {
    (path.split_once('.'))
        .filter(|(package, _)| package.starts_with(|c: char| c.is_ascii_lowercase()))
}

/// The official module a source names with its package, `std.Duration`.
pub fn official_module(path: &str) -> Option<&str> {
    packaged(path)
        .filter(|(package, module)| owner_of(module) == Some(package))
        .map(|(_, m)| m)
}

/// `text`, an id or a message, with the ids in it as sources write them:
/// `Duration` for the package's own module, `std.Duration` for the official.
pub fn written(text: &str) -> Cow<'_, str> {
    let mut out = Cow::Borrowed(text);
    for mark in [OWN, OFFICIAL] {
        let mut from = 0;
        while let Some(at) = out[from..].find(mark).map(|i| i + from) {
            let end = at + mark.len();
            let start = out[..at]
                .char_indices()
                .rev()
                .take_while(|(_, c)| is_word(*c) || *c == '.')
                .last()
                .map_or(at, |(i, _)| i);
            from = end;
            let owner = owner_of(&out[start..at]).filter(|_| !out[end..].starts_with(is_word));
            if let Some(owner) = owner {
                let text = out.to_mut();
                text.replace_range(at..end, "");
                from = at;
                if mark == OFFICIAL {
                    text.insert(start, '.');
                    text.insert_str(start, owner);
                    from += owner.len() + 1;
                }
            }
        }
    }
    out
}

/// Two type names, by module ids, that differ: where sources write both the
/// same, the official modules in them get their package.
pub fn apart(names: [String; 2]) -> [String; 2] {
    if written(&names[0]) != written(&names[1]) {
        return names;
    }
    let paths: Vec<String> = (names.iter())
        .flat_map(|name| name.split(|c: char| !(is_word(c) || c == '.')))
        .filter_map(|name| Some(name.split_once(OWN)?.0.to_owned()))
        .collect();
    names.map(|name| {
        (paths.iter()).fold(name, |name, path| {
            let mut out = String::with_capacity(name.len());
            for part in name.split_inclusive(|c: char| !(is_word(c) || c == '.')) {
                match part
                    .strip_prefix(path.as_str())
                    .filter(|rest| rest.starts_with('.'))
                {
                    Some(rest) => out.extend([&official_qualifier(path), rest]),
                    None => out.push_str(part),
                }
            }
            out
        })
    })
}

fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

#[cfg(test)]
mod tests {
    use super::{apart, official_qualifier, own_id, own_path, owner_of, packaged, written};

    #[test]
    fn messages_show_ids_as_sources_write_them() {
        let (own, official) = (own_id("Scope"), official_qualifier("Scope"));
        assert_eq!(written(&own), "Scope");
        assert_eq!(
            written(&format!("é{own}.T is not `{official}.T` or `{own}.Sub`")),
            "éScope.T is not `std.Scope.T` or `Scope.Sub`"
        );
        for other in ["my__own", "Mine__own", "Scope__owned", "Scope"] {
            assert_eq!(written(other), other);
        }
        let names = ["List Scope__own.T", "List Scope.T"].map(str::to_owned);
        let shown = apart(names).map(|name| written(&name).into_owned());
        assert_eq!(shown, ["List Scope.T", "List std.Scope.T"]);
        assert_eq!((owner_of("Scope"), owner_of("Mine")), (Some("std"), None));
        assert_eq!(packaged("std.Scope"), Some(("std", "Scope")));
        assert_eq!(
            own_path("Scope__own.Sub"),
            Some(("Scope", "Scope.Sub".into()))
        );
        assert_eq!((own_path("Scope"), own_path("Mine__own")), (None, None));
        assert_eq!(packaged("Local.Array"), None);
    }
}
