//! `[package]`, `[host]` and `[plugins]` of `flick.toml`.

use std::collections::{BTreeMap, BTreeSet};
use std::ops;

use fln_literals::is_valid_module_name;
use serde::Deserialize;
use toml::Spanned;

use super::dependency::is_sha256;
use super::{Grants, HostConfig, Package};
use crate::diagnostics::{Diagnostic, codes};
use crate::plugin::metadata::is_watched;
use crate::plugin::reach::{inside, net_endpoint};
use crate::source::Span;
use crate::syntax::when;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct RawPackage {
    name: String,
    version: String,
    flick: Option<String>,
    roles: Option<u32>,
    plugin: Option<String>,
    #[serde(rename = "plugin-source")]
    plugin_source: Option<String>,
    #[serde(rename = "plugin-sha256")]
    plugin_sha256: Option<String>,
    #[serde(rename = "vm-plugin")]
    vm_plugin: Option<String>,
    #[serde(default)]
    load: Vec<String>,
    #[serde(default)]
    hooks: Vec<String>,
    #[serde(default)]
    watch: Vec<String>,
    when: Option<Spanned<String>>,
    #[serde(default)]
    abi: BTreeMap<Spanned<String>, Spanned<String>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct RawHost {
    name: Spanned<String>,
    backend: Spanned<String>,
    requires: Option<Spanned<String>>,
    #[serde(default)]
    tags: Vec<Spanned<String>>,
    #[serde(default, rename = "unsupported-constructors")]
    unsupported_constructors: Vec<Spanned<String>>,
}

fn validate_plugin(
    plugin: Option<&str>,
    plugin_source: Option<&str>,
    plugin_sha256: Option<&str>,
    vm_plugin: Option<&str>,
    at: Span,
) -> Result<(), Diagnostic> {
    let error = |message: String| Diagnostic::error(codes::P032, message, at);
    if let Some(dir) = vm_plugin
        && !inside(dir)
    {
        return Err(error(format!(
            "`vm-plugin = \"{dir}\"` must be a directory inside the package, without `..`"
        )));
    }
    // a fetched library names a file of its own, not one beside it
    if let Some(plugin) = plugin
        && !inside(plugin)
    {
        return Err(error(format!(
            "`plugin = \"{plugin}\"` must be a path inside the package, without `..`"
        )));
    }
    if (plugin_source.is_some() || plugin_sha256.is_some()) && plugin.is_none() {
        return Err(error(
            "plugin-source and plugin-sha256 require a plugin component path".into(),
        ));
    }
    if let Some(source) = plugin_source
        && source != "."
        && !inside(source)
    {
        return Err(error(format!(
            "plugin-source must name a project inside this package, found {source}"
        )));
    }
    if let Some(digest) = plugin_sha256
        && !is_sha256(digest)
    {
        return Err(error(
            "plugin-sha256 must contain 64 hexadecimal digits".into(),
        ));
    }
    Ok(())
}

/// `[package]`, with a `flick` requirement that parses as one.
pub(super) fn package(
    raw: Spanned<RawPackage>,
    at: Span,
    text: &str,
    span: &dyn Fn(ops::Range<usize>) -> Span,
) -> Result<Package, Diagnostic> {
    let RawPackage {
        name,
        version,
        flick,
        roles,
        plugin,
        plugin_source,
        plugin_sha256,
        vm_plugin,
        load,
        hooks,
        watch,
        when: raw_when,
        abi: raw_abi,
    } = raw.into_inner();
    let error = |message: String| Diagnostic::error(codes::P032, message, at);
    semver::Version::parse(&version).map_err(|e| {
        error(format!(
            "`version = \"{version}\"` is not a semver version: {e}"
        ))
    })?;
    if let Some(flick) = &flick
        && let Err(e) = semver::VersionReq::parse(flick)
    {
        let message = format!("`flick = \"{flick}\"` is not a version requirement: {e}");
        return Err(error(message));
    }
    validate_plugin(
        plugin.as_deref(),
        plugin_source.as_deref(),
        plugin_sha256.as_deref(),
        vm_plugin.as_deref(),
        at,
    )?;
    if !load.is_empty() && plugin.is_none() {
        return Err(error(
            "`load` needs the `plugin` that loads the files".into(),
        ));
    }
    if !hooks.is_empty() && plugin.is_none() {
        return Err(error(
            "`hooks` needs the `plugin` that takes part in them".into(),
        ));
    }
    if !watch.is_empty() && plugin.is_none() {
        return Err(error(
            "`watch` needs the `plugin` that checks the calls".into(),
        ));
    }
    if let Some(bad) = watch.iter().find(|w| !is_watched(w)) {
        return Err(error(format!(
            "`watch = [\"{bad}\"]`: a watched name is `Module.name`, `Module.Sub.name` or `*.name` for the name of any module, `Module.Service` for a service, or a tag, `@maker` or `@cell`"
        )));
    }
    if let Some(bad) = hooks.iter().find(|h| !matches!(h.as_str(), "emit" | "ir")) {
        return Err(error(format!(
            "`hooks = [\"{bad}\"]`: a hook is `emit`, after the build writes its files, or `ir`, before it optimizes"
        )));
    }
    // a module path has no dot of its own, and `.fl` is Flick's
    if let Some(bad) = load.iter().find(|e| {
        e.is_empty()
            || e.as_str() == "fl"
            || !e
                .chars()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
    }) {
        return Err(error(format!(
            "`load = [\"{bad}\"]`: an extension is lowercase letters and digits, without the dot, and not `fl`"
        )));
    }
    let when_cond = raw_when
        .map(|raw_when| parse_package_when(raw_when, text, span))
        .transpose()?;
    let abi = parse_package_abi(raw_abi, span)?;
    Ok(Package {
        name,
        version,
        flick,
        roles,
        plugin,
        plugin_source,
        plugin_sha256,
        vm_plugin,
        load,
        hooks,
        watch,
        when: when_cond,
        abi,
        span: at,
    })
}

/// `[package] when = "<cond>"`, with the span of its literal.
fn parse_package_when(
    raw_when: Spanned<String>,
    text: &str,
    span: &dyn Fn(ops::Range<usize>) -> Span,
) -> Result<(String, Span), Diagnostic> {
    let literal = span(raw_when.span());
    let cond = raw_when.into_inner();
    if let Err(err) = when::parse(&cond) {
        let place = when::subspan(text, literal, err.range);
        return Err(Diagnostic::error(
            codes::P032,
            format!("invalid `[package] when` condition: {err}"),
            place,
        ));
    }
    Ok((cond, literal))
}

fn parse_package_abi(
    raw_abi: BTreeMap<Spanned<String>, Spanned<String>>,
    span: &dyn Fn(ops::Range<usize>) -> Span,
) -> Result<BTreeMap<String, (String, Span)>, Diagnostic> {
    let mut abi = BTreeMap::new();
    for (abi_name, raw_req) in raw_abi {
        let name_span = span(abi_name.span());
        let abi_name = abi_name.into_inner();
        if !is_abi_name(&abi_name) {
            return Err(Diagnostic::error(
                codes::P032,
                format!(
                    "`[package.abi]` key `{abi_name}` is not a valid ABI name: use lowercase ASCII letters, digits, `.`, `-`, or `_`"
                ),
                name_span,
            ));
        }
        let req_span = span(raw_req.span());
        let req = raw_req.into_inner();
        semver::VersionReq::parse(&req).map_err(|e| {
            Diagnostic::error(
                codes::P032,
                format!(
                    "`[package.abi]` `{abi_name} = \"{req}\"` is not a version requirement: {e}"
                ),
                req_span,
            )
        })?;
        abi.insert(abi_name, (req, req_span));
    }
    Ok(abi)
}

fn is_abi_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_lowercase()
        && !name.ends_with('.')
        && !name.ends_with('-')
        && !name.contains("..")
        && bytes.all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'.' | b'-' | b'_')
        })
}

/// `[host]`: a host environment package for a backend.
pub(super) fn host(
    raw: Spanned<RawHost>,
    at: Span,
    text: &str,
    span: &dyn Fn(ops::Range<usize>) -> Span,
) -> Result<HostConfig, Diagnostic> {
    let RawHost {
        name,
        backend,
        requires,
        tags,
        unsupported_constructors,
    } = raw.into_inner();
    let name_span = span(name.span());
    let name = name.into_inner();
    if !when::is_valid_tag(&name) {
        return Err(Diagnostic::error(
            codes::P032,
            format!(
                "`[host] name = \"{name}\"` is not a valid host name: names start with a lowercase letter and use lowercase letters, digits, `-`, or `_`"
            ),
            name_span,
        ));
    }
    let backend_span = span(backend.span());
    let backend = backend.into_inner();
    if !is_backend_name(&backend) {
        return Err(Diagnostic::error(
            codes::P032,
            format!(
                "`[host] backend = \"{backend}\"` is not a valid backend name: use a short name like `js` or a backend id like `flick/js`"
            ),
            backend_span,
        ));
    }
    let requires = match requires {
        Some(raw_req) => {
            let literal = span(raw_req.span());
            let cond = raw_req.into_inner();
            if let Err(err) = when::parse(&cond) {
                let place = when::subspan(text, literal, err.range);
                return Err(Diagnostic::error(
                    codes::P032,
                    format!("invalid `[host] requires` condition: {err}"),
                    place,
                ));
            }
            Some((cond, literal))
        }
        None => None,
    };
    let mut seen = BTreeSet::new();
    let mut parsed_tags = Vec::with_capacity(tags.len());
    for raw_tag in tags {
        let tag_span = span(raw_tag.span());
        let tag = raw_tag.into_inner();
        if !when::is_valid_tag(&tag) {
            return Err(Diagnostic::error(
                codes::P032,
                format!(
                    "`[host] tags` contains invalid tag `{tag}`: tags start with a lowercase letter and use lowercase letters, digits, `-`, or `_`"
                ),
                tag_span,
            ));
        }
        if !seen.insert(tag.clone()) {
            return Err(Diagnostic::error(
                codes::P032,
                format!("`[host] tags` lists `{tag}` more than once"),
                tag_span,
            ));
        }
        parsed_tags.push((tag, tag_span));
    }
    Ok(HostConfig {
        name,
        backend,
        requires,
        tags: parsed_tags,
        unsupported_constructors: host_constructors(unsupported_constructors, span)?,
        span: at,
    })
}

fn host_constructors(
    names: Vec<Spanned<String>>,
    span: &dyn Fn(ops::Range<usize>) -> Span,
) -> Result<BTreeSet<String>, Diagnostic> {
    let mut constructors = BTreeSet::new();
    for raw in names {
        let at = span(raw.span());
        let name = raw.into_inner();
        if !name.contains('.') || !is_valid_module_name(&name) {
            return Err(Diagnostic::error(
                codes::P032,
                format!(
                    "expected a qualified constructor like `View.Web` in `[host] unsupported-constructors`, found `{name}`"
                ),
                at,
            ));
        }
        if !constructors.insert(name.clone()) {
            return Err(Diagnostic::error(
                codes::P032,
                format!("`[host] unsupported-constructors` lists `{name}` more than once"),
                at,
            ));
        }
    }
    Ok(constructors)
}

fn is_backend_name(name: &str) -> bool {
    match name.split_once('/') {
        Some((scope, short)) => when::is_valid_tag(scope) && when::is_valid_tag(short),
        None => when::is_valid_tag(name),
    }
}

/// What a project grants the plugin of a package, as written.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub(super) struct RawGrants {
    #[serde(default)]
    fs_read: Vec<String>,
    #[serde(default)]
    net: Vec<String>,
    #[serde(default)]
    env: Vec<String>,
    #[serde(default)]
    disable: Vec<String>,
    frozen: Option<String>,
    #[serde(default)]
    frozen_required: bool,
}

/// The grants of `[plugins]`, by package, each entry checked.
pub(super) fn grants(
    raw: BTreeMap<String, Spanned<RawGrants>>,
    span: &dyn Fn(ops::Range<usize>) -> Span,
) -> Result<BTreeMap<String, Grants>, Diagnostic> {
    let variable = |v: &str| {
        v.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && v.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    };
    raw.into_iter()
        .map(|(package, value)| {
            let at = span(value.span());
            let RawGrants {
                fs_read,
                net,
                env,
                disable,
                frozen,
                frozen_required,
            } = value.into_inner();
            let wrong = |what: String| {
                Diagnostic::error(codes::P005, format!("`[plugins.{package}]`: {what}"), at)
            };
            if let Some(p) = fs_read.iter().find(|p| !inside(p)) {
                return Err(wrong(format!(
                    "`fs-read` names `{p}`, which is no path inside the project"
                )));
            }
            if let Some(h) = net.iter().find(|h| net_endpoint(h).is_none()) {
                return Err(wrong(format!(
                    "`net` names `{h}`, which is no host, as `db.example.com`, `localhost:8080` or `[::1]`"
                )));
            }
            if let Some(v) = env.iter().find(|v| !variable(v)) {
                return Err(wrong(format!(
                    "`env` names `{v}`, which is no name of a variable"
                )));
            }
            if let Some(d) = disable.iter().find(|d| !d.split('.').all(variable)) {
                return Err(wrong(format!(
                    "`disable` names `{d}`, which is no head of a block or class, as `sql` or `Cli.Value`"
                )));
            }
            if let Some(p) = frozen.iter().find(|p| !inside(p)) {
                return Err(wrong(format!(
                    "`frozen` names `{p}`, which is no path inside the project"
                )));
            }
            if frozen_required && frozen.is_none() {
                return Err(wrong("`frozen-required` needs `frozen`, the file".into()));
            }
            let grants = Grants {
                fs_read,
                net,
                env,
                disable,
                frozen,
                frozen_required,
                span: Some(at),
            };
            Ok((package, grants))
        })
        .collect()
}
