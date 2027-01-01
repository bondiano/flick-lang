//! The Go runtime, written beside every program at `flickrt/`.

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::path::Path;

use serde::{Deserialize, Serialize};

use super::RUNTIME_PACKAGE;
use crate::inline::lex::{self, Kind, Token};

/// The runtime's files: name and contents, every `.go` file of
/// `runtime-go/flickrt` but its tests (`build.rs`).
pub const RUNTIME: &[(&str, &str)] = include!(concat!(env!("OUT_DIR"), "/go_runtime.rs"));

/// An optional package of the runtime, written beside a program that
/// reaches it, such as the `PostgreSQL` driver `flickpg`.
pub struct Package {
    pub name: &'static str,
    /// Its `.go` files but tests, by path in the program's Go module.
    pub files: &'static [(&'static str, &'static str)],
    /// The modules it needs, one path a line (`modules.txt`); `GO_MOD`
    /// has their versions.
    pub modules: &'static str,
}

/// Every directory of `runtime-go` but `flickrt` (`build.rs`).
pub const PACKAGES: &[Package] = include!(concat!(env!("OUT_DIR"), "/go_packages.rs"));

/// The runtime's `go.mod` and `go.sum`, which require and pin the modules
/// of every package; a program's `go.mod` keeps those of its packages.
pub const GO_MOD: &str = include_str!("../../../../runtime-go/go.mod");
pub const GO_SUM: &str = include_str!("../../../../runtime-go/go.sum");

/// The `go.mod` of a program with optional runtime `packages` alone.
pub fn go_mod(packages: &[&Package]) -> String {
    go_mod_with_deps(packages, &BTreeMap::new())
}

/// The `go.mod` of a program with optional runtime `packages` and declared
/// `[target.go.dependencies]` (`extra_deps`). Without either, emits an offline
/// zero-requirement `go 1.23` module.
pub fn go_mod_with_deps(packages: &[&Package], extra_deps: &BTreeMap<String, String>) -> String {
    if packages.is_empty() && extra_deps.is_empty() {
        return "module flick.app\n\ngo 1.23\n".to_owned();
    }
    let needed: Vec<&str> = packages.iter().flat_map(|p| p.modules.lines()).collect();
    let mut header = String::new();
    let mut requires: BTreeMap<String, String> = BTreeMap::new();
    let mut block = false;
    for line in GO_MOD.lines() {
        let line = line.trim();
        let require = if block {
            block = line != ")";
            line
        } else if line == "require (" {
            block = true;
            continue;
        } else if let Some(rest) = line.strip_prefix("require ") {
            rest
        } else {
            if line.starts_with("module ") || line.starts_with("go ") {
                header.push_str(line);
                header.push_str("\n\n");
            }
            continue;
        };
        if let Some((module, rest)) = require.split_once(char::is_whitespace)
            && needed.contains(&module)
        {
            requires.insert(module.to_owned(), rest.trim().to_owned());
        }
    }
    if header.is_empty() {
        "module flick.app\n\ngo 1.23\n\n".clone_into(&mut header);
    }
    for (module, version) in extra_deps {
        requires.insert(module.clone(), version.clone());
    }
    if requires.is_empty() {
        return "module flick.app\n\ngo 1.23\n".to_owned();
    }
    let mut body = String::new();
    for (module, version) in requires {
        body.push('\t');
        body.push_str(&module);
        body.push(' ');
        body.push_str(&version);
        body.push('\n');
    }
    format!("{header}require (\n{body})\n")
}

/// Merges optional runtime and project `go.sum` contents deterministically,
/// deduplicating lines in sorted order.
pub fn merge_go_sum(runtime_sum: Option<&str>, project_sum: Option<&str>) -> Option<String> {
    let mut lines = BTreeSet::new();
    for text in [runtime_sum, project_sum].into_iter().flatten() {
        for line in text.lines() {
            let trimmed = line.trim();
            if !trimmed.is_empty() {
                lines.insert(trimmed.to_owned());
            }
        }
    }
    if lines.is_empty() {
        return None;
    }
    let mut out = String::new();
    for line in lines {
        out.push_str(&line);
        out.push('\n');
    }
    Some(out)
}

struct ReachabilityTables {
    always_reached: &'static [usize],
    bigint_file: usize,
    host_triggers: &'static [(&'static str, usize)],
    sym_to_files: &'static [(&'static str, &'static [usize])],
    file_deps: &'static [&'static [usize]],
    file_selectors: &'static [&'static [&'static str]],
    cross_methods: &'static [(usize, &'static str, usize)],
}

const TABLES: ReachabilityTables = include!(concat!(env!("OUT_DIR"), "/go_runtime_reach.rs"));

/// What Go files name of the runtime.
#[derive(Default, Serialize, Deserialize)]
pub struct RuntimeUse {
    /// A file cannot be lexed or dot-imports `flickrt`: it may use anything.
    all: bool,
    /// The files of [`RUNTIME`] with a name one of them uses.
    files: BTreeSet<usize>,
    /// The methods they call that a file of the runtime may define apart.
    selectors: BTreeSet<String>,
}

impl RuntimeUse {
    /// What the Go files among `code` use.
    pub fn of_code(code: &[(String, String)]) -> Self {
        let mut used = Self::default();
        for (path, src) in code {
            let ext = Path::new(path).extension();
            if ext.is_some_and(|ext| ext.eq_ignore_ascii_case("go")) {
                used.scan(src);
            }
        }
        used
    }

    /// Adds what a Go file uses.
    fn scan(&mut self, src: &str) {
        if !self.all && !seed_from_go_source(src, &mut self.files, &mut self.selectors) {
            self.all = true;
        }
    }

    pub fn merge(&mut self, other: Self) {
        self.all |= other.all;
        self.files.extend(other.files);
        self.selectors.extend(other.selectors);
    }

    /// The sorted subset of [`RUNTIME`] (`flickrt/*.go`) transitively
    /// reachable from the files scanned and the optional `packages`.
    pub fn files(mut self, packages: &[&Package]) -> Vec<(&'static str, &'static str)> {
        for (_, src) in packages.iter().flat_map(|p| p.files) {
            self.scan(src);
        }
        if self.all {
            return RUNTIME.to_vec();
        }
        let mut reached = vec![false; RUNTIME.len()];
        let mut queue = VecDeque::new();
        let mark = |idx: usize, reached: &mut [bool], queue: &mut VecDeque<usize>| {
            if !reached[idx] {
                reached[idx] = true;
                queue.push_back(idx);
            }
        };
        for idx in (TABLES.always_reached.iter().copied()).chain(self.files) {
            mark(idx, &mut reached, &mut queue);
        }
        let mut selectors = self.selectors;
        loop {
            while let Some(idx) = queue.pop_front() {
                for &dep in TABLES.file_deps[idx] {
                    mark(dep, &mut reached, &mut queue);
                }
                for &sel in TABLES.file_selectors[idx] {
                    selectors.insert(sel.to_owned());
                }
            }
            let mut added = false;
            for &(recv_file, method_name, method_file) in TABLES.cross_methods {
                if reached[recv_file] && !reached[method_file] && selectors.contains(method_name) {
                    mark(method_file, &mut reached, &mut queue);
                    added = true;
                }
            }
            if !added {
                break;
            }
        }
        RUNTIME
            .iter()
            .enumerate()
            .filter_map(|(idx, &entry)| reached[idx].then_some(entry))
            .collect()
    }
}

/// The sorted subset of [`RUNTIME`] transitively reachable from the emitted Go
/// `code` of a program and its optional `packages`.
pub fn reachable_runtime(
    code: &[(String, String)],
    packages: &[&Package],
) -> Vec<(&'static str, &'static str)> {
    RuntimeUse::of_code(code).files(packages)
}

/// Scans a Go file for what it names of the runtime. Returns `false` if the
/// file cannot be lexed or dot-imports `flickrt`.
fn seed_from_go_source(
    src: &str,
    files: &mut BTreeSet<usize>,
    selectors: &mut BTreeSet<String>,
) -> bool {
    let Ok(tokens) = lex::lex(src) else {
        return false;
    };
    let mut aliases: HashSet<&str> = HashSet::new();
    let mut dot_import = false;
    let mut imports_big = false;
    let start = scan_source_imports(&tokens, &mut aliases, &mut dot_import, &mut imports_big);
    if dot_import {
        return false;
    }
    let mut mark = |idx: usize| {
        files.insert(idx);
    };
    if imports_big {
        mark(TABLES.bigint_file);
    }
    for i in start..tokens.len() {
        let tok = &tokens[i];
        if tok.kind == Kind::String {
            let unquoted = unquote_lit(tok.text);
            for &(key, target) in TABLES.host_triggers {
                if unquoted == key {
                    mark(target);
                }
            }
            continue;
        }
        if tok.kind != Kind::Ident {
            continue;
        }
        let prev_dot = i > start && tokens[i - 1].kind == Kind::Dot;
        if !prev_dot
            && aliases.contains(tok.text)
            && tokens.get(i + 1).is_some_and(|t| t.kind == Kind::Dot)
            && let Some(sym) = tokens.get(i + 2).filter(|t| t.kind == Kind::Ident)
        {
            if let Ok(pos) = TABLES
                .sym_to_files
                .binary_search_by_key(&sym.text, |&(k, _)| k)
            {
                for &idx in TABLES.sym_to_files[pos].1 {
                    mark(idx);
                }
            }
            continue;
        }
        if prev_dot {
            let qual_is_rt = i >= start + 2
                && tokens[i - 2].kind == Kind::Ident
                && aliases.contains(tokens[i - 2].text);
            if !qual_is_rt && TABLES.cross_methods.iter().any(|&(_, m, _)| m == tok.text) {
                selectors.insert(tok.text.to_owned());
            }
        }
    }
    true
}

fn scan_source_imports<'a>(
    tokens: &'a [Token<'a>],
    aliases: &mut HashSet<&'a str>,
    dot_import: &mut bool,
    imports_big: &mut bool,
) -> usize {
    let mut pos = 0usize;
    let skip_semi = |pos: &mut usize| {
        while tokens.get(*pos).is_some_and(|t| t.kind == Kind::Semi) {
            *pos += 1;
        }
    };
    skip_semi(&mut pos);
    if tokens
        .get(pos)
        .is_some_and(|t| t.kind == Kind::Ident && t.text == "package")
    {
        pos += 1;
        if tokens.get(pos).is_some_and(|t| t.kind == Kind::Ident) {
            pos += 1;
        }
    }
    loop {
        skip_semi(&mut pos);
        if !tokens
            .get(pos)
            .is_some_and(|t| t.kind == Kind::Ident && t.text == "import")
        {
            break;
        }
        pos += 1;
        if tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
            pos += 1;
            while let Some(tok) = tokens.get(pos) {
                if matches!(tok.kind, Kind::RParen | Kind::Eof) {
                    pos += 1;
                    break;
                }
                if tok.kind == Kind::Semi {
                    pos += 1;
                    continue;
                }
                if !read_one_import(tokens, &mut pos, aliases, dot_import, imports_big) {
                    break;
                }
            }
        } else if !read_one_import(tokens, &mut pos, aliases, dot_import, imports_big) {
            break;
        }
    }
    pos
}

fn read_one_import<'a>(
    tokens: &'a [Token<'a>],
    pos: &mut usize,
    aliases: &mut HashSet<&'a str>,
    dot_import: &mut bool,
    imports_big: &mut bool,
) -> bool {
    let mut alias: Option<&'a str> = None;
    let mut is_dot = false;
    if let Some(tok) = tokens.get(*pos) {
        if tok.kind == Kind::Dot {
            is_dot = true;
            *pos += 1;
        } else if tok.kind == Kind::Ident {
            alias = Some(tok.text);
            *pos += 1;
        }
    }
    let Some(str_tok) = tokens.get(*pos).filter(|t| t.kind == Kind::String) else {
        return false;
    };
    *pos += 1;
    let path = unquote_lit(str_tok.text);
    if path == "math/big" {
        *imports_big = true;
    } else if path == RUNTIME_PACKAGE {
        if is_dot {
            *dot_import = true;
        } else if let Some(name) = alias {
            if name != "_" {
                aliases.insert(name);
            }
        } else {
            aliases.insert("flickrt");
        }
    }
    true
}

fn unquote_lit(lit: &str) -> &str {
    if lit.len() >= 2 && (lit.starts_with('"') || lit.starts_with('`')) {
        &lit[1..lit.len() - 1]
    } else {
        lit
    }
}
