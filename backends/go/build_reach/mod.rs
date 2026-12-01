//! Precomputes intra-`flickrt` file reachability at `build.rs` time so each
//! standalone Go build emits only the `flickrt/*.go` files reachable from the
//! program's generated Go code and reached optional packages.

mod sig;
mod uses;

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::Write as _;

use crate::lex::{self, Kind, Token};

pub(super) struct FileScan {
    pub imports_big: bool,
    pub import_names: HashSet<String>,
    pub has_init: bool,
    pub os_family: Option<String>,
    pub raw_uses: BTreeSet<String>,
    pub selectors: BTreeSet<String>,
    pub host_triggers: BTreeSet<String>,
}

pub(crate) fn generate_reachability(files: &[(String, String)]) -> String {
    let mut scans = Vec::with_capacity(files.len());
    let mut sym_to_files: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut map_or_slice_types: HashSet<String> = HashSet::new();
    let mut raw_methods: Vec<(String, String, usize)> = Vec::new();
    let mut os_groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();

    for (idx, (name, src)) in files.iter().enumerate() {
        let tokens =
            lex::lex(src).unwrap_or_else(|e| panic!("lexing flickrt/{name}: {}", e.message));
        let mut scan = FileScan {
            imports_big: false,
            import_names: HashSet::new(),
            has_init: false,
            os_family: os_variant_family(name),
            raw_uses: BTreeSet::new(),
            selectors: BTreeSet::new(),
            host_triggers: BTreeSet::new(),
        };
        if let Some(fam) = &scan.os_family {
            os_groups.entry(fam.clone()).or_default().push(idx);
        }
        let body_start = scan_imports(&tokens, &mut scan);
        scan_top_decls(
            idx,
            &tokens[body_start..],
            &mut scan,
            &mut sym_to_files,
            &mut map_or_slice_types,
            &mut raw_methods,
        );
        scans.push((tokens, body_start, scan));
    }

    let mut file_scans = Vec::with_capacity(scans.len());
    for (tokens, body_start, mut scan) in scans {
        uses::scan_file_uses(&tokens[body_start..], &map_or_slice_types, &mut scan);
        file_scans.push(scan);
    }

    render_tables(files, &file_scans, &sym_to_files, &raw_methods, &os_groups)
}

fn os_variant_family(name: &str) -> Option<String> {
    let stem = name.strip_suffix(".go")?;
    let (family, suffix) = stem.rsplit_once('_')?;
    matches!(
        suffix,
        "linux" | "darwin" | "windows" | "posix" | "unix" | "other"
    )
    .then(|| family.to_owned())
}

fn scan_imports(tokens: &[Token<'_>], scan: &mut FileScan) -> usize {
    let mut pos = 0usize;
    skip_semis(tokens, &mut pos);
    if is_kw(tokens, pos, "package") {
        pos += 1;
        if tokens.get(pos).is_some_and(|t| t.kind == Kind::Ident) {
            pos += 1;
        }
    }
    loop {
        skip_semis(tokens, &mut pos);
        if !is_kw(tokens, pos, "import") {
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
                if !eat_one_import(tokens, &mut pos, scan) {
                    break;
                }
            }
        } else if !eat_one_import(tokens, &mut pos, scan) {
            break;
        }
    }
    pos
}

fn eat_one_import(tokens: &[Token<'_>], pos: &mut usize, scan: &mut FileScan) -> bool {
    let mut alias: Option<&str> = None;
    if let Some(tok) = tokens.get(*pos) {
        if tok.kind == Kind::Dot {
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
    let path = unquote_simple(str_tok.text);
    if path == "math/big" {
        scan.imports_big = true;
    }
    match alias {
        Some("_") => {}
        Some(name) => {
            scan.import_names.insert(name.to_owned());
        }
        None => {
            let pkg = path.rsplit('/').next().unwrap_or(&path);
            scan.import_names.insert(pkg.to_owned());
        }
    }
    true
}

fn scan_top_decls(
    file_idx: usize,
    tokens: &[Token<'_>],
    scan: &mut FileScan,
    sym_to_files: &mut BTreeMap<String, BTreeSet<usize>>,
    map_or_slice_types: &mut HashSet<String>,
    raw_methods: &mut Vec<(String, String, usize)>,
) {
    let mut pos = 0usize;
    let mut depth = 0usize;
    while let Some(tok) = tokens.get(pos) {
        match tok.kind {
            Kind::Eof => break,
            Kind::LBrace | Kind::LParen | Kind::LBracket => {
                depth += 1;
                pos += 1;
            }
            Kind::RBrace | Kind::RParen | Kind::RBracket => {
                depth = depth.saturating_sub(1);
                pos += 1;
            }
            Kind::Ident if depth == 0 && (pos == 0 || tokens[pos - 1].kind == Kind::Semi) => {
                match tok.text {
                    "func" => {
                        pos = record_top_func(
                            file_idx,
                            tokens,
                            pos + 1,
                            scan,
                            sym_to_files,
                            raw_methods,
                        );
                    }
                    "type" => {
                        pos = record_top_types(
                            file_idx,
                            tokens,
                            pos + 1,
                            sym_to_files,
                            map_or_slice_types,
                        );
                    }
                    "var" | "const" => {
                        pos = record_top_values(file_idx, tokens, pos + 1, sym_to_files);
                    }
                    _ => pos += 1,
                }
            }
            _ => pos += 1,
        }
    }
}

fn record_top_func(
    file_idx: usize,
    tokens: &[Token<'_>],
    mut pos: usize,
    scan: &mut FileScan,
    sym_to_files: &mut BTreeMap<String, BTreeSet<usize>>,
    raw_methods: &mut Vec<(String, String, usize)>,
) -> usize {
    if tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
        let recv_end = skip_balanced(tokens, pos, Kind::LParen, Kind::RParen);
        if let Some(recv_ty) = extract_receiver_type(&tokens[pos + 1..recv_end.saturating_sub(1)])
            && let Some(m) = tokens.get(recv_end).filter(|t| t.kind == Kind::Ident)
        {
            raw_methods.push((recv_ty.to_owned(), m.text.to_owned(), file_idx));
            return recv_end + 1;
        }
        return recv_end;
    }
    if let Some(name) = tokens.get(pos).filter(|t| t.kind == Kind::Ident) {
        if name.text == "init" {
            scan.has_init = true;
        } else {
            sym_to_files
                .entry(name.text.to_owned())
                .or_default()
                .insert(file_idx);
        }
        pos += 1;
    }
    pos
}

fn extract_receiver_type<'a>(recv_tokens: &[Token<'a>]) -> Option<&'a str> {
    for (idx, tok) in recv_tokens.iter().enumerate() {
        if tok.kind == Kind::Star {
            return recv_tokens
                .get(idx + 1)
                .filter(|t| t.kind == Kind::Ident)
                .map(|t| t.text);
        }
    }
    let idents: Vec<&str> = recv_tokens
        .iter()
        .take_while(|t| t.kind != Kind::LBracket)
        .filter(|t| t.kind == Kind::Ident)
        .map(|t| t.text)
        .collect();
    match idents.as_slice() {
        [only] => Some(*only),
        [_, ty, ..] => Some(*ty),
        [] => None,
    }
}

fn record_top_types(
    file_idx: usize,
    tokens: &[Token<'_>],
    mut pos: usize,
    sym_to_files: &mut BTreeMap<String, BTreeSet<usize>>,
    map_or_slice_types: &mut HashSet<String>,
) -> usize {
    if tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
        let end = skip_balanced(tokens, pos, Kind::LParen, Kind::RParen);
        let mut i = pos + 1;
        while i + 1 < end {
            skip_semis(tokens, &mut i);
            if i + 1 >= end {
                break;
            }
            record_one_type_spec(file_idx, tokens, &mut i, sym_to_files, map_or_slice_types);
            skip_to_top_semi(tokens, &mut i, end);
        }
        return end;
    }
    record_one_type_spec(file_idx, tokens, &mut pos, sym_to_files, map_or_slice_types);
    pos
}

fn record_one_type_spec(
    file_idx: usize,
    tokens: &[Token<'_>],
    pos: &mut usize,
    sym_to_files: &mut BTreeMap<String, BTreeSet<usize>>,
    map_or_slice_types: &mut HashSet<String>,
) {
    let Some(name_tok) = tokens.get(*pos).filter(|t| t.kind == Kind::Ident) else {
        return;
    };
    sym_to_files
        .entry(name_tok.text.to_owned())
        .or_default()
        .insert(file_idx);
    *pos += 1;
    let mut rhs = *pos;
    if tokens.get(rhs).is_some_and(|t| t.kind == Kind::Assign) {
        rhs += 1;
    } else if tokens.get(rhs).is_some_and(|t| t.kind == Kind::LBracket) {
        let after_bracket = skip_balanced(tokens, rhs, Kind::LBracket, Kind::RBracket);
        let is_slice_or_array = matches!(
            tokens.get(rhs + 1).map(|t| t.kind),
            Some(Kind::RBracket | Kind::Number | Kind::Ellipsis)
        );
        if !is_slice_or_array {
            rhs = after_bracket;
            if tokens.get(rhs).is_some_and(|t| t.kind == Kind::Assign) {
                rhs += 1;
            }
        }
    }
    if let Some(tok) = tokens.get(rhs)
        && (tok.kind == Kind::LBracket || (tok.kind == Kind::Ident && tok.text == "map"))
    {
        map_or_slice_types.insert(name_tok.text.to_owned());
    }
}

fn record_top_values(
    file_idx: usize,
    tokens: &[Token<'_>],
    mut pos: usize,
    sym_to_files: &mut BTreeMap<String, BTreeSet<usize>>,
) -> usize {
    if tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
        let end = skip_balanced(tokens, pos, Kind::LParen, Kind::RParen);
        let mut i = pos + 1;
        while i + 1 < end {
            skip_semis(tokens, &mut i);
            if i + 1 >= end {
                break;
            }
            record_lhs_idents(file_idx, tokens, &mut i, sym_to_files);
            skip_to_top_semi(tokens, &mut i, end);
        }
        return end;
    }
    record_lhs_idents(file_idx, tokens, &mut pos, sym_to_files);
    pos
}

fn record_lhs_idents(
    file_idx: usize,
    tokens: &[Token<'_>],
    pos: &mut usize,
    sym_to_files: &mut BTreeMap<String, BTreeSet<usize>>,
) {
    while let Some(tok) = tokens.get(*pos).filter(|t| t.kind == Kind::Ident) {
        if tok.text != "_" {
            sym_to_files
                .entry(tok.text.to_owned())
                .or_default()
                .insert(file_idx);
        }
        *pos += 1;
        if tokens.get(*pos).is_some_and(|t| t.kind == Kind::Comma) {
            *pos += 1;
        } else {
            break;
        }
    }
}

fn skip_to_top_semi(tokens: &[Token<'_>], pos: &mut usize, limit: usize) {
    let mut depth = 0usize;
    while *pos < limit {
        match tokens[*pos].kind {
            Kind::LParen | Kind::LBracket | Kind::LBrace => depth += 1,
            Kind::RParen | Kind::RBracket | Kind::RBrace => depth = depth.saturating_sub(1),
            Kind::Semi if depth == 0 => {
                *pos += 1;
                return;
            }
            Kind::Eof => return,
            _ => {}
        }
        *pos += 1;
    }
}

fn render_tables(
    files: &[(String, String)],
    scans: &[FileScan],
    sym_to_files: &BTreeMap<String, BTreeSet<usize>>,
    raw_methods: &[(String, String, usize)],
    os_groups: &BTreeMap<String, Vec<usize>>,
) -> String {
    let find_file = |target: &str| {
        files
            .iter()
            .position(|(name, _)| name == target)
            .unwrap_or_else(|| panic!("missing flickrt/{target}"))
    };
    let bigint_idx = find_file("bigint_ops.go");
    let host_triggers = [
        ("Host.Clock", find_file("clock.go")),
        ("Host.Random", find_file("random.go")),
        ("Host.Process", find_file("process_run.go")),
    ];

    let mut cross_methods: BTreeSet<(usize, String, usize)> = BTreeSet::new();
    let mut cross_names: HashSet<&str> = HashSet::new();
    for (recv_ty, method_name, method_file) in raw_methods {
        if let Some(decl_files) = sym_to_files.get(recv_ty) {
            for &recv_file in decl_files {
                if recv_file != *method_file {
                    cross_methods.insert((recv_file, method_name.clone(), *method_file));
                    cross_names.insert(method_name.as_str());
                }
            }
        }
    }

    let mut out = String::from("ReachabilityTables {\n    always_reached: &[");
    for (idx, scan) in scans.iter().enumerate() {
        if scan.has_init {
            write!(out, "{idx}, ").expect("write");
        }
    }
    writeln!(
        out,
        "],\n    bigint_file: {bigint_idx},\n    host_triggers: &["
    )
    .expect("write");
    for (key, idx) in host_triggers {
        writeln!(out, "        ({key:?}, {idx}),").expect("write");
    }
    out.push_str("    ],\n    sym_to_files: &[\n");
    for (sym, indices) in sym_to_files {
        write!(out, "        ({sym:?}, &[").expect("write");
        for idx in indices {
            write!(out, "{idx}, ").expect("write");
        }
        out.push_str("]),\n");
    }
    out.push_str("    ],\n    file_deps: &[\n");
    for (idx, scan) in scans.iter().enumerate() {
        let deps = file_direct_deps(
            idx,
            scan,
            sym_to_files,
            os_groups,
            bigint_idx,
            &host_triggers,
        );
        write!(out, "        &[").expect("write");
        for dep in deps {
            write!(out, "{dep}, ").expect("write");
        }
        out.push_str("],\n");
    }
    out.push_str("    ],\n    file_selectors: &[\n");
    for scan in scans {
        write!(out, "        &[").expect("write");
        for sel in &scan.selectors {
            if cross_names.contains(sel.as_str()) {
                write!(out, "{sel:?}, ").expect("write");
            }
        }
        out.push_str("],\n");
    }
    out.push_str("    ],\n    cross_methods: &[\n");
    for (recv_file, method_name, method_file) in &cross_methods {
        writeln!(
            out,
            "        ({recv_file}, {method_name:?}, {method_file}),"
        )
        .expect("write");
    }
    out.push_str("    ],\n}\n");
    out
}

fn file_direct_deps(
    idx: usize,
    scan: &FileScan,
    sym_to_files: &BTreeMap<String, BTreeSet<usize>>,
    os_groups: &BTreeMap<String, Vec<usize>>,
    bigint_idx: usize,
    host_triggers: &[(&str, usize)],
) -> BTreeSet<usize> {
    let mut deps = BTreeSet::new();
    for used in &scan.raw_uses {
        if let Some(targets) = sym_to_files.get(used) {
            for &target in targets {
                if target != idx {
                    deps.insert(target);
                }
            }
        }
    }
    if scan.imports_big && bigint_idx != idx {
        deps.insert(bigint_idx);
    }
    for &(key, target) in host_triggers {
        if scan.host_triggers.contains(key) && target != idx {
            deps.insert(target);
        }
    }
    if let Some(fam) = &scan.os_family
        && let Some(peers) = os_groups.get(fam)
    {
        for &peer in peers {
            if peer != idx {
                deps.insert(peer);
            }
        }
    }
    deps
}

pub(super) fn skip_semis(tokens: &[Token<'_>], pos: &mut usize) {
    while tokens.get(*pos).is_some_and(|t| t.kind == Kind::Semi) {
        *pos += 1;
    }
}

pub(super) fn is_kw(tokens: &[Token<'_>], pos: usize, kw: &str) -> bool {
    tokens
        .get(pos)
        .is_some_and(|t| t.kind == Kind::Ident && t.text == kw)
}

pub(super) fn unquote_simple(lit: &str) -> String {
    if lit.len() >= 2 && (lit.starts_with('"') || lit.starts_with('`')) {
        lit[1..lit.len() - 1].to_owned()
    } else {
        lit.to_owned()
    }
}

pub(super) fn skip_balanced(
    tokens: &[Token<'_>],
    mut pos: usize,
    open: Kind,
    close: Kind,
) -> usize {
    let mut depth = 0usize;
    while let Some(tok) = tokens.get(pos) {
        if tok.kind == open {
            depth += 1;
        } else if tok.kind == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return pos + 1;
            }
        } else if tok.kind == Kind::Eof {
            break;
        }
        pos += 1;
    }
    pos
}
