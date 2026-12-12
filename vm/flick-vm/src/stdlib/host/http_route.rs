//! `Http.Router` route pattern matching (`HostServiceIntrinsic::HttpRouteMatch`).

use std::str;

use flick_core::ir::Lit;

use crate::reference::{Error, Heap, Value};

use super::error_map::{expect_bool, expect_int, list_slice, option_some, record_field};

#[derive(Debug, Clone, Copy)]
struct RouterCfg {
    ignore_trailing_slash: bool,
    ignore_duplicate_slashes: bool,
    case_sensitive: bool,
    max_param_length: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SegRank {
    Static = 0,
    Param = 1,
    Wildcard = 2,
}

#[derive(Debug, Clone)]
enum PatternSeg {
    Static(String),
    Param(String),
}

#[derive(Debug, Clone)]
struct CompiledRoute {
    index: usize,
    method: Option<String>,
    prefix: String,
    segs: Vec<PatternSeg>,
    wildcard: bool,
}

/// Evaluates `HttpRouteMatch(config, routes, method_str, url)`:
/// returns `None` or `Some (handler, List (String, String), effective_url)`.
pub(super) fn match_route(heap: &mut Heap, args: &[Value]) -> Result<Value, Error> {
    let cfg = parse_router_config(heap, &args[0])?;
    let route_vals = list_slice(heap, &args[1])?;
    let req_method = heap.string_lossy(&args[2])?;
    let req_url = heap.string_lossy(&args[3])?;

    let mut compiled = Vec::with_capacity(route_vals.len());
    for (idx, rv) in route_vals.iter().enumerate() {
        compiled.push(compile_route(heap, idx, rv)?);
    }

    let path_segments = split_url_path(&req_url, cfg);
    let found = find_best_match(&compiled, &req_method, &path_segments, cfg).or_else(|| {
        if req_method == "HEAD" {
            find_best_match(&compiled, "GET", &path_segments, cfg)
        } else {
            None
        }
    });

    let Some((best_route, params)) = found else {
        return heap.construct("Prelude.Option.None", Vec::new());
    };
    let best_idx = best_route.index;
    let effective_url = if best_route.prefix.is_empty() {
        req_url
    } else {
        let n = prefix_segment_count(&best_route.prefix, cfg.ignore_duplicate_slashes);
        slice_url(&req_url, n, cfg.ignore_duplicate_slashes)
    };
    let handler_rep = record_field(heap, &route_vals[best_idx], "handler")?.representation();
    let handler_val = heap.dup(&handler_rep)?;

    let mut param_pairs = Vec::with_capacity(params.len());
    for (k, v) in params {
        let kv = match heap.literal(&Lit::String(k)) {
            Ok(kv) => kv,
            Err(err) => {
                heap.drop_value(handler_val)?;
                heap.drop_values(param_pairs)?;
                return Err(err);
            }
        };
        let vv = match heap.literal(&Lit::String(v)) {
            Ok(vv) => vv,
            Err(err) => {
                heap.drop_value(kv)?;
                heap.drop_value(handler_val)?;
                heap.drop_values(param_pairs)?;
                return Err(err);
            }
        };
        let tup = match heap.construct("$tuple", vec![kv, vv]) {
            Ok(tup) => tup,
            Err(err) => {
                heap.drop_value(handler_val)?;
                heap.drop_values(param_pairs)?;
                return Err(err);
            }
        };
        param_pairs.push(tup);
    }
    let params_list = match heap.construct("$list", param_pairs) {
        Ok(list) => list,
        Err(err) => {
            heap.drop_value(handler_val)?;
            return Err(err);
        }
    };
    let url_val = match heap.literal(&Lit::String(effective_url)) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_value(handler_val)?;
            heap.drop_value(params_list)?;
            return Err(err);
        }
    };
    let triple = heap.construct("$tuple", vec![handler_val, params_list, url_val])?;
    heap.construct("Prelude.Option.Some", vec![triple])
}

fn parse_router_config(heap: &Heap, val: &Value) -> Result<RouterCfg, Error> {
    let ignore_trailing_slash =
        match option_some(heap, record_field(heap, val, "ignoreTrailingSlash")?)? {
            Some(v) => expect_bool(v)?,
            None => false,
        };
    let ignore_duplicate_slashes =
        match option_some(heap, record_field(heap, val, "ignoreDuplicateSlashes")?)? {
            Some(v) => expect_bool(v)?,
            None => true,
        };
    let case_sensitive = match option_some(heap, record_field(heap, val, "caseSensitive")?)? {
        Some(v) => expect_bool(v)?,
        None => true,
    };
    let max_param_length = match option_some(heap, record_field(heap, val, "maxParamLength")?)? {
        Some(v) => usize::try_from(expect_int(v)?.max(0)).unwrap_or(100),
        None => 100,
    };
    Ok(RouterCfg {
        ignore_trailing_slash,
        ignore_duplicate_slashes,
        case_sensitive,
        max_param_length,
    })
}

fn compile_route(heap: &Heap, index: usize, rv: &Value) -> Result<CompiledRoute, Error> {
    let method_opt = option_some(heap, record_field(heap, rv, "method")?)?;
    let method = match method_opt {
        Some(m) => {
            let full_tag = heap.tag(m)?;
            Some(full_tag.rsplit('.').next().unwrap_or(full_tag).to_owned())
        }
        None => None,
    };
    let raw_pattern = heap.string_lossy(record_field(heap, rv, "pattern")?)?;
    let prefix = heap.string_lossy(record_field(heap, rv, "prefix")?)?;

    let normalized = if raw_pattern == "*" {
        "/*"
    } else {
        raw_pattern.as_str()
    };
    let (wildcard, base) = match normalized.strip_suffix("/*") {
        Some(rest) => (true, rest),
        None => (false, normalized),
    };
    let trimmed = base.strip_prefix('/').unwrap_or(base);
    let parts: Vec<&str> = trimmed.split('/').collect();
    let mut segs = Vec::new();
    for (i, part) in parts.iter().enumerate() {
        if part.is_empty() && i + 1 < parts.len() {
            continue;
        }
        if let Some(name) = part.strip_prefix(':') {
            segs.push(PatternSeg::Param(name.to_owned()));
        } else {
            segs.push(PatternSeg::Static((*part).to_owned()));
        }
    }
    if wildcard && segs.len() == 1 && matches!(&segs[0], PatternSeg::Static(s) if s.is_empty()) {
        segs.clear();
    }
    Ok(CompiledRoute {
        index,
        method,
        prefix,
        segs,
        wildcard,
    })
}

fn split_url_path(url: &str, cfg: RouterCfg) -> Vec<String> {
    let path_end = url.find(['?', '#', ';']).unwrap_or(url.len());
    let mut path = &url[..path_end];
    if cfg.ignore_trailing_slash && path.len() > 1 {
        path = path.trim_end_matches('/');
        if path.is_empty() {
            path = "/";
        }
    }
    let rest = path.strip_prefix('/').unwrap_or(path);
    if cfg.ignore_duplicate_slashes {
        let mut out: Vec<String> = rest
            .split('/')
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect();
        if out.is_empty() || (path.ends_with('/') && !cfg.ignore_trailing_slash) {
            out.push(String::new());
        }
        out
    } else {
        rest.split('/').map(str::to_owned).collect()
    }
}

fn find_best_match<'a>(
    routes: &'a [CompiledRoute],
    method: &str,
    path: &[String],
    cfg: RouterCfg,
) -> Option<(&'a CompiledRoute, Vec<(String, String)>)> {
    let mut best: Option<(&'a CompiledRoute, Vec<(String, String)>)> = None;
    for rt in routes {
        if let Some(m) = &rt.method
            && m != method
        {
            continue;
        }
        if let Some((prev, _)) = &best
            && !route_ranks_before(rt, prev, path.len())
        {
            continue;
        }
        if let Some(params) = try_match_route(rt, path, cfg) {
            best = Some((rt, params));
        }
    }
    best
}

fn seg_rank_at(rt: &CompiledRoute, i: usize) -> SegRank {
    match rt.segs.get(i) {
        Some(PatternSeg::Static(_)) => SegRank::Static,
        Some(PatternSeg::Param(_)) => SegRank::Param,
        None => SegRank::Wildcard,
    }
}

fn route_ranks_before(cand: &CompiledRoute, best: &CompiledRoute, depth: usize) -> bool {
    for i in 0..depth.max(cand.segs.len()).max(best.segs.len()) {
        let cr = seg_rank_at(cand, i);
        let br = seg_rank_at(best, i);
        if cr != br {
            return cr < br;
        }
    }
    if cand.wildcard != best.wildcard {
        return !cand.wildcard;
    }
    // Specific method beats catch-all (`None`) on identical pattern; earlier index wins ties.
    if cand.method.is_some() != best.method.is_some() {
        return cand.method.is_some();
    }
    cand.index < best.index
}

fn try_match_route(
    rt: &CompiledRoute,
    path: &[String],
    cfg: RouterCfg,
) -> Option<Vec<(String, String)>> {
    if rt.wildcard {
        if path.len() < rt.segs.len() {
            return None;
        }
    } else {
        // Handle trailing slash tolerance when configured.
        let mut plen = path.len();
        if cfg.ignore_trailing_slash && plen > 1 && path.last().is_some_and(String::is_empty) {
            plen -= 1;
        }
        let mut rlen = rt.segs.len();
        if cfg.ignore_trailing_slash
            && rlen > 1
            && matches!(rt.segs.last(), Some(PatternSeg::Static(s)) if s.is_empty())
        {
            rlen -= 1;
        }
        if plen != rlen {
            return None;
        }
    }

    let mut params = Vec::new();
    for (p_seg, pat_seg) in path.iter().zip(&rt.segs) {
        match pat_seg {
            PatternSeg::Static(expected) => {
                let eq = if cfg.case_sensitive {
                    p_seg == expected
                } else {
                    p_seg.eq_ignore_ascii_case(expected)
                };
                if !eq {
                    return None;
                }
            }
            PatternSeg::Param(name) => {
                if p_seg.is_empty() || p_seg.chars().count() > cfg.max_param_length {
                    return None;
                }
                let decoded = percent_decode(p_seg)?;
                params.push((name.clone(), decoded));
            }
        }
    }
    if rt.wildcard {
        let rest = if rt.segs.is_empty() && path.len() == 1 && path[0].is_empty() {
            String::new()
        } else {
            path[rt.segs.len()..].join("/")
        };
        params.push(("*".to_owned(), rest));
    }
    Some(params)
}

fn percent_decode(input: &str) -> Option<String> {
    if !input.contains('%') {
        return Some(input.to_owned());
    }
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let pair = [*bytes.get(i + 1)?, *bytes.get(i + 2)?];
            let hex = str::from_utf8(&pair).ok()?;
            let val = u8::from_str_radix(hex, 16).ok()?;
            out.push(val);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

fn prefix_segment_count(prefix: &str, ignore_dups: bool) -> usize {
    let bytes = prefix.as_bytes();
    let mut n = 0usize;
    for i in 0..bytes.len() {
        if bytes[i] == b'/' && (!ignore_dups || i == 0 || bytes[i - 1] != b'/') {
            n += 1;
        }
    }
    n
}

fn slice_url(url: &str, mut segments: usize, ignore_dups: bool) -> String {
    let bytes = url.as_bytes();
    let mut i = 0usize;
    while segments > 0 {
        if ignore_dups {
            while i < bytes.len() && bytes[i] == b'/' {
                i += 1;
            }
        } else if i < bytes.len() && bytes[i] == b'/' {
            i += 1;
        }
        while i < bytes.len() && !matches!(bytes[i], b'/' | b'?' | b';' | b'#') {
            i += 1;
        }
        segments -= 1;
    }
    if i < url.len() {
        let rest = &url[i..];
        if rest.starts_with('/') {
            rest.to_owned()
        } else {
            format!("/{rest}")
        }
    } else {
        "/".to_owned()
    }
}
