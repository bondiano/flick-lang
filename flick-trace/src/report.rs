//! The resource report of `flick run --resources`: the regions of a run as
//! a tree, each named as in the projection; under each, the resources
//! acquired into it in the order they were added, each with the binding
//! that added its release and the Flick source line of the acquisition,
//! then the order its close released them. A region's children come
//! between the two, as they close before it.

use std::collections::BTreeMap;
use std::fmt::Write;

use crate::Event;

#[derive(Default)]
struct Region<'e> {
    name: String,
    kind: &'e str,
    phase: &'e str,
    children: Vec<i64>,
    opened: Vec<&'e Event>,
    released: Vec<i64>,
}

/// The report of `events`; a site under `root`, where the build that wrote
/// them lies, is written relative to it.
pub fn report(events: &[Event], root: &str) -> String {
    let mut regions: BTreeMap<i64, Region> = BTreeMap::new();
    let mut roots: Vec<i64> = Vec::new();
    let mut exit = "none";
    for e in events {
        match e.name.as_str() {
            "open" => {
                let name = if let Some(parent) = regions.get_mut(&e.parent) {
                    parent.children.push(e.owner);
                    format!("{}.{}", parent.name, parent.children.len())
                } else {
                    roots.push(e.owner);
                    roots.len().to_string()
                };
                let region = Region {
                    name,
                    kind: &e.kind,
                    phase: "open",
                    ..Region::default()
                };
                regions.insert(e.owner, region);
            }
            "exit" => exit = &e.exit,
            _ => {
                let Some(r) = regions.get_mut(&e.owner) else {
                    continue;
                };
                match e.name.as_str() {
                    "phase" => r.phase = &e.phase,
                    "fin" | "now" => r.opened.push(e),
                    "run" => r.released.push(e.place),
                    _ => {}
                }
            }
        }
    }
    let mut out = String::from("resources:\n");
    for id in &roots {
        region(&mut out, &regions, *id, 0, root);
    }
    let _ = writeln!(out, "exit {exit}");
    out
}

fn region(out: &mut String, regions: &BTreeMap<i64, Region>, id: i64, depth: usize, root: &str) {
    let r = &regions[&id];
    let pad = "  ".repeat(depth);
    let state = match r.phase {
        "C6" => String::new(),
        phase => format!(" (not closed: {phase})"),
    };
    let _ = writeln!(out, "{pad}{} {}{state}", r.kind, r.name);
    for e in &r.opened {
        let api = if e.api.is_empty() {
            "finalizer"
        } else {
            &e.api
        };
        let at_once = if e.name == "now" {
            ", closed at once: its region was closing"
        } else {
            ""
        };
        let site = site(&e.site, root);
        let _ = writeln!(out, "{pad}  opened #{} {api} {site}{at_once}", e.place);
    }
    for child in &r.children {
        region(out, regions, *child, depth + 1, root);
    }
    if !r.released.is_empty() {
        let order: Vec<String> = r.released.iter().map(|i| format!("#{i}")).collect();
        let _ = writeln!(out, "{pad}  closed {}", order.join(" "));
    }
    let kept: Vec<String> = (r.opened.iter())
        .filter(|e| !r.released.contains(&e.place))
        .map(|e| format!("#{}", e.place))
        .collect();
    if !kept.is_empty() {
        let _ = writeln!(out, "{pad}  not closed {}", kept.join(" "));
    }
}

/// `path:line` with `/` separators, relative to `root` when under it. A
/// relative site is relative to the generated code, as a Go `//line`
/// directive may stay: under `root` too, so what climbs to it goes.
fn site(site: &str, root: &str) -> String {
    if site.is_empty() {
        return "site unknown".into();
    }
    let site = site.replace('\\', "/");
    let site = site.strip_prefix("file://").unwrap_or(&site);
    let drive = site.as_bytes().get(1..3) == Some(b":/");
    if !site.starts_with('/') && !drive {
        let mut rest = site;
        while let Some(inner) = rest.strip_prefix("../").or_else(|| rest.strip_prefix("./")) {
            rest = inner;
        }
        return rest.to_owned();
    }
    let root = root.replace('\\', "/");
    let root = root.trim_end_matches('/');
    match site.strip_prefix(root).and_then(|s| s.strip_prefix('/')) {
        Some(rest) if !root.is_empty() => rest.to_owned(),
        _ => site.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse;

    #[test]
    fn regions_nest_and_list_their_resources_with_sites_and_close_order() {
        let trace = r#"{"e":"open","o":1,"p":0,"k":"main"}
{"e":"open","o":2,"p":1,"k":"scope"}
{"e":"fin","o":2,"i":1,"api":"acquire_release","at":"/app/src/main.fl:8"}
{"e":"open","o":3,"p":2,"k":"scope"}
{"e":"fin","o":3,"i":1,"api":"add_close"}
{"e":"phase","o":3,"c":"C5"}
{"e":"run","o":3,"i":1}
{"e":"now","o":3,"i":2,"api":"add_finalizer","at":"C:\\elsewhere\\lib.fl:3"}
{"e":"now","o":3,"i":3,"api":"add_finalizer","at":"../../../src/gen.fl:5"}
{"e":"run","o":3,"i":2}
{"e":"run","o":3,"i":3}
{"e":"phase","o":3,"c":"C6"}
{"e":"fin","o":2,"i":2,"api":"add_finalizer","at":"/app/src/main.fl:12"}
{"e":"fin","o":2,"i":3}
{"e":"phase","o":2,"c":"C5"}
{"e":"run","o":2,"i":3}
{"e":"run","o":2,"i":2}
{"e":"exit","x":"fail"}"#;
        let shown = report(&parse(trace).expect("a trace"), "/app/");
        assert_eq!(
            shown,
            "resources:
main 1 (not closed: open)
  scope 1.1 (not closed: C5)
    opened #1 acquire_release src/main.fl:8
    opened #2 add_finalizer src/main.fl:12
    opened #3 finalizer site unknown
    scope 1.1.1
      opened #1 add_close site unknown
      opened #2 add_finalizer C:/elsewhere/lib.fl:3, closed at once: its region was closing
      opened #3 add_finalizer src/gen.fl:5, closed at once: its region was closing
      closed #1 #2 #3
    closed #3 #2
    not closed #1
exit fail
"
        );
    }

    #[test]
    fn a_run_that_traced_nothing_has_no_regions() {
        assert_eq!(report(&[], ""), "resources:\nexit none\n");
    }
}
