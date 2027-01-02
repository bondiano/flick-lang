//! Documentation code-block parsing, checking, and exemption verification.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::{env, fs, slice};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::fmt;
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::markdown::{Block, Mode, blocks};
use flick_core::project::{self, TargetOverride};
use flick_core::source::{FileId, SourceMap};
use flick_core::types;
use flick_test_support::par_map;

use super::source_packages::{DocHost, uses_source_package};
use super::{fingerprint, md_files, parse_diagnostics, root};

#[test]
fn docs_examples_parse() {
    let mut docs = Vec::new();
    md_files(&root().join("docs"), &mut docs);
    // the Russian explanations are sources of the generated reference pages,
    // checked there with the code their fence fails with
    docs.retain(|path| !path.to_string_lossy().contains("/error-translations/"));
    let mut errors = Vec::new();
    for path in docs {
        let markdown = fs::read_to_string(&path).expect("readable markdown");
        for block in blocks(&markdown) {
            let name = format!("{}:{}", path.display(), block.line);
            let mut found = parse_diagnostics(&name, &block.text);
            // a block that must fail may fail to parse, but only with the
            // diagnostics its fence names
            if block.mode == Mode::Fail {
                let named: Vec<String> = block
                    .codes
                    .iter()
                    .map(|code| short(code).to_owned())
                    .collect();
                found.retain(|(code, _)| !named.iter().any(|named| named == short(code)));
            }
            errors.extend(found.into_iter().map(|(_, rendered)| rendered));
        }
    }
    assert!(
        errors.is_empty(),
        "docs examples fail to parse:\n{}",
        errors.join("\n")
    );
}

/// Every block of the site's pages checks on its own, imports taken on trust:
/// hidden lines declare the names a fragment uses. A `fail` block must report
/// the codes its fence names and no other error, a checked block no error, and
/// an `ignore` block of the reference is a fragment the checker cannot compile,
/// listed with its reason in `docs/error-examples.txt`; that list may only
/// shrink, and changing an exempted example needs a new reviewed line.
#[test]
fn docs_examples_check() {
    let mut pages = Vec::new();
    md_files(&root().join("docs/src/content/docs"), &mut pages);
    // the examples' READMEs whose blocks stand on their own
    pages.push(root().join("examples/typed-interpreter/README.md"));
    pages.push(root().join("examples/exchange/README.md"));
    pages.push(root().join("examples/exchange/README.ru.md"));
    pages.push(root().join("examples/monad-choice/README.md"));
    pages.push(root().join("examples/monad-choice/README.ru.md"));
    pages.sort();
    let exemptions = exemptions();
    let _ = types::builtins();
    let results = par_map(&pages, |path| {
        let mut seen = BTreeSet::new();
        let mut failures = Vec::new();
        let mut counts = Counts::default();
        let markdown = fs::read_to_string(path).expect("readable markdown");
        let page = path
            .strip_prefix(root())
            .unwrap_or(path)
            .display()
            .to_string();
        for block in blocks(&markdown) {
            if block.mode == Mode::Ignore {
                ignored(
                    &page,
                    &block,
                    &exemptions,
                    &mut seen,
                    &mut counts,
                    &mut failures,
                );
            } else {
                checked(&page, &block, &mut counts, &mut failures);
            }
        }
        (seen, counts, failures)
    });
    let mut seen = BTreeSet::new();
    let mut failures = Vec::new();
    let mut counts = Counts::default();
    for (page_seen, page_counts, page_failures) in results {
        seen.extend(page_seen);
        counts.checked += page_counts.checked;
        counts.failed += page_counts.failed;
        counts.valid += page_counts.valid;
        counts.exempt += page_counts.exempt;
        failures.extend(page_failures);
    }
    // every exemption covers an ignored example of the English page and of
    // its translation, and no example is left unexplained
    assert!(
        counts.exempt >= exemptions.len(),
        "{} ignored examples for {} exemptions",
        counts.exempt,
        exemptions.len()
    );
    for exemption in &exemptions {
        if !seen.contains(&(exemption.code.clone(), exemption.fingerprint.clone())) {
            failures.push(format!(
                "docs/error-examples.txt lists {} {} ({}), but no ignored example has that text",
                exemption.code, exemption.fingerprint, exemption.reason
            ));
        }
    }
    assert!(
        counts.checked > 300,
        "only {} docs examples were checked",
        counts.checked
    );
    assert!(
        failures.is_empty(),
        "docs examples do not check as their fences say:\n{}",
        failures.join("\n")
    );
    // the counts of what each kind of example does may only grow where
    // examples are repaired
    assert!(
        counts.failed >= 3 && counts.valid >= 80,
        "only {} examples report the code of their page and {} check as valid programs",
        counts.failed,
        counts.valid
    );
}

/// What the examples of the site's pages turned out to be.
#[derive(Default)]
struct Counts {
    checked: usize,
    failed: usize,
    valid: usize,
    exempt: usize,
}

/// An `ignore` block: a reviewed exemption of the reference, or elsewhere an
/// inline reason of the fence itself.
fn ignored(
    page: &str,
    block: &Block,
    exemptions: &[Exemption],
    seen: &mut BTreeSet<(String, String)>,
    counts: &mut Counts,
    failures: &mut Vec<String>,
) {
    let line = block.line;
    counts.exempt += 1;
    let Some(code) = page_code(page) else {
        if block.reason.trim().len() < MIN_REASON {
            failures.push(format!(
                "{page}:{line}: an `ignore` block must say why it cannot be checked:\
                 \n```flick ignore the reason\n```"
            ));
        }
        return;
    };
    if !block.reason.is_empty() {
        failures.push(format!(
            "{page}:{line}: the reason of a reference example is reviewed in docs/error-examples.txt, not in the fence"
        ));
    }
    let print = fingerprint(&block.text);
    if exemptions
        .iter()
        .any(|e| e.code == code && e.fingerprint == print)
    {
        seen.insert((code, print));
    } else {
        failures.push(format!(
            "{page}:{line}: this example is neither checked nor exempted; \
             if it cannot be compiled, add a reviewed line to docs/error-examples.txt:\n\
             {code} {print} <why the checker cannot compile it>"
        ));
    }
}

/// A `fail` or checked block, as its fence says.
fn checked(page: &str, block: &Block, counts: &mut Counts, failures: &mut Vec<String>) {
    let line = block.line;
    counts.checked += 1;
    let prove = page_code(page)
        .is_some_and(|code| matches!(code.as_str(), "T087" | "T088" | "T089"))
        || block
            .codes
            .iter()
            .any(|code| matches!(short(code), "T087" | "T088" | "T089"));
    let mut sources = SourceMap::default();
    let (file, diagnostics) = if !prove && uses_source_package(&block.text) {
        let path = PathBuf::from(format!("/{page}:{line}.fl"));
        let host = DocHost {
            path: path.clone(),
            text: block.text.clone(),
        };
        let target = TargetOverride {
            effect_adapter: Some(true),
            ..Default::default()
        };
        let (mut diags, _, _) = project::compile_for(
            &host,
            &mut sources,
            None,
            slice::from_ref(&path),
            None,
            Some(&target),
            None,
        );
        // Standalone doc fragments take non-official project imports on trust,
        // matching `flick_core::check_with_packages`.
        if !block.codes.iter().any(|c| short(c) == "R003") {
            diags.retain(|d| d.code != codes::R003);
        }
        let existing = sources
            .files()
            .enumerate()
            .find(|(_, f)| f.path == path.display().to_string())
            .map(|(i, _)| FileId::new(u32::try_from(i).expect("file id")));
        let file =
            existing.unwrap_or_else(|| sources.add(format!("{page}:{line}"), block.text.as_str()));
        (file, diags)
    } else {
        let file = sources.add(format!("{page}:{line}"), block.text.as_str());
        let diags = if prove {
            #[cfg(feature = "contracts")]
            {
                flick_core::prove_with_packages(&sources, file, IMPLICIT_PACKAGES)
            }
            #[cfg(not(feature = "contracts"))]
            {
                failures.push(format!(
                    "{page}:{line}: this example requires the `contracts` Cargo feature"
                ));
                return;
            }
        } else {
            flick_core::check_with_packages(&sources, file, IMPLICIT_PACKAGES)
        };
        (file, diags)
    };
    // a `keep` block shows the long form T097 or T141 would rewrite
    let diagnostics: Vec<_> = diagnostics
        .into_iter()
        .filter(|d| !(block.mode == Mode::Keep && fmt::canonical::CODES.contains(&d.code)))
        .collect();
    let found: Vec<String> = diagnostics
        .iter()
        .map(|d| {
            let code = d.code.to_string();
            short(&code).to_owned()
        })
        .collect();
    let errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    if block.mode == Mode::Fail {
        counts.failed += 1;
        failed_as_fenced(page, block, &found, &errors, failures);
    } else {
        if errors.is_empty() {
            counts.valid += 1;
        }
        failures.extend(errors.iter().map(|d| {
            let at = d
                .span
                .map_or(0, |s| sources.get(file).line_col(s.start).0 as usize);
            format!("{page}:{}: {} {}", line + at, d.code, d.message)
        }));
    }
}

/// The failures of a `fail` block: it must name the codes it reports, and
/// report the codes it names.
fn failed_as_fenced(
    page: &str,
    block: &Block,
    found: &[String],
    errors: &[&Diagnostic],
    failures: &mut Vec<String>,
) {
    let line = block.line;
    if block.codes.is_empty() {
        failures.push(format!(
            "{page}:{line}: a `fail` block must name the code it expects:\n\
             ```flick fail {}```",
            page_code(page).unwrap_or_else(|| "T010".to_owned())
        ));
        return;
    }
    for code in &block.codes {
        let code = short(code);
        if !found.iter().any(|found| found == code) {
            failures.push(format!(
                "{page}:{line}: expected {code}, got {}",
                if found.is_empty() {
                    "no diagnostic".to_owned()
                } else {
                    found.join(", ")
                }
            ));
        }
    }
    let unexpected: Vec<String> = errors
        .iter()
        .map(|d| {
            let code = d.code.to_string();
            short(&code).to_owned()
        })
        .filter(|code| !block.codes.iter().any(|wanted| short(wanted) == code))
        .collect();
    if !unexpected.is_empty() {
        failures.push(format!(
            "{page}:{line}: besides the codes it names, the block reports {}",
            unexpected.join(", ")
        ));
    }
}

/// An example the checker cannot compile, with the reason it may not.
struct Exemption {
    code: String,
    fingerprint: String,
    reason: String,
}

/// The reviewed exemptions of `docs/error-examples.txt`: one line per
/// `flick ignore` example, `CODE FINGERPRINT a reason of at least 20 characters`.
fn exemptions() -> Vec<Exemption> {
    let path = root().join("docs/error-examples.txt");
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|err| panic!("{} is readable: {err}", path.display()));
    let mut exemptions = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut words = line.splitn(3, char::is_whitespace);
        let (Some(code), Some(print), Some(reason)) = (words.next(), words.next(), words.next())
        else {
            panic!(
                "{}:{}: expected `CODE FINGERPRINT reason`",
                path.display(),
                index + 1
            );
        };
        assert!(
            codes::lookup(&format!("FLICK-{code}")).is_some(),
            "{}:{}: `{code}` is not a diagnostic code",
            path.display(),
            index + 1
        );
        assert!(
            reason.trim().len() >= MIN_REASON,
            "{}:{}: the reason says too little",
            path.display(),
            index + 1
        );
        assert!(
            !exemptions
                .iter()
                .any(|e: &Exemption| e.code == code && e.fingerprint == print),
            "{}:{}: listed twice",
            path.display(),
            index + 1
        );
        exemptions.push(Exemption {
            code: code.to_owned(),
            fingerprint: print.to_owned(),
            reason: reason.to_owned(),
        });
    }
    exemptions
}

/// The fewest characters an `ignore` reason can have to say anything.
const MIN_REASON: usize = 20;

/// `TRIAGE_CODE=T010 cargo test --test corpus dump -- --ignored --nocapture`
/// prints what each example of an explanation reports today (the `~dump`
/// filter of `just e2e-tests` keeps it out of the e2e set).
#[test]
#[ignore = "debug helper"]
fn dump_explanations() {
    let only = env::var("TRIAGE_CODE").ok();
    let mut files = Vec::new();
    md_files(
        &root().join("flick-diagnostics/src/diagnostics/explain"),
        &mut files,
    );
    files.sort();
    if let Some(only) = &only {
        files.retain(|path| path.file_stem().is_some_and(|name| name == only.as_str()));
    }
    for path in files {
        let code = path
            .file_stem()
            .expect("a code name")
            .to_string_lossy()
            .into_owned();
        let markdown = fs::read_to_string(&path).expect("readable explanation");
        for block in blocks(&markdown) {
            let mut sources = SourceMap::default();
            let file = sources.add(code.clone(), block.text.as_str());
            let diagnostics = flick_core::check_with_packages(&sources, file, IMPLICIT_PACKAGES);
            let found: Vec<String> = diagnostics
                .iter()
                .map(|d| {
                    let code = d.code.to_string();
                    let short = short(&code).to_owned();
                    match d.severity {
                        Severity::Error => short,
                        _ => format!("{short}?"),
                    }
                })
                .collect();
            if only.is_some() {
                println!(
                    "{code}:{line} {mode:?}",
                    line = block.line,
                    mode = block.mode
                );
                for d in &diagnostics {
                    println!("    {:?} {}", d.severity, d.message);
                }
            } else {
                println!(
                    "{code}|{line}|{mode:?}|{found}|{print}",
                    line = block.line,
                    mode = block.mode,
                    print = fingerprint(&block.text),
                    found = if found.is_empty() {
                        "clean".to_owned()
                    } else {
                        found.join(",")
                    },
                );
            }
        }
    }
}

/// `code` without its `FLICK-` prefix, as a fence names it.
fn short(code: &str) -> &str {
    code.strip_prefix("FLICK-").unwrap_or(code)
}

/// The code of a generated reference page, `reference/errors/flick-t010.md`.
fn page_code(page: &str) -> Option<String> {
    let name = page.rsplit('/').next()?.strip_suffix(".md")?;
    let short = name.strip_prefix("flick-")?;
    (short.len() == 4).then(|| short.to_ascii_uppercase())
}
