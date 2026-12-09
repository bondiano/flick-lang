//! Trusted providers: the sources of an official package that may declare
//! what the compiler relies on, `@lang` roles and `flick:` runtime bindings.
//! A trusted package is built into the run, its modules package-less in the
//! IR as the compiler's own; any other source of it loads as an ordinary
//! source package, whose roles are `FLICK-R016`.

use std::path::Path;

use super::config::{OFFICIAL_REPOSITORY, Source};

/// Whether `source` is a release of the official package `name`: the
/// official repository at a `std-v` tag, in that package's directory.
pub fn is_official_release(name: &str, source: &Source) -> bool {
    matches!(source, Source::Git { url, tag, subdir }
        if url == OFFICIAL_REPOSITORY
            && tag.starts_with("std-v")
            && subdir.as_deref() == Some(&format!("packages/{name}")))
}

/// Whether `dir` is the official package `name` of a checkout of the
/// compiler's repository.
pub fn is_checkout_package(name: &str, dir: &Path) -> bool {
    let Some(root) = dir.parent().and_then(Path::parent) else {
        return false;
    };
    dir.file_name().is_some_and(|n| n == name)
        && dir
            .parent()
            .and_then(Path::file_name)
            .is_some_and(|n| n == "packages")
        && root.join("flick-core/Cargo.toml").is_file()
        && root.join(".cargo/config.toml").is_file()
        && dir.join("src/modules.txt").is_file()
}

/// Whether the official package `name` from `source`, read from `dir`, is
/// trusted: an official release, or the package of the checkout the run
/// develops the compiler in, `checkout`. A copy or a fork elsewhere is not;
/// `FLICK_STD_PATH` trusts the packages it names without asking.
pub fn is_trusted(name: &str, source: &Source, dir: &Path, checkout: Option<&Path>) -> bool {
    is_official_release(name, source) || checkout.is_some_and(|own| same_dir(own, dir))
}

fn same_dir(a: &Path, b: &Path) -> bool {
    a == b
        || a.canonicalize()
            .is_ok_and(|a| b.canonicalize().is_ok_and(|b| a == b))
}

#[cfg(test)]
mod tests {
    use std::path::Path;
    use std::{env, fs, process};

    use super::{is_checkout_package, is_official_release, is_trusted};
    use crate::project::config::{OFFICIAL_REPOSITORY, Source, official_source};

    fn git(url: &str, tag: &str, subdir: &str) -> Source {
        Source::Git {
            url: url.to_owned(),
            tag: tag.to_owned(),
            subdir: Some(subdir.to_owned()),
        }
    }

    #[test]
    fn only_a_release_of_the_official_repository_is_official() {
        assert!(is_official_release("std", &official_source("std", "0.3.0")));
        assert!(is_official_release(
            "http",
            &official_source("http", "0.2.1")
        ));
        let fork = "https://github.com/someone/flick-lang";
        assert!(!is_official_release(
            "std",
            &git(fork, "std-v0.3.0", "packages/std")
        ));
        // another tag, or another package's directory
        assert!(!is_official_release(
            "std",
            &git(OFFICIAL_REPOSITORY, "main", "packages/std")
        ));
        assert!(!is_official_release(
            "std",
            &git(OFFICIAL_REPOSITORY, "std-v0.3.0", "packages/http")
        ));
        assert!(!is_official_release("std", &Source::Path("../std".into())));
        let tarball = Source::Url {
            url: "https://example.com/std.tgz".into(),
            sha256: "ab".repeat(32),
        };
        assert!(!is_official_release("std", &tarball));
    }

    #[test]
    fn only_the_checkout_of_the_run_and_releases_are_trusted() {
        let checkout = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("the repository");
        let std = checkout.join("packages/std");
        assert!(is_checkout_package("std", &std));
        assert!(!is_checkout_package("http", &std));
        let path = Source::Path("../std".into());
        assert!(is_trusted("std", &path, &std, Some(&std)));
        // a checkout of the compiler, but not the one the run develops in
        assert!(!is_trusted("std", &path, &std, None));

        let root = env::temp_dir().join(format!("flick-trust-{}", process::id()));
        let copy = root.join("packages/std");
        fs::create_dir_all(copy.join("src")).expect("dir");
        fs::write(copy.join("src/modules.txt"), "").expect("write");
        assert!(!is_checkout_package("std", &copy));
        assert!(!is_trusted("std", &path, &copy, Some(&std)));
        let released = official_source("std", "0.3.0");
        assert!(is_trusted("std", &released, &copy, None));
        fs::remove_dir_all(&root).expect("cleanup");
    }
}
