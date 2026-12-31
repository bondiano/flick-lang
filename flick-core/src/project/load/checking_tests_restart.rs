//! Processes that start from what one that ended too early left, or from a
//! store that lost a part.

use std::ptr;
use std::sync::Mutex;

use super::*;

const ROOTS: [&str; 3] = ["/p/src/A/Base.fl", "/p/src/A/Use.fl", "/p/src/A/Other.fl"];

/// Three modules, of which `A.Use` checks only while `x` is a `Float`.
fn project(x: &str) -> Memory {
    let base = format!("module A.Base exposing (x)\nx : {x}\nlet x = 1\n");
    let other = "module A.Other exposing (o)\no : Float\nlet o = 2\n";
    let texts = [base.as_str(), USE, other];
    Memory(
        (ROOTS.iter().zip(texts))
            .map(|(path, text)| (PathBuf::from(path), text.to_owned()))
            .collect(),
    )
}

/// What a run says, in files of other numbers for each `shift`, and how many
/// modules it took from the store of `cache`.
fn told(host: &Memory, mode: Mode, cache: Option<&mut ModuleCache>, shift: usize) -> (Said, usize) {
    let roots = ROOTS.map(PathBuf::from);
    let mut none = ModuleCache::default();
    let stored = cache.is_some();
    let cache = cache.unwrap_or(&mut none);
    let said = said_for(
        host,
        &roots,
        mode,
        stored.then_some(&mut *cache),
        shift,
        |_| {},
    );
    (said, cache.taken())
}

/// The values of a run are saved before the graph that names them, so a
/// process that ends in between leaves the graph of the run before it. A
/// store also forgets values to stay small. Whatever is gone, the next
/// process says what a clean one says.
#[test]
fn a_store_with_any_part_gone_changes_nothing_a_run_says() {
    let [first, next] = ["Float", "Int"].map(project);
    for mode in [Mode::Check, Mode::Compile] {
        let clean = |host: &Memory, shift| told(host, mode, None, shift).0;
        assert_ne!(clean(&first, 0).0, clean(&next, 0).0, "it breaks `A.Use`");
        // files have other numbers in another process
        let clean = [0, 1, 2].map(|shift| [&first, &next].map(|host| clean(host, shift)));
        let saved = Saved::default();
        let mut stores = Vec::new();
        for host in [&first, &next] {
            told(
                host,
                mode,
                Some(&mut ModuleCache::of_process("one", &saved)),
                0,
            );
            stores.push(saved.lock().expect("the store").clone());
        }
        let [before, after] = &stores[..] else {
            unreachable!("two runs")
        };
        let mut left = vec![("nothing gone".to_owned(), after.clone())];
        for (name, bytes) in after {
            let mut without = after.clone();
            without.remove(name);
            left.push((format!("{name} gone"), without));
            // a graph keeps its name, and a value never changes under its own
            if let Some(old) = before.get(name).filter(|old| *old != bytes) {
                let mut unpublished = after.clone();
                unpublished.insert(name.clone(), old.clone());
                left.push(("the last graph unpublished".to_owned(), unpublished));
            }
        }
        assert!(left.len() > after.len() + 1, "one graph changed");
        for (n, (what, store)) in left.into_iter().enumerate() {
            for (host, clean) in [&first, &next].into_iter().zip(&clean[n % 3]) {
                let saved: Saved = Arc::new(Mutex::new(store.clone()));
                let mut process = ModuleCache::of_process("one", &saved);
                let (said, taken) = told(host, mode, Some(&mut process), n % 3);
                assert_eq!(said.0, clean.0, "{what}");
                for (module, clean) in &clean.1 {
                    assert!(said.1.get(module) == Some(clean), "{module}: {what}");
                }
                if n == 0 && ptr::eq(host, &raw const first) {
                    assert_eq!(taken, 3, "the text that comes back");
                }
            }
        }
    }
}
