//! The Go packages of a program: one for the code of each module, and one
//! for the types they share. `go build` compiles a package again when its files
//! or what it imports changed, so an edit costs its module, not the program.
//!
//! Names are those of a program in one package: each tells its module, and a
//! package imports the others with a dot.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::mem;

use flick_ir::{Binding, ItemKind, Module};

use crate::inline::lex::{Kind, Token, lex};

use super::{is_relative, names};

/// The Go module of a program.
const GO_MODULE: &str = "flick.app";

/// The package of the types, which names nothing of the modules.
const TYPES: &str = "types";

/// The package of the modules that cannot be apart.
const TOGETHER: &str = "together";

/// How the top-level names of a module start, before its name.
const TOP: [&str; 6] = ["F", "G", "I", "Init", "K", "V"];

/// The package of each module with code, by the name of the module.
pub type Packages = BTreeMap<String, String>;

/// The packages of `modules`, each given with the places of those its code may
/// name. `joined` are those with Go code of their own, which may name what such
/// code of another declares. Go refuses packages that import each other, so
/// modules on a cycle, and those between two cycles, are one package.
pub fn packages(modules: &[&str], uses: &[BTreeSet<usize>], joined: &[usize]) -> Packages {
    let mut to: Vec<BTreeSet<usize>> = uses.to_vec();
    for (at, &module) in joined.iter().enumerate().filter(|_| joined.len() > 1) {
        to[module].insert(joined[(at + 1) % joined.len()]);
    }
    let mut from = vec![BTreeSet::new(); modules.len()];
    for (at, named) in to.iter().enumerate() {
        for &other in named {
            from[other].insert(at);
        }
    }
    // a module that names none of those left, or that none of them names, is apart
    let mut apart = vec![false; modules.len()];
    let mut pending: Vec<usize> = (0..modules.len())
        .filter(|&at| to[at].is_empty() || from[at].is_empty())
        .collect();
    while let Some(at) = pending.pop() {
        if mem::replace(&mut apart[at], true) {
            continue;
        }
        for other in mem::take(&mut to[at]) {
            from[other].remove(&at);
            pending.extend(from[other].is_empty().then_some(other));
        }
        for other in mem::take(&mut from[at]) {
            to[other].remove(&at);
            pending.extend(to[other].is_empty().then_some(other));
        }
    }
    (modules.iter().enumerate())
        .map(|(at, &module)| {
            let package = if apart[at] {
                format!("m_{}", names::stem(module))
            } else {
                TOGETHER.to_owned()
            };
            (module.to_owned(), package)
        })
        .collect()
}

/// Whether `module` brings Go code of its own, in its text or in a file.
pub fn go_code(module: &Module) -> bool {
    !module.preambles.is_empty()
        || (module.items.iter()).any(|item| match &item.kind {
            ItemKind::Foreign(foreign) => match &foreign.binding {
                Binding::Inline(_) => true,
                binding => binding.from().is_some_and(is_relative),
            },
            _ => false,
        })
}

/// The files of a program of one package as those of a program of packages.
/// `modules` are its modules, with whether each brings Go code. `None` when the
/// program has to stay one package.
pub fn split(
    files: &[(String, String)],
    modules: &[(String, bool)],
) -> Option<Vec<(String, String)>> {
    let places: HashMap<String, usize> = (modules.iter().enumerate())
        .map(|(at, (module, _))| (names::file(module), at))
        .collect();
    let code: Vec<(usize, &str)> = (files.iter())
        .filter_map(|(name, text)| Some((*places.get(name)?, &**text)))
        .collect();
    let names: Vec<&str> = code.iter().map(|&(at, _)| &*modules[at].0).collect();
    // each a package of its own, to tell which ones a file names
    let alone = (names.iter().map(|&name| (name.to_owned(), name.to_owned()))).collect();
    let uses = (code.iter().zip(&names))
        .map(|((_, text), own)| {
            let used = named(&lex(text).ok()?, &alone);
            let other = |name: &&str| name != own && used.contains(name);
            Some((0..names.len()).filter(|&at| other(&names[at])).collect())
        })
        .collect::<Option<Vec<BTreeSet<usize>>>>()?;
    let joined: Vec<usize> = (0..code.len())
        .filter(|&at| modules[code[at].0].1)
        .collect();
    let packages = packages(&names, &uses, &joined);

    let (mut split, mut types) = (Vec::with_capacity(files.len()), Vec::new());
    for (name, text) in files {
        let (package, text) = if let Some(&at) = places.get(name) {
            let module = &*modules[at].0;
            (&packages[module], module_file(text, module, &packages)?)
        } else if name == "main.go" {
            split.push((name.clone(), main_file(text, &packages)?));
            continue;
        } else if name.starts_with("ffi") {
            // several modules that bring code are one package
            let package = &packages[names[*joined.first()?]];
            (package, with_imports(text, package, &packages)?)
        } else {
            types.push((name.clone(), text.clone()));
            continue;
        };
        split.push((path(package, name), text));
    }
    split.extend(shared_files(types, &packages)?);
    Some(split)
}

/// The path of the file `name` of `package` in the Go module.
pub(super) fn path(package: &str, name: &str) -> String {
    format!("{package}/{name}")
}

/// The constant each package declares, so that importing it is using it.
fn mark(package: &str) -> String {
    format!("P_{package}")
}

/// The file of a module in its package, from its code in a program of one
/// package. Its lines keep their numbers, which the code names. `None` when the
/// code is not Go.
pub(super) fn module_file(code: &str, module: &str, packages: &Packages) -> Option<String> {
    let package = packages.get(module)?;
    let file = with_imports(code, package, packages)?;
    Some(if package == TOGETHER {
        file
    } else {
        format!("{file}\nconst {} = 0\n", mark(package))
    })
}

/// `main.go`, which names the modules it starts.
pub(super) fn main_file(code: &str, packages: &Packages) -> Option<String> {
    with_imports(code, "main", packages)
}

/// The Go file `text`, of a module or beside one, in `package`, where it sees
/// the shared types and the modules it names. Its lines keep their numbers.
pub(super) fn with_imports(text: &str, package: &str, packages: &Packages) -> Option<String> {
    let tokens = lex(text).ok()?;
    let mut code = tokens.iter().filter(|token| token.kind != Kind::Semi);
    let clause = code.next().filter(|token| token.text == "package")?;
    let name = code.next()?;
    let mut imported = named(&tokens, packages);
    imported.insert(TYPES);
    imported.remove(package);
    let imports: Vec<String> = (imported.iter())
        .map(|other| format!(". \"{GO_MODULE}/{other}\""))
        .collect();
    let used: Vec<String> = imported.iter().map(|other| mark(other)).collect();
    Some(format!(
        "{}package {package}; import ({}){}\nconst _ = {}\n",
        &text[..clause.start],
        imports.join("; "),
        &text[name.end..],
        used.join(" + ")
    ))
}

/// The packages of the modules whose top-level names `tokens` have.
fn named<'a>(tokens: &[Token], packages: &'a Packages) -> BTreeSet<&'a str> {
    let stems: HashMap<String, &str> = (packages.iter())
        .map(|(module, package)| (names::stem(module), &**package))
        .collect();
    let mut found = BTreeSet::new();
    for token in tokens {
        let Some((kind, rest)) = token.text.split_once('_') else {
            continue;
        };
        // a module may have `__` in its name: take every one that fits
        let ends = |&at: &usize| at == rest.len() || rest.as_bytes()[at..].starts_with(b"__");
        if token.kind == Kind::Ident && TOP.contains(&kind) {
            found.extend(
                (0..=rest.len())
                    .filter(ends)
                    .filter_map(|at| stems.get(&rest[..at])),
            );
        }
    }
    found
}

/// The files of the shared types and of the package of the modules together.
/// `None` when a type names a module, which could not import the types then.
pub(super) fn shared_files(
    types: Vec<(String, String)>,
    packages: &Packages,
) -> Option<Vec<(String, String)>> {
    let declared = |package: &str| {
        let text = format!("package {package}\n\nconst {} = 0\n", mark(package));
        (path(package, &format!("{package}.go")), text)
    };
    let mut files = vec![declared(TYPES)];
    if packages.values().any(|package| package == TOGETHER) {
        files.push(declared(TOGETHER));
    }
    for (name, text) in types {
        if !named(&lex(&text).ok()?, packages).is_empty() {
            return None;
        }
        let rest = text.strip_prefix("package main")?;
        files.push((path(TYPES, &name), format!("package {TYPES}{rest}")));
    }
    Some(files)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn places(modules: &[&str], uses: &[&[usize]], joined: &[usize]) -> Vec<String> {
        let uses: Vec<BTreeSet<usize>> = (uses.iter())
            .map(|to| to.iter().copied().collect())
            .collect();
        let packages = packages(modules, &uses, joined);
        modules.iter().map(|&m| packages[m].clone()).collect()
    }

    #[test]
    fn modules_are_apart_unless_they_name_each_other() {
        let modules = ["A", "B.C", "D", "E", "F"];
        let apart = ["m_A", "m_B_C", "m_D", "m_E", "m_F"];
        assert_eq!(
            places(&modules, &[&[1, 2], &[2], &[], &[0], &[]], &[]),
            apart
        );
        // B.C and D name each other; A and E name them and are apart
        assert_eq!(
            places(&modules, &[&[1], &[2], &[1, 4], &[0], &[]], &[]),
            ["m_A", "together", "together", "m_E", "m_F"]
        );
        // what is between two cycles would be imported by one and import the other
        assert_eq!(
            places(&modules, &[&[1], &[0, 2], &[3], &[4], &[3]], &[]),
            ["together"; 5]
        );
    }

    #[test]
    fn modules_with_go_code_of_their_own_are_together() {
        let modules = ["A", "B", "C", "D"];
        let none: &[usize] = &[];
        assert_eq!(
            places(&modules, &[none; 4], &[1]),
            ["m_A", "m_B", "m_C", "m_D"]
        );
        assert_eq!(
            places(&modules, &[none; 4], &[0, 2]),
            ["together", "m_B", "together", "m_D"]
        );
        // B is between them
        assert_eq!(
            places(&modules, &[&[1], &[2], &[], &[0]], &[0, 2]),
            ["together", "together", "together", "m_D"]
        );
    }

    #[test]
    fn a_file_imports_the_packages_it_names_and_keeps_its_lines() {
        let packages: Packages = [("App.Main", "m_App_Main"), ("My__Lib", "m_My__Lib")]
            .iter()
            .chain(&[("Lib", "together"), ("Other", "together"), ("No", "m_No")])
            .map(|&(module, package)| (module.to_owned(), package.to_owned()))
            .collect();
        let code =
            "package main\n\nvar V_App_Main__x = F_My__Lib__f(\"F_No__f\", K_Lib__0) // I_No__i\n";
        let file = module_file(code, "App.Main", &packages).expect("a package");
        assert_eq!(
            file,
            "package m_App_Main; import (. \"flick.app/m_My__Lib\"; . \"flick.app/together\"; . \"flick.app/types\")\n\n\
             var V_App_Main__x = F_My__Lib__f(\"F_No__f\", K_Lib__0) // I_No__i\n\n\
             const _ = P_m_My__Lib + P_together + P_types\n\nconst P_m_App_Main = 0\n"
        );
        let file = module_file(code, "Lib", &packages).expect("a package");
        assert!(file.starts_with("package together; import ("), "{file}");
        assert!(!file.contains(". \"flick.app/together\""), "{file}");
        assert!(!file.contains("const P_"), "{file}");
        let main = "package main\n\nfunc main() { Init_My__Lib(); Init_No__item_0(); F_App_Main__main(nil) }\n";
        let main = main_file(main, &packages).expect("a package");
        assert!(
            main.contains("_ = P_m_App_Main + P_m_My__Lib + P_m_No + P_types"),
            "{main}"
        );
    }

    #[test]
    fn a_file_of_the_user_moves_to_the_package_of_its_module() {
        let none = Packages::new();
        let text = "// package main\n//go:build linux\n\npackage main // here\n\nfunc F_ж() {}\n";
        assert_eq!(
            with_imports(text, "m_App", &none).expect("a clause"),
            "// package main\n//go:build linux\n\n\
             package m_App; import (. \"flick.app/types\") // here\n\nfunc F_ж() {}\n\n\
             const _ = P_types\n"
        );
        assert_eq!(with_imports("func F() {}", "m_App", &none), None);
    }

    #[test]
    fn a_whole_program_has_the_files_of_its_packages() {
        let file = |name: &str, code: &str| (name.to_owned(), format!("package main\n\n{code}\n"));
        let files = [
            file(
                "m_App.go",
                "var V_App__x = F_Lib__f() // F_App__main F_Other__f",
            ),
            file("m_Lib.go", "func F_Lib__f() int32 { return own() }"),
            file("main.go", "func main() { F_App__main(nil) }"),
            file("ffi_lib.go", "func own() int32 { return 1 }"),
            file("own_types.go", "type T_App__Box struct{}"),
        ];
        let paths = |modules: &[(&str, bool)]| -> Option<Vec<String>> {
            let modules: Vec<(String, bool)> = (modules.iter())
                .map(|&(module, go)| (module.to_owned(), go))
                .collect();
            let files = split(&files, &modules)?;
            Some(files.into_iter().map(|(path, _)| path).collect())
        };
        assert_eq!(
            paths(&[("App", false), ("Gone", true), ("Lib", true)]).expect("packages"),
            [
                "m_App/m_App.go",
                "m_Lib/m_Lib.go",
                "main.go",
                "m_Lib/ffi_lib.go",
                "types/types.go",
                "types/own_types.go"
            ]
        );
        assert_eq!(
            paths(&[("App", true), ("Lib", true)]).expect("packages")[3],
            "together/ffi_lib.go"
        );
        // no module brings the file
        assert_eq!(paths(&[("App", false), ("Lib", false)]), None);
    }

    #[test]
    fn types_that_name_a_module_are_refused() {
        let packages = Packages::from([("App".to_owned(), "m_App".to_owned())]);
        let types = |body: &str| {
            let text = format!("package main\n\n{body}\n");
            shared_files(vec![("own_types.go".to_owned(), text)], &packages)
        };
        let files = types("type T_App__Box struct{}").expect("the types");
        let paths: Vec<&str> = files.iter().map(|(path, _)| &**path).collect();
        assert_eq!(paths, ["types/types.go", "types/own_types.go"]);
        assert!(files[1].1.starts_with("package types\n"));
        assert_eq!(types("var x = F_App__f"), None);
    }
}
