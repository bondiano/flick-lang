//! Go identifiers of what the IR names. A program is one package, or several
//! that see each other's names without a qualifier, so a top-level name carries
//! its module and is exported; a local is unique in its definition.

use std::fmt::Write;

/// `name` with every character Go does not allow in an identifier escaped, and
/// the `_` of what would be read as an escape: `a_x24_1` is not `a$1`.
fn mangle(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for (at, c) in name.char_indices() {
        if c.is_ascii_alphanumeric() || (c == '_' && !starts_escape(&name[at..])) {
            out.push(c);
        } else {
            let _ = write!(out, "_x{:x}_", u32::from(c));
        }
    }
    out
}

/// Whether `_x`, hexadecimal digits and an `_`, or what is escaped by one, are
/// first in `rest`.
fn starts_escape(rest: &str) -> bool {
    let Some(digits) = rest.strip_prefix("_x") else {
        return false;
    };
    let after = digits.trim_start_matches(|c| matches!(c, '0'..='9' | 'a'..='f'));
    after.len() < digits.len() && after.starts_with(|c: char| !c.is_ascii_alphanumeric())
}

/// What the names of a module's code and of its file have of its name.
pub fn stem(module: &str) -> String {
    mangle(&module.replace('.', "_"))
}

fn top(prefix: &str, module: &str, name: &str) -> String {
    format!("{prefix}_{}__{}", stem(module), mangle(name))
}

/// The variable of a top-level value that is not a function.
pub fn var(module: &str, name: &str) -> String {
    top("V", module, name)
}

/// The Go function of a top-level function, taking every argument at once.
pub fn func(module: &str, name: &str) -> String {
    top("F", module, name)
}

/// The function running a group of mutually tail-recursive functions,
/// named after its first member.
pub fn group(module: &str, first: &str) -> String {
    top("G", module, first)
}

/// The dictionary of an instance, or the function of its context making it.
pub fn instance(module: &str, name: &str) -> String {
    top("I", module, name)
}

/// The Go type of the values of a constructor that has one of its own.
pub fn own_type(module: &str, constructor: &str) -> String {
    top("T", module, constructor)
}

/// The Go value struct type of a non-parameterized closed ADT.
pub fn adt_type(module: &str, name: &str) -> String {
    top("A", module, name)
}

/// The Go value struct type of a concrete instantiation of a parameterized closed ADT.
pub fn adt_inst_type(module: &str, name: &str, hash: u64) -> String {
    format!("{}__{hash:016x}", top("AI", module, name))
}

/// The package variable of a value a module makes once.
pub fn once(module: &str, index: usize) -> String {
    top("K", module, &index.to_string())
}

/// The function that initializes the top-level values of a module.
pub fn init(module: &str) -> String {
    format!("Init_{}", stem(module))
}

/// The initializer of one reached top-level item, by the first name it
/// defines.
pub fn item_init(module: &str, name: &str) -> String {
    format!("{}__item_{}", init(module), mangle(name))
}

/// The file of a module's code. `go build` reads the last `_` part of a file
/// name in lower case as a constraint, `_test` as a test `go test` runs and
/// `_linux` or `_386` as a platform, so such a name ends in `-`, which no
/// mangled name has: a test companion `App.Users$test`, or `App.Users_linux`.
pub fn file(module: &str) -> String {
    let stem = stem(module);
    let last = stem.rsplit('_').next().unwrap_or_default();
    let constraint =
        !last.is_empty() && (last.bytes()).all(|b| b.is_ascii_lowercase() || b.is_ascii_digit());
    format!("m_{stem}{}.go", if constraint { "-" } else { "" })
}

pub fn local(name: &str) -> String {
    format!("l_{}", mangle(name))
}

/// A Go string literal; everything outside printable ASCII is escaped.
pub fn string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            ' '..='~' => out.push(c),
            c if u32::from(c) <= 0xFFFF => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => {
                let _ = write!(out, "\\U{:08x}", u32::from(c));
            }
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_go_identifiers() {
        assert_eq!(var("App.Main", "main"), "V_App_Main__main");
        assert_eq!(
            func("Prelude", "$default_Foldable_fold_map"),
            "F_Prelude___x24_default_Foldable_fold_map"
        );
        assert_eq!(local("x'"), "l_x_x27_");
        // a name that has an escape in it is another one
        assert_eq!(local("light$1"), "l_light_x24_1");
        assert_eq!(local("light_x24_1"), "l_light_x5f_x24_1");
        assert_eq!(local("a$x24_"), "l_a_x24_x24_");
        assert_eq!(local("a_x24$"), "l_a_x5f_x24_x24_");
        assert_eq!(local("_x_max_x2"), "l__x_max_x2");
        assert_eq!(string("a\"\n\u{1F30D}"), "\"a\\\"\\u000a\\U0001f30d\"");
    }

    #[test]
    fn no_file_of_a_module_is_one_go_build_leaves_out() {
        assert_eq!(file("App.Users"), "m_App_Users.go");
        assert_eq!(file("App.Users$test"), "m_App_Users_x24_test-.go");
        assert_eq!(file("App.Users_test"), "m_App_Users_test-.go");
        assert_eq!(file("test"), "m_test-.go");
        assert_eq!(file("App.Users_linux"), "m_App_Users_linux-.go");
        assert_eq!(file("App.Users_386"), "m_App_Users_386-.go");
        // two modules never share a file
        assert_eq!(file("App.Users_test_"), "m_App_Users_test_.go");
    }
}
