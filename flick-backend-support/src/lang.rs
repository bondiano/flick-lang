//! The lang items code generation knows by their role, found in the table
//! the program gives its backend: the built-in entities a backend has its
//! own representation of, whatever the library names them.
//!
//! An entity is the language's or a trusted official package's only when its
//! module is built in. A program's own module, which it compiles from source,
//! may bear a built-in name: without `std`, a project's module `List` is
//! ordinary code. So a role, or a function code generation knows by name,
//! counts only in a built-in module.

use std::collections::BTreeSet;

use flick_ir::Lang;
use flick_ir::LangItem;

/// The module and name of each lang item of a program, by [`Lang`], and the
/// program's own modules.
pub struct Known<'a> {
    items: Vec<Option<(&'a str, &'a str)>>,
    own: BTreeSet<String>,
    /// Tells it of the modules the two above do not name.
    is_own: Option<&'a (dyn Fn(&str) -> bool + Sync)>,
}

impl<'a> Known<'a> {
    /// The items of `table`, every module of which is built in, as in
    /// `Program.lang`; one whose role this compiler does not know is of no
    /// use to it.
    pub fn of(table: &'a [LangItem]) -> Known<'a> {
        Self::of_program(table, &[])
    }

    /// The items of `table` in a program whose own modules, those it compiles
    /// from source rather than builds in, are `own`. An item of an own module
    /// is none: only a built-in module declares roles, and an own module of
    /// the same name stands in its place.
    pub fn of_program(table: &'a [LangItem], own: &[&str]) -> Known<'a> {
        let own: BTreeSet<String> = own.iter().map(|&m| m.to_owned()).collect();
        let mut items = vec![None; Lang::ALL.len()];
        for item in table.iter().filter(|item| !own.contains(&item.module)) {
            if let Some(lang) = Lang::from_name(&item.lang) {
                items[lang as usize] = Some((item.module.as_str(), item.name.as_str()));
            }
        }
        Known {
            items,
            own,
            is_own: None,
        }
    }

    /// The same where only `is_own` tells all of the program's own modules.
    #[must_use]
    pub fn asking(self, is_own: &'a (dyn Fn(&str) -> bool + Sync)) -> Known<'a> {
        Known {
            is_own: Some(is_own),
            ..self
        }
    }

    /// The declared entity of a known role, when present in the program.
    pub fn get(&self, lang: Lang) -> Option<(&'a str, &'a str)> {
        self.items[lang as usize]
    }

    /// Whether `module.name` is the lang item `lang`.
    pub fn is(&self, lang: Lang, module: &str, name: &str) -> bool {
        self.items[lang as usize].is_some_and(|(m, n)| m == module && n == name)
    }

    /// Whether `module` is built in rather than one of the program's own: a
    /// function code generation knows by its module and name is that
    /// function only here.
    pub fn builtin(&self, module: &str) -> bool {
        !self.own.contains(module) && !self.is_own.is_some_and(|is_own| is_own(module))
    }
}

#[cfg(test)]
mod tests {
    use super::Known;
    use flick_ir::Lang;
    use flick_ir::LangItem;
    use flick_ir::Namespace;

    fn item(lang: &str, module: &str, name: &str) -> LangItem {
        LangItem {
            lang: lang.to_owned(),
            module: module.to_owned(),
            namespace: Namespace::Constructor,
            name: name.to_owned(),
            package: None,
        }
    }

    /// What the table says, whatever the library calls the entities.
    #[test]
    fn a_lang_item_is_what_the_table_says() {
        let table = [
            item("some", "Prelude", "Just"),
            item("no_such_role", "Prelude", "Some"),
        ];
        let known = Known::of(&table);
        assert!(known.is(Lang::Some, "Prelude", "Just"));
        assert!(!known.is(Lang::Some, "Prelude", "Some"));
        assert!(!known.is(Lang::None, "Prelude", "Nothing"));
        assert!(known.builtin("Prelude"));
    }

    /// A program's own module `List` is ordinary code: it declares no role
    /// and is no built-in module, whatever the table names.
    #[test]
    fn an_own_module_of_a_built_in_name_is_none_of_its_roles() {
        let table = [
            item("list_map", "List", "map"),
            item("some", "Prelude", "Some"),
        ];
        let known = Known::of_program(&table, &["List", "App.Main"]);
        assert!(!known.is(Lang::ListMap, "List", "map"));
        assert_eq!(known.get(Lang::ListMap), None);
        assert!(!known.builtin("List"));
        assert!(known.is(Lang::Some, "Prelude", "Some"));
        assert!(known.builtin("Prelude"));
    }
}
