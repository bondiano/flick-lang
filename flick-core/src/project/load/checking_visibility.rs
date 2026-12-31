impl Checking<'_> {
    fn namespace_import_errors(
        &self,
        loaded: &Loaded,
        look: &dyn Look,
    ) -> Vec<Diagnostic> {
        let known = |name: &str| self.visible(loaded, look, name);
        let mut errors = Vec::new();
        for import in loaded
            .syntax
            .imports
            .iter()
            .chain(&loaded.syntax.inline_imports)
        {
            if let Some(raw) = look.exported(&import.module)
                && let Some(member) = &raw.member_of
                && !loaded.can_access_member(member)
                && known(&import.module).is_none()
                && known(&member.parent).is_some()
            {
                errors.push(Diagnostic::error(
                    codes::R018,
                    format!(
                        "module `{}` is not exported by `{}`",
                        import.module, member.parent
                    ),
                    import.span,
                ));
            }
        }
        errors
    }
}
