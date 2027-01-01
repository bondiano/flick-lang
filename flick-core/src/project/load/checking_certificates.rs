impl Checking<'_> {
    /// Where a contract of `loaded` asks for a proof, with the module that
    /// declares it: a `pack`, and a static argument of a parameterized
    /// module. A module that is itself a parameter certifies only by its own
    /// contract: the application that supplies it replays the proof.
    fn certificate_uses(
        &self,
        loaded: &Loaded,
        typing: &types::Typing,
        look: &dyn Look,
        lookup: &dyn Fn(&str) -> Option<Interface>,
        contracts: &dyn Fn(&str) -> Option<Interface>,
    ) -> Vec<(Span, String, String)> {
        let mut uses = typing.certified.clone();
        if let Some(context) = &loaded.virtual_of {
            for binding in &context.capture.bindings {
                let signature = Self::binding_signature(&binding.origin, lookup, contracts);
                let actual = Self::argument_interface(&binding.argument, lookup, contracts);
                let (Some(signature), Some(actual)) = (signature, actual) else {
                    continue;
                };
                let types::Form::ModuleContract { requirements } = &signature.definition().form
                else {
                    continue;
                };
                for requirement in requirements {
                    if let types::ModuleRequirement::Proof { name, .. } = requirement
                        && actual.certificates.iter().any(|c| c.proof == *name)
                    {
                        uses.push((context.at, actual.module.clone(), name.clone()));
                    }
                }
            }
        }
        uses.retain(|(_, module, _)| {
            look.loaded(module).is_some() || self.precompiled.package_of(module).is_some()
        });
        uses.dedup();
        // it replays the proofs of other modules
        if !uses.is_empty() {
            look.untracked();
        }
        uses
    }
}
