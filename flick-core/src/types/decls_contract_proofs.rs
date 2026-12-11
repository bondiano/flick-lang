impl Checker<'_> {
    /// `proof name where lawful C T from value` in a module contract: the
    /// module declares the proof `name` that the dictionary of its value
    /// `value` is lawful at `C T`. A contract asks for such a bundle only,
    /// about a dictionary it requires by name.
    fn contract_proof(&mut self, member: &Node, requirements: &mut Vec<ModuleRequirement>) {
        let name = (member.nodes())
            .find(|n| n.kind == K::VarPat)
            .map(|n| n.text(self.text).trim().to_owned());
        let goal = member.nodes().find(|n| n.kind == K::LawfulGoal);
        let from = goal
            .and_then(super::proof_bundles::named_subject)
            .filter(|n| n.kind == K::NameExpr)
            .map(|n| n.text(self.text).trim().to_owned())
            .filter(|from| !from.contains('.'));
        let parameters = member.nodes().any(|n| n.kind == K::Params);
        let (Some(name), Some(goal), Some(from), false) = (name, goal, from, parameters) else {
            self.error(
                codes::T082,
                self.span(member),
                "a module contract requires a proof only as `proof name where lawful C T from \
                 value`, of a dictionary it requires",
            );
            return;
        };
        let Some(head) = goal
            .nodes()
            .next()
            .map(|n| self.ty(n, &Kind::Constraint, Free::Reject))
        else {
            return;
        };
        let twice = requirements
            .iter()
            .any(|r| matches!(r, ModuleRequirement::Proof { name: other, .. } if *other == name));
        if twice {
            self.error(
                codes::R008,
                self.span(member),
                format!("`{name}` is required more than once by this module contract"),
            );
            return;
        }
        requirements.push(ModuleRequirement::Proof { name, head, from });
    }

    /// Each proof a contract requires is about a value the contract
    /// requires, of the class's dictionary type.
    fn validate_contract_proofs(&mut self, members: &[&Node], requirements: &[ModuleRequirement]) {
        for requirement in requirements {
            let ModuleRequirement::Proof { name, head, from } = requirement else {
                continue;
            };
            let expected = super::module_contract::dictionary_type(head);
            let found = requirements.iter().find_map(|r| match r {
                ModuleRequirement::Value { name, ty } if name == from => Some(ty),
                _ => None,
            });
            let matches = matches!((expected, found), (Some(expected), Some(found))
                if api_diff::canonical_type(&expected) == api_diff::canonical_type(found));
            let member = members.iter().find(|m| {
                m.kind == K::ProofDecl
                    && (m.nodes().find(|n| n.kind == K::VarPat))
                        .is_some_and(|n| n.text(self.text).trim() == name)
            });
            if !matches && let Some(member) = member {
                self.error(
                    codes::T065,
                    self.span(member),
                    format!(
                        "`proof {name}` requires a declared value `{from}` whose type is the \
                         dictionary of `{}`",
                        self.show(head)
                    ),
                );
            }
        }
    }
}
