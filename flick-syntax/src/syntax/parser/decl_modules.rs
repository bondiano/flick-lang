pub(super) fn module_path(p: &mut Parser) {
    path_of(p, false);
}

/// The module an import names, after its package where the path alone is
/// another module's: `std.Duration`.
fn imported_path(p: &mut Parser) {
    path_of(p, true);
}

fn path_of(p: &mut Parser, packaged: bool) {
    let m = p.start();
    if packaged && p.at(K::Ident) && p.nth(1) == K::Dot && p.nth(2) == K::Con {
        p.bump();
        p.bump();
    }
    if p.expect(K::Con) {
        while expr::path_continues(p) && p.toks[p.pos + 1].kind == K::Con {
            p.bump();
            p.bump();
        }
    }
    p.complete(m, K::ModulePath);
}

fn module_header(p: &mut Parser) {
    let m = p.start();
    if p.at_word("private") {
        p.bump();
    }
    p.bump();
    module_path(p);
    while p.at(K::LParen) {
        let group = p.start();
        p.delimited(K::RParen, module_param);
        p.complete(group, K::ModuleParamGroup);
    }
    if p.eat(K::Colon) {
        let result = p.start();
        module_signature(p);
        p.complete(result, K::ModuleResult);
    }
    if p.at(K::ExposingKw) {
        exposing(p, export_item);
    }
    if p.eat(K::Eq) {
        if at_module_expr(p) {
            module_expr(p);
            p.complete(m, K::ModuleApplyDecl);
        } else {
            p.body(K::Members, top_decl);
            p.complete(m, K::InlineModuleDecl);
        }
    } else {
        p.complete(m, K::ModuleHeader);
    }
}

fn module_param(p: &mut Parser) {
    let m = p.start();
    if p.expect(K::Con) && p.expect(K::Colon) {
        module_signature(p);
    }
    p.complete(m, K::ModuleParam);
}

fn module_apply_decl(p: &mut Parser) {
    let m = p.start();
    p.bump();
    p.bump();
    if p.expect(K::Eq) {
        module_expr(p);
    }
    p.complete(m, K::ModuleApplyDecl);
}

fn at_module_expr_at(p: &Parser, offset: usize) -> bool {
    matches!(p.nth(offset), K::Con | K::LParen)
        || p.nth(offset) == K::ModuleKw && p.nth(offset + 1) == K::LParen
}

fn at_module_expr(p: &Parser) -> bool {
    at_module_expr_at(p, 0)
}

fn module_expr(p: &mut Parser) -> Option<Done> {
    if !p.enter() {
        return None;
    }
    let mut lhs = if p.at(K::ModuleKw) {
        let m = p.start();
        p.bump();
        while p.at(K::LParen) {
            let group = p.start();
            p.delimited(K::RParen, module_param);
            p.complete(group, K::ModuleParamGroup);
        }
        if p.expect(K::Arrow) {
            if at_module_expr(p) {
                module_expr(p);
            } else {
                p.body(K::Members, top_decl);
            }
        }
        p.complete(m, K::ModuleParamExpr)
    } else if p.at(K::LParen) {
        let m = p.start();
        p.bump();
        p.push(Ctx::Bracket);
        module_expr(p);
        let annotated = p.eat(K::Colon);
        if annotated {
            module_signature(p);
        }
        p.pop();
        p.expect(K::RParen);
        p.complete(
            m,
            if annotated {
                K::ModuleAnnotExpr
            } else {
                K::ModuleParenExpr
            },
        )
    } else {
        let m = p.start();
        if p.at(K::Con) {
            module_path(p);
        } else {
            p.error_expected("a named module, not a `Module Sig` value");
            p.recover();
        }
        // Keep paths directly visible in the expression tree.
        p.complete(m, K::ModuleParenExpr)
    };
    while p.at(K::LParen) {
        let m = p.precede(lhs);
        p.delimited(K::RParen, |p| {
            module_expr(p);
        });
        lhs = p.complete(m, K::ModuleApplyExpr);
    }
    p.leave();
    Some(lhs)
}

fn module_signature(p: &mut Parser) -> Option<Done> {
    if !p.enter() {
        return None;
    }
    let lhs = if p.at(K::LParen) {
        let m = p.start();
        p.bump();
        p.push(Ctx::Bracket);
        if p.at(K::Con) && p.nth(1) == K::Colon {
            loop {
                let binder = p.start();
                p.expect(K::Con);
                p.expect(K::Colon);
                module_signature(p);
                p.complete(binder, K::ModuleSignatureBinder);
                if !p.eat(K::Comma) {
                    break;
                }
            }
        } else {
            module_signature(p);
        }
        p.pop();
        p.expect(K::RParen);
        p.complete(m, K::ModuleSignatureParen)
    } else {
        let m = p.start();
        if p.at(K::Con) {
            expr::con_path(p);
        } else {
            p.error_expected("a module signature");
            p.recover();
        }
        p.complete(m, K::NameType)
    };
    let mut lhs = lhs;
    if p.eat(K::WithKw) {
        let m = p.precede(lhs);
        loop {
            let equality = p.start();
            p.expect(K::TypeKw);
            module_path(p);
            if p.expect(K::Eq) {
                types::type_(p);
            }
            p.complete(equality, K::ModuleTypeEquality);
            if !p.at_word("and") {
                break;
            }
            p.bump();
        }
        lhs = p.complete(m, K::ModuleSignatureRefinement);
    }
    if p.eat(K::Arrow) {
        let m = p.precede(lhs);
        module_signature(p);
        lhs = p.complete(m, K::ModuleSignatureArrow);
    }
    p.leave();
    Some(lhs)
}

fn import(p: &mut Parser) {
    let m = p.start();
    p.bump();
    imported_path(p);
    let at_group = p.at(K::Dot)
        && p.adjacent()
        && p.toks
            .get(p.pos + 1)
            .is_some_and(|t| t.kind == K::LBrace && t.start == p.raw().end);
    if at_group {
        import_group(p);
        if p.at(K::AsKw) || p.at(K::ExposingKw) {
            let tok = p.raw();
            p.error_at(
                codes::S007,
                p.span(tok.start, tok.end),
                "`as` and `exposing` belong on each item inside `{ … }`, not on the import group"
                    .into(),
            );
            if p.eat(K::AsKw) {
                p.expect(K::Con);
            }
            if p.at(K::ExposingKw) {
                exposing(p, expose_item);
            }
        }
    } else {
        if p.eat(K::AsKw) {
            p.expect(K::Con);
        }
        if p.at(K::ExposingKw) {
            exposing(p, expose_item);
        }
    }
    p.complete(m, K::ImportDecl);
}

fn import_group(p: &mut Parser) {
    let m = p.start();
    p.bump();
    let open = p.raw();
    let empty = p.nth(1) == K::RBrace;
    p.delimited(K::RBrace, import_item);
    if empty {
        p.error_at(
            codes::S007,
            p.span(open.start, open.end),
            "a grouped import needs at least one module".into(),
        );
    }
    p.complete(m, K::ImportGroup);
}

fn import_item(p: &mut Parser) {
    let m = p.start();
    module_path(p);
    if p.at(K::Dot) && p.nth(1) == K::LBrace {
        let dot = p.raw();
        p.error_at(
            codes::S007,
            p.span(dot.start, dot.end),
            "nested grouped imports are not allowed".into(),
        );
        import_group(p);
    }
    if p.eat(K::AsKw) {
        p.expect(K::Con);
    }
    if p.at(K::ExposingKw) {
        exposing(p, expose_item);
    }
    p.complete(m, K::ImportItem);
}

fn exposing(p: &mut Parser, item: fn(&mut Parser)) {
    let m = p.start();
    p.bump();
    if p.at(K::LParen) {
        p.delimited(K::RParen, item);
    } else {
        p.error_expected("`(` with the exposed names");
    }
    p.complete(m, K::Exposing);
}

/// An item of a module header's list: those of an import's, or `module M`,
/// an imported module its importers reach by the qualifier `M`.
fn export_item(p: &mut Parser) {
    if p.at(K::ModuleKw) && p.nth(1) == K::Con {
        let m = p.start();
        p.bump();
        module_path(p);
        p.complete(m, K::ExposeItem);
    } else {
        expose_item(p);
    }
}

/// `name`, `Type`, `Type(..)`, `..` or `plugin head`.
fn expose_item(p: &mut Parser) {
    let m = p.start();
    match p.current() {
        K::Ident if super::plugin::at_head(p) => super::plugin::head(p),
        K::Ident | K::DotDot => p.bump(),
        // `let none` defines a name that spells a keyword: the list names it
        k if k.is_keyword() && matches!(p.nth(1), K::Comma | K::RParen) => p.bump_as(K::Ident),
        K::Con => {
            p.bump();
            if p.at(K::LParen) && p.adjacent() {
                let opener = p.raw();
                p.bump();
                p.expect(K::DotDot);
                p.expect_closer(K::RParen, opener);
            }
        }
        _ => p.error_expected("an exposed name"),
    }
    p.complete(m, K::ExposeItem);
}

/// `type module Name =` followed by required declarations. `type T = U`
/// in this body is a manifest type equality, unlike an ordinary ADT.
fn module_type_decl(p: &mut Parser) {
    let m = p.start();
    p.bump();
    p.bump();
    if p.expect(K::Con) && p.expect(K::Eq) {
        if matches!(p.current(), K::Con | K::LParen) {
            module_signature(p);
        } else {
            p.body(K::Members, module_type_member);
        }
    }
    p.complete(m, K::ModuleTypeDecl);
}

fn module_type_member(p: &mut Parser) {
    match p.current() {
        K::ModuleKw => {
            let m = p.start();
            p.bump();
            if p.expect(K::Con) && p.expect(K::Colon) {
                module_signature(p);
            }
            p.complete(m, K::ModuleMember);
        }
        K::TypeKw => {
            let m = p.start();
            p.bump();
            if p.expect(K::Con) {
                type_params(p);
                if p.eat(K::Eq) {
                    types::type_(p);
                }
            }
            p.complete(m, K::ModuleTypeMember);
        }
        _ if ownership_word(p, 0).is_some() && p.nth(1) == K::TypeKw => {
            let m = p.start();
            let kw = ownership_word(p, 0).expect("checked");
            p.bump_as(kw);
            p.bump();
            if p.expect(K::Con) {
                type_params(p);
                if p.eat(K::Eq) {
                    types::type_(p);
                }
            }
            p.complete(m, K::ModuleTypeMember);
        }
        K::InstanceKw => {
            let m = p.start();
            p.bump();
            types::union(p);
            if p.expect(K::FromKw) {
                p.expect(K::Ident);
            }
            p.complete(m, K::ModuleInstanceReq);
        }
        K::Ident if p.nth(1) == K::Colon => signature(p),
        _ if super::proofs::at_proof(p) => super::proofs::proof_requirement(p),
        K::ClassKw | K::ServiceKw
            if p.nth(1) == K::Con && p.nth(2) == K::Eq && p.nth(3) == K::Con =>
        {
            let m = p.start();
            p.bump();
            p.bump();
            p.bump();
            module_path(p);
            p.complete(m, K::ModuleNominalMember);
        }
        K::ClassKw => class_decl(p),
        K::ServiceKw => service_decl(p),
        _ => {
            p.error_expected("a module requirement: `type`, a value signature, `class`, `service`, `instance ... from name`, or `proof name where ...`");
            p.recover();
        }
    }
}
