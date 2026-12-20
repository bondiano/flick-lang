/// What a call at the end of `path` may need: the rows of the stage the
/// body of the function around it runs at, as its signature declares them.
fn calls<'m>(m: &'m Analyzed, path: &[&Node], text: &str) -> Calls<'m> {
    let mut i = path.len() - 1;
    while i > 0 {
        let node = path[i];
        match node.kind {
            K::AppExpr if has_hole(node) => return Calls::Any,
            K::FunExpr
            | K::ClauseFunExpr
            | K::TaskExpr
            | K::LazyExpr
            | K::ProvideExpr
            | K::MutExpr
            | K::ScopeExpr
            | K::DeferStmt
            | K::ResultExpr
            | K::DoExpr
            | K::ForExpr
            | K::LoopExpr
            | K::Members
            | K::Children
            | K::OpenExpr
            | K::PluginExpr
            | K::PluginDecl
            | K::PluginRest
            | K::PluginArgs => return Calls::Any,
            // the rest of a block after `use` is the body of a function
            K::UseStmt if path.get(i + 1).is_some_and(|c| c.kind == K::Block) => {
                return Calls::Any;
            }
            // the body of a `try` or `catch` may raise what its arms catch
            K::TryExpr | K::CatchExpr
                if path.get(i + 1).map(|c| c.range()) == node.nodes().next().map(Node::range) =>
            {
                return Calls::Any;
            }
            K::LetDecl => {
                let top = path[i - 1].kind == K::SourceFile;
                match (params(node), top) {
                    // a local value runs where the code around it does
                    (0, false) => {}
                    // a module's values are made as it loads, where nothing runs
                    (0, true) => return Calls::Pure,
                    (n, true) => {
                        let declared = declared(m, path[i - 1], node, text);
                        let stage = declared.filter(|(_, signed)| *signed);
                        return match stage.and_then(|(ty, _)| peel(ty, n)) {
                            Some((Some(e), _)) => Calls::Runtime(e),
                            Some((None, _)) => Calls::Pure,
                            None => Calls::Any,
                        };
                    }
                    (_, false) => return Calls::Any,
                }
            }
            _ => {}
        }
        i -= 1;
    }
    Calls::Any
}
