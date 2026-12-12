use super::tests::fixture_of;
use crate::diagnostics::Diagnostic;

#[test]
fn deriving_via_hover_and_semantic_tokens_cover_classes_via_and_strategy() {
    let source = "module App.Main exposing (RequestCount(..), LatestStatus(..), via)

class Combiner a =
  merge : a -> a -> a

class Combiner a => Neutral a =
  zero : a

/// Sums counts.
unboxed type CountSum = CountSum Int

instance Combiner CountSum =
  let merge (CountSum a) (CountSum b) = CountSum (a + b)

instance Neutral CountSum =
  let zero = CountSum 0

unboxed type Last a = Last (Option a)

instance Combiner (Last a) =
  let merge other last =
    match last with
    | Last (Some _) -> last
    | Last None -> other

instance Neutral (Last a) =
  let zero = Last None

unboxed type RequestCount = RequestCount Int
  deriving Eq, Show
  deriving Combiner, Neutral via CountSum

unboxed type LatestStatus = LatestStatus (Option String)
  deriving Combiner, Neutral via (Last String)

via : Int
let via = 1
";
    let f = fixture_of(&[("src/App/Main.fl", source)]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let file = f.file("App.Main");

    // Hover on class in `deriving ... via ...` shows the derived instance and strategy.
    let at_semi = f.at("App.Main", "Combiner, Neutral via CountSum", 0);
    let (h_semi, _) = ide.hover(file, at_semi + 1).expect("hover Combiner");
    assert!(
        h_semi.contains("instance Combiner RequestCount")
            && h_semi.contains("Derived via `CountSum`."),
        "{h_semi}"
    );

    // Hover on strategy type after `via` shows normal type hover, not derived class hover.
    let at_strat = f.at("App.Main", "via CountSum", 0) + 4;
    let (h_strat, _) = ide.hover(file, at_strat + 1).expect("hover CountSum");
    assert!(
        h_strat.contains("CountSum") && h_strat.contains("Sums counts."),
        "{h_strat}"
    );

    let at_last = f.at("App.Main", "via (Last String)", 0) + 5;
    let (h_last, _) = ide.hover(file, at_last + 1).expect("hover Last");
    assert!(h_last.contains("Last"), "{h_last}");

    // Semantic tokens highlight contextual `via` as KEYWORD, but not `let via = 1`.
    let tokens = ide.semantic_tokens(file);
    let via_kw_pos = f.at("App.Main", "via CountSum", 0);
    let via_ident_pos = f.at("App.Main", "let via = 1", 0) + 4;
    assert!(
        tokens.iter().any(|&(s, e, kind)| s == via_kw_pos
            && e == via_kw_pos + 3
            && kind == super::tokens::KEYWORD),
        "expected contextual `via` keyword token: {tokens:?}"
    );
    assert!(
        !tokens.iter().any(|&(s, e, kind)| s == via_ident_pos
            && e == via_ident_pos + 3
            && kind == super::tokens::KEYWORD),
        "ordinary identifier `via` must not be highlighted as keyword: {tokens:?}"
    );
}
