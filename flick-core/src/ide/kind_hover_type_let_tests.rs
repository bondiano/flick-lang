#[cfg(feature = "native-project")]
use std::path::PathBuf;

use crate::diagnostics::Severity;
#[cfg(feature = "native-project")]
use crate::ide::Symbol;
use crate::ide::Target;
use crate::ide::tests::fixture_of;
#[cfg(feature = "native-project")]
use crate::iface::{Entity, Namespace};

#[test]
#[allow(clippy::too_many_lines)]
fn kind_hover_and_definition_cover_type_let_signatures_pipes_partial_apps_and_packages() {
    let sonar = "module App.Sonar exposing (ParseNat)

import List

/// Parses a line into a count.
type ParseNat : List Char -> Nat
type let ParseNat cs = List.Length cs
";
    let main = "module App.Main exposing (..)

import Row exposing (Truth)
import List exposing (Map)
import App.Sonar exposing (ParseNat)

/// Maps line parsers with |> pipe.
type Piped : List (List Char) -> List Nat
type let Piped xs = xs |> Map ParseNat

type QualPiped : List (List Char) -> List Nat
type let QualPiped xs = xs |> List.Map App.Sonar.ParseNat

type Direct : List (List Char) -> List Nat
type let Direct = Map ParseNat

type Flagged (b : Truth) = Flagged
";
    #[allow(unused_mut)]
    let mut f = fixture_of(&[("src/App/Sonar.fl", sonar), ("src/App/Main.fl", main)]);
    #[cfg(feature = "native-project")]
    let pkg_path = {
        let sonar_iface = f
            .analysis
            .module("App.Sonar")
            .expect("App.Sonar")
            .interface
            .clone();
        let pkg_path = PathBuf::from("/pkg/ext-sonar/src/Ext/Sonar.fl");
        let mut ext_iface = sonar_iface.as_ref().clone();
        ext_iface.module = "Ext.Sonar".into();
        for exp in &mut ext_iface.exports {
            exp.entity.module = "Ext.Sonar".into();
        }
        f.analysis.packages.insert(
            "Ext.Sonar".into(),
            (ext_iface.into(), Some(pkg_path.clone())),
        );
        pkg_path
    };

    let ide = f.ide();
    assert!(
        ide.analysis
            .diagnostics
            .iter()
            .all(|d| d.severity != Severity::Error),
        "{:?}",
        ide.analysis.diagnostics
    );

    let main_file = f.file("App.Main");
    let sonar_file = f.file("App.Sonar");

    // 1. Kind hover on `Nat`, `List`, `Truth`, `->` in `K::KindSignature`, and `xs` param in `K::TypeLetDecl`.
    let sig_nat =
        u32::try_from(main.find("List Nat").expect("List Nat") + "List ".len()).expect("u32");
    let (nat_md, _) = ide.hover(main_file, sig_nat + 1).expect("Nat kind hover");
    assert!(
        nat_md.starts_with("```flick\nNat\n```")
            && nat_md.contains("non-negative type-level numbers"),
        "{nat_md}"
    );

    let sig_list = u32::try_from(main.find("List (List Char)").expect("List")).expect("u32");
    let (list_md, _) = ide.hover(main_file, sig_list + 1).expect("List kind hover");
    assert!(list_md.starts_with("```flick\nList k\n```"), "{list_md}");

    let sig_arrow = u32::try_from(
        main.find("List (List Char) -> List Nat").expect("sig") + "List (List Char) ".len(),
    )
    .expect("u32");
    let (arrow_md, _) = ide
        .hover(main_file, sig_arrow + 1)
        .expect("Fun arrow hover");
    assert!(
        arrow_md.contains("type-level function"),
        "expected Kind::Fun hover prose: {arrow_md}"
    );

    let param_xs =
        u32::try_from(main.find("type let Piped xs").expect("Piped xs") + "type let Piped ".len())
            .expect("u32");
    let (xs_md, _) = ide.hover(main_file, param_xs + 1).expect("xs param hover");
    assert!(
        xs_md.starts_with("```flick\nxs : List (List Char)\n```"),
        "{xs_md}"
    );

    // 2. Go-to-definition from `K::KindSignature` `Piped` jumps to `K::TypeLetDecl` `Piped`,
    //    and hover on `Piped` includes the `///` doc comment!
    let sig_piped =
        u32::try_from(main.find("type Piped :").expect("type Piped") + "type ".len()).expect("u32");
    let (piped_sym, _) = ide
        .symbol_at(main_file, sig_piped + 1)
        .expect("Piped symbol");
    let piped_def = ide.definition(&piped_sym).expect("Piped definition");
    let decl_piped =
        u32::try_from(main.find("type let Piped").expect("type let Piped") + "type let ".len())
            .expect("u32");
    assert_eq!(piped_def.target, Target::File(main_file));
    assert_eq!(piped_def.start, decl_piped);
    let (piped_md, _) = ide.hover(main_file, sig_piped + 1).expect("Piped hover");
    assert!(
        piped_md.contains("Maps line parsers with |> pipe."),
        "{piped_md}"
    );

    // 3. Go-to-definition on partially applied `Map ParseNat`: unqualified piped, qualified piped, and direct.
    for (needle, map_offset_in_needle, parse_offset_in_needle) in [
        ("xs |> Map ParseNat", "xs |> ".len(), "xs |> Map ".len()),
        (
            "xs |> List.Map App.Sonar.ParseNat",
            "xs |> List.".len(),
            "xs |> List.Map App.Sonar.".len(),
        ),
        ("= Map ParseNat", "= ".len(), "= Map ".len()),
    ] {
        let base = main.find(needle).expect(needle);
        let map_pos = u32::try_from(base + map_offset_in_needle + 1).expect("u32");
        let (map_sym, _) = ide.symbol_at(main_file, map_pos).expect("Map symbol");
        assert_eq!(
            ide.definition(&map_sym).expect("Map def").target,
            Target::Builtin("List".into()),
            "Map target in `{needle}`"
        );

        let parse_pos = u32::try_from(base + parse_offset_in_needle + 1).expect("u32");
        let (parse_sym, _) = ide
            .symbol_at(main_file, parse_pos)
            .expect("ParseNat symbol");
        assert_eq!(
            ide.definition(&parse_sym).expect("ParseNat def").target,
            Target::File(sonar_file),
            "ParseNat target in `{needle}`"
        );
    }

    // 4. External package `Target::Path` resolution.
    #[cfg(feature = "native-project")]
    {
        let ext_sym = Symbol::Entity(Entity {
            module: "Ext.Sonar".into(),
            name: "ParseNat".into(),
            namespace: Namespace::Type,
        });
        let ext_def = ide
            .definition(&ext_sym)
            .expect("external package definition");
        assert_eq!(ext_def.target, Target::Path(pkg_path));
    }
}

#[test]
fn reduction_mismatch_attaches_defining_file_application_and_selected_branch_provenance() {
    let defs = "module App.Defs exposing (DivTen, Pick, Step)

import Row exposing (Truth(..), Some, None)

type DivTen : Nat -> Nat
type let DivTen n = 10 / n

type Step : Truth -> Nat
type let Step b =
  if b then
    0 - 1
  else
    20

type Pick : Option Nat -> Nat
type let Pick opt =
  match opt with
  | Some n -> DivTen n
  | None -> 0
";
    let bad = "module App.Main exposing (..)

import Row exposing (Truth(..), Some)
import App.Defs exposing (Pick, Step)

type Counted (n : Nat) = Counted

wrong_branch : Counted (Step Yes) -> Unit
let wrong_branch _ = ()

wrong_arm : Counted (Pick (Some 0)) -> Unit
let wrong_arm _ = ()
";
    let f = fixture_of(&[("src/App/Defs.fl", defs), ("src/App/Main.fl", bad)]);
    let defs_file = f.file("App.Defs");
    let errors: Vec<_> = f
        .analysis
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert_eq!(errors.len(), 2, "{errors:?}");

    // First error (`Step True` -> `0 - 1`) points to `Step` and the `then` branch in `App.Defs`.
    let step_diag = errors
        .iter()
        .find(|d| d.message.contains("Step Yes") || d.message.contains("0 - 1"))
        .expect("Step reduction diagnostic");
    assert!(
        step_diag
            .related
            .iter()
            .any(|r| r.span.file == defs_file && r.message.contains("defined in `Step`")),
        "{step_diag:?}"
    );
    assert!(
        step_diag
            .related
            .iter()
            .any(|r| r.span.file == defs_file && r.message.contains("selected the `then` branch")),
        "{step_diag:?}"
    );

    // Second error (`Pick (Some 0)` -> `DivTen 0` -> `10 / 0`) points to `DivTen`, inner `DivTen 0` application, and selected `match` arm in `App.Defs`.
    let pick_diag = errors
        .iter()
        .find(|d| d.message.contains("Pick (Some 0)") || d.message.contains("10"))
        .expect("Pick reduction diagnostic");
    assert!(
        pick_diag.related.iter().any(|r| {
            r.span.file == defs_file
                && r.message.contains("defined in `DivTen`")
                && r.message.contains("DivTen 0")
        }),
        "{pick_diag:?}"
    );
    assert!(
        pick_diag
            .related
            .iter()
            .any(|r| r.span.file == defs_file && r.message.contains("selected this `match` arm")),
        "{pick_diag:?}"
    );
}
