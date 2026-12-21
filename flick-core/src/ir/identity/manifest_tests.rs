//! Module manifests of checked fixtures, published to and materialized from
//! the memory store.

mod edits;
mod golden;
mod round_trip;

use std::path::Path;

use super::sidecar_tests::materialize_fixture;
use super::{ContentStore, ManifestBuild, ManifestError, MemoryHost, build_module_manifest};
use crate::iface::Namespace;

pub(super) const BASE: &str = "\
module Fixture.Base exposing (Price(..), base)

type Price = Price Int

base : Int
let base = 40
";

/// An export, a private value, an instance, a re-exported type and module,
/// a host export, an inline child and a preamble.
pub(super) const SHOP: &str = "\
module Fixture.Shop exposing (Price, Describe(..), answer, total, module Fixture.Base)

import Fixture.Base exposing (Price(..), base)

foreign module inline \"const shop = 1;\"

class Describe a =
  describe : a -> String

instance Describe Price =
  let describe _ = \"price\"

/// The answer, built from a private step.
answer : Int
let answer = step

step : Int
let step = base

module Inner exposing (inner) =
  inner : Int
  let inner = step + 2

@export \"shopTotal\"
total : Int -> Int
let total n = n + Inner.inner
";

pub(super) fn shop(source: &str) -> Result<ManifestBuild, ManifestError> {
    manifest_of(
        &[
            ("src/Fixture/Base.fl", BASE),
            ("src/Fixture/Shop.fl", source),
        ],
        "Fixture.Shop",
    )
}

pub(super) fn manifest_of(
    files: &[(&str, &str)],
    module: &str,
) -> Result<ManifestBuild, ManifestError> {
    let paths: Vec<&str> = files.iter().map(|(path, _)| *path).collect();
    let (_, compilation, program, sidecar) = materialize_fixture(
        Path::new("/workspace/manifest"),
        "workspace:fixture",
        files,
        &paths,
    );
    let index = program
        .modules
        .iter()
        .position(|candidate| candidate.name == module)
        .expect("a compiled module");
    let compiled = compilation
        .modules
        .iter()
        .find(|candidate| candidate.name == module)
        .expect("a checked module");
    build_module_manifest(
        &program,
        &sidecar,
        u32::try_from(index).expect("a module index"),
        &compiled.interface,
    )
}

/// A store holding the manifest and every object it references.
pub(super) fn publish(build: &ManifestBuild) -> ContentStore<MemoryHost> {
    let store = ContentStore::new(MemoryHost::default());
    for object in &build.objects {
        store.put(object).expect("a put");
    }
    store
        .put(&build.manifest.object().expect("a manifest object"))
        .expect("a put");
    store
}

/// `Host` appears only in the effect row of `say`, which the IR's types
/// erase, so only the contract keeps its provenance.
#[test]
fn a_module_named_only_in_an_effect_row_keeps_its_provenance() {
    let source = "\
module Fixture.Say exposing (say)

import Host
import Platform

say : Unit ->{Host.Console} Unit
let say () = Platform.stdout_line \"hi\"
";
    let build = manifest_of(&[("src/Fixture/Say.fl", source)], "Fixture.Say")
        .expect("a manifest of an effectful module");
    let store = publish(&build);
    build.manifest.materialize(&store).expect("every object");
}

#[test]
fn constrained_values_and_instance_methods_build_and_materialize_a_manifest() {
    let source = "\
module Fixture.Constrained exposing (same, wrap, Box(..))

type Box a = Box a

instance Eq a => Eq (Box a) =
  let eq (Box x) (Box y) = x == y

same : Eq a => a -> a -> Bool
let same x y = x == y

wrap : Eq a => a -> Box a -> Bool
let wrap x b = same (Box x) b
";
    let build = manifest_of(
        &[("src/Fixture/Constrained.fl", source)],
        "Fixture.Constrained",
    )
    .expect("constrained values and instance methods pin cleanly");
    let store = publish(&build);
    build.manifest.materialize(&store).expect("every object");
    assert!(
        build
            .manifest
            .lookup(Namespace::Value, "same")
            .and_then(|d| d.body)
            .is_some(),
        "constrained value `same` carries a canonical body in the manifest"
    );
    assert!(
        build
            .manifest
            .lookup(Namespace::Value, "wrap")
            .and_then(|d| d.body)
            .is_some(),
        "constrained value `wrap` carries a canonical body in the manifest"
    );
    assert!(
        !build.manifest.instances.is_empty(),
        "instance implementation is pinned in the manifest"
    );
}

#[test]
fn unsupported_manifest_error_names_the_item() {
    let source = "\
module Fixture.HostName exposing (cos)

cos : Float -> Float
foreign pure cos from inline \"(d) => Math.cos(d)\"
";
    let err = manifest_of(&[("src/Fixture/HostName.fl", source)], "Fixture.HostName")
        .expect_err("foreign definition stays unsupported");
    let rendered = err.to_string();
    assert!(
        rendered.contains("`cos` is a foreign definition"),
        "expected item name in diagnostic, got: {rendered}"
    );
}
