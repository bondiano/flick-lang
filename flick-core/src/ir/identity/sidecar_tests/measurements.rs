//! Q2 measurements: exact CBOR byte size and construction / validation cost of `SemanticSidecar`
//! versus portable `flick_ir::Program` on single-module and multi-module checked Flick projects.

use std::hint::black_box;
use std::path::Path;
use std::time::Instant;

use flick_ir::Program;

use super::compile_fixture;
use super::round_trip::RICH_MODULE;
use crate::ir::identity::{DecodeLimits, PackageOrigins, SemanticSidecar, validate_sidecar};
use crate::project::{SidecarMetadataMode, SidecarOptions};

const MULTI_TYPES: &str = "\
module App.Types exposing (..)

/// Domain error when a record is absent.
type error NotFound = NotFound

/// Logging effect erased from portable IrType.
service Logger =
  log : String ->{} Unit

/// Opaque user identifier.
opaque type UserId = UserId Int

/// Display type class.
class ShowId a =
  show_id : a -> String

instance ShowId Int =
  let show_id _ = \"id\"
";

const MULTI_LOGIC: &str = "\
module App.Logic exposing (lookup, render_id)

import App.Types exposing (NotFound, Logger, ShowId(..), UserId)

/// Looks up a user identifier under Logger and NotFound.
lookup : Int ->{Logger; NotFound} Int
let lookup n = n

/// Renders a value using a static ShowId dictionary.
render_id : Int -> String
let render_id n = \"[\" ++ show_id n ++ \"]\"

helper_scale : Int -> Int
let helper_scale n = (n * 2) + 1
";

const MULTI_MAIN: &str = "\
module App.Main exposing (run)

import App.Logic exposing (lookup, render_id)
import App.Types exposing (Logger, NotFound)

/// Entry point combining contracts and evidence across modules.
run : Int ->{Logger; NotFound} String
let run n =
  let id = lookup n
  render_id id
";

#[test]
fn measure_sidecar_size_and_construction_cost_against_program() {
    measure_case(
        "single-module (App.Rich)",
        Path::new("/workspace/bench-single"),
        "workspace:bench-single",
        &[("src/App/Rich.fl", RICH_MODULE)],
        &["src/App/Rich.fl"],
    );
    measure_case(
        "multi-module (App.Types + App.Logic + App.Main)",
        Path::new("/workspace/bench-multi"),
        "workspace:bench-multi",
        &[
            ("src/App/Types.fl", MULTI_TYPES),
            ("src/App/Logic.fl", MULTI_LOGIC),
            ("src/App/Main.fl", MULTI_MAIN),
        ],
        &["src/App/Main.fl"],
    );
}

fn projection_payload_sizes(sidecar: &SemanticSidecar) -> (usize, usize, usize) {
    let contracts: usize = sidecar
        .contracts()
        .modules
        .iter()
        .map(|m| {
            m.declarations
                .iter()
                .map(|d| d.export_bytes.len())
                .sum::<usize>()
                + m.support_types
                    .iter()
                    .map(|s| s.type_def_bytes.len())
                    .sum::<usize>()
                + m.instances
                    .iter()
                    .map(|i| i.instance_bytes.len())
                    .sum::<usize>()
                + m.module_signature.as_ref().map_or(0, |s| s.bytes.len())
        })
        .sum();
    let evidence: usize = sidecar
        .evidence()
        .instances
        .iter()
        .map(|i| i.instance_bytes.len())
        .sum::<usize>()
        + sidecar
            .evidence()
            .sites
            .iter()
            .map(|s| s.evidence_bytes.len())
            .sum::<usize>();
    let metadata: usize = sidecar
        .metadata()
        .modules
        .iter()
        .map(|m| m.metadata.encode_canonical().expect("encode meta").len())
        .sum();
    (contracts, evidence, metadata)
}

fn measure_case(label: &str, root: &Path, package: &str, files: &[(&str, &str)], entries: &[&str]) {
    let (sources, compilation) = compile_fixture(root, files, entries);
    let origins = PackageOrigins::new(package)
        .expect("valid logical package")
        .with_builtins();
    let opts_full = SidecarOptions::new().with_checkout_root(root);
    let opts_sem = SidecarOptions::new()
        .with_checkout_root(root)
        .with_metadata_mode(SidecarMetadataMode::Omit);

    let (program, sidecar_full) = compilation
        .materialize_program_with_sidecar("flick bench", &sources, &origins, &opts_full)
        .expect("materialize full");
    let sidecar_sem = compilation
        .materialize_sidecar(&program, &sources, &origins, &opts_sem)
        .expect("materialize semantic-only");
    validate_sidecar(&program, &sidecar_full).expect("validate full");
    validate_sidecar(&program, &sidecar_sem).expect("validate sem");

    let program_cbor = program.to_cbor();
    let program_json = program.to_json();
    let sidecar_full_cbor = sidecar_full.encode_canonical().expect("encode full");
    let sidecar_sem_cbor = sidecar_sem.encode_canonical().expect("encode sem");

    let iterations = 20_u32;
    let t0 = Instant::now();
    for _ in 0..iterations {
        let bytes = program.to_cbor();
        black_box(Program::from_cbor(&bytes).expect("decode program"));
    }
    let prog_rt_us = t0.elapsed().as_micros() / u128::from(iterations);

    let t1 = Instant::now();
    for _ in 0..iterations {
        let sc = compilation
            .materialize_sidecar(&program, &sources, &origins, &opts_full)
            .expect("materialize");
        black_box(sc.encode_canonical().expect("encode"));
    }
    let build_full_us = t1.elapsed().as_micros() / u128::from(iterations);

    let t2 = Instant::now();
    for _ in 0..iterations {
        let sc = compilation
            .materialize_sidecar(&program, &sources, &origins, &opts_sem)
            .expect("materialize sem");
        black_box(sc.encode_canonical().expect("encode sem"));
    }
    let build_sem_us = t2.elapsed().as_micros() / u128::from(iterations);

    let t3 = Instant::now();
    for _ in 0..iterations {
        let decoded = SemanticSidecar::decode_canonical(&sidecar_full_cbor, DecodeLimits::DEFAULT)
            .expect("decode");
        validate_sidecar(&program, &decoded).expect("validate");
        black_box(decoded);
    }
    let decode_validate_us = t3.elapsed().as_micros() / u128::from(iterations);

    let (contracts_bytes, evidence_bytes, meta_bytes) = projection_payload_sizes(&sidecar_full);
    assert!(!program_cbor.is_empty());
    assert!(sidecar_sem_cbor.len() < sidecar_full_cbor.len());

    eprintln!(
        "[Q2-MEASURE] {label}: program_cbor={}B program_json={}B sidecar_sem_cbor={}B sidecar_full_cbor={}B \
         (contracts_payload={}B evidence_payload={}B meta_payload={}B | decls={}, inst_ev={}, sites={}, bodies={}, meta_mods={}) | \
         program_rt={}us build_sem={}us build_full={}us decode+validate={}us",
        program_cbor.len(),
        program_json.len(),
        sidecar_sem_cbor.len(),
        sidecar_full_cbor.len(),
        contracts_bytes,
        evidence_bytes,
        meta_bytes,
        sidecar_full
            .contracts()
            .modules
            .iter()
            .map(|m| m.declarations.len())
            .sum::<usize>(),
        sidecar_full.evidence().instances.len(),
        sidecar_full.evidence().sites.len(),
        sidecar_full.bodies().items.len(),
        sidecar_full.metadata().modules.len(),
        prog_rt_us,
        build_sem_us,
        build_full_us,
        decode_validate_us,
    );
}
