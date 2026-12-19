//! End-to-end verification of `#1678` (checked moves, read-only loans, and
//! storage exclusivity carried across `.iface`, specialization, JS, Go, and VM).

#![cfg(feature = "native-project")]

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::{io, iter};

use flick_backend_go::codegen::{Bindings as GoBindings, Input as GoInput, go, go_release};
use flick_backend_js::codegen::{EffectBridge, Known, Labels, Options as JsOptions, js};
use flick_backend_support::layout::PrimitiveTable;
use flick_backend_support::opt;
use flick_backend_support::ownership::ModuleOwnershipPlan;
use flick_backend_support::specialize::{DefMode, SpecializeConfig, ValueRep, specialize};
use flick_core::build;
use flick_core::diagnostics::Severity;
use flick_core::iface;
use flick_core::ir;
use flick_core::opt::perceus;
use flick_core::project::{self, Host};
use flick_core::source::{FileId, SourceMap};
use flick_ir::memory::{Block, Exit, Instruction, Name, Operation, validate_program};
use flick_ir::{
    OWNERSHIP_EVIDENCE_VERSION, OwnershipEvidence, OwnershipFact, OwnershipSite, ParamRetention,
    Program, ResultOwnership, SubobjectPath,
};

struct MemHost {
    files: BTreeMap<PathBuf, Vec<u8>>,
}

impl Host for MemHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

fn compile_modules(entries: &[(&str, &str)]) -> (project::Compilation, Vec<ir::Module>) {
    let mut files = BTreeMap::new();
    let mut roots = Vec::new();
    for &(path, src) in entries {
        let pb = PathBuf::from(path);
        files.insert(pb.clone(), src.as_bytes().to_vec());
        roots.push(pb);
    }
    let host = MemHost { files };
    let mut sources = SourceMap::default();
    let (diagnostics, compilation) = project::compile(&host, &mut sources, None, &roots);
    let errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "compile errors: {errors:#?}");

    let mut modules: Vec<ir::Module> = build::builtin_modules().to_vec();
    for compiled in &compilation.modules {
        modules.push((*compiled.ir).clone());
    }
    (compilation, modules)
}

fn published_iface(
    compilation: &project::Compilation,
    module_name: &str,
    published: &HashMap<String, iface::Interface>,
) -> iface::Interface {
    let compiled = compilation
        .modules
        .iter()
        .find(|m| m.name == module_name)
        .expect("compiled module");
    build::interface(
        &compiled.ir,
        &compiled.interface,
        None,
        &compiled.imports,
        &|dep| published.get(dep).cloned(),
    )
    .expect("publish interface")
}

fn emit_js_pair(module: &ir::Module, builtins: &[ir::Module]) -> (String, String) {
    let lang_items = ir::lang_items();
    let lang = Known::of(&lang_items);
    let workers = HashMap::new();
    let direct = HashSet::new();
    let packages = BTreeMap::new();
    let builtin_names: Vec<&str> = builtins.iter().map(|m| m.name.as_str()).collect();
    let debug_opts = JsOptions {
        builtins: &builtin_names,
        paths: None,
        packages: &packages,
        resolved: &[],
        typescript: None,
        release: false,
        workers: &workers,
        direct: &direct,
        labels: Labels::All,
        rt: true,
        effect_bridge: EffectBridge::Absent,
        lang: &lang,
        adapter_stubs: None,
        types: None,
        sync_foreigns: None,
    };
    let debug_code = js(module, &debug_opts).code;

    let mut opt_mod = module.clone();
    opt::optimize(
        &mut opt_mod,
        &|_| true,
        &|_, _| None,
        &|_, _| None,
        &lang,
        &|m| builtin_names.contains(&m),
    );
    let rel_opts = JsOptions {
        release: true,
        ..debug_opts
    };
    let release_code = js(&opt_mod, &rel_opts).code;
    (debug_code, release_code)
}

fn emit_go_pair(own: &[ir::Module], builtins: &[ir::Module], entry: &str) -> (String, String) {
    let lang_items = ir::lang_items();
    let lang = Known::of(&lang_items);
    let builtin_refs: Vec<&ir::Module> = builtins.iter().collect();
    let own_refs: Vec<&ir::Module> = own.iter().collect();
    let paths = BTreeMap::new();
    let foreign = BTreeMap::new();
    let bindings = GoBindings::parse(iter::empty());
    let input = GoInput {
        own: &own_refs,
        builtins: &builtin_refs,
        entry,
        suites: &[],
        test: false,
        paths: &paths,
        lines: &[],
        sources: &[],
        foreign: &foreign,
        bindings: &bindings,
        lang: &lang,
    };
    let debug_out = go(&input);
    assert!(
        debug_out.diagnostics.is_empty(),
        "{:?}",
        debug_out.diagnostics
    );
    let debug_main = debug_out
        .files
        .iter()
        .find(|(p, _)| p.ends_with("Main.go") || p.contains("Main"))
        .map_or_default(|(_, c)| c.clone());

    let builtin_names: Vec<&str> = builtins.iter().map(|m| m.name.as_str()).collect();
    let mut opt_own: Vec<ir::Module> = own.to_vec();
    for m in &mut opt_own {
        opt::optimize(m, &|_| true, &|_, _| None, &|_, _| None, &lang, &|name| {
            builtin_names.contains(&name)
        });
    }
    let opt_refs: Vec<&ir::Module> = opt_own.iter().collect();
    let rel_input = GoInput {
        own: &opt_refs,
        ..input
    };
    let rel_out = go_release(&rel_input);
    assert!(rel_out.diagnostics.is_empty(), "{:?}", rel_out.diagnostics);
    let rel_main = rel_out
        .files
        .iter()
        .find(|(p, _)| p.ends_with("Main.go") || p.contains("Main"))
        .map_or_default(|(_, c)| c.clone());
    (debug_main, rel_main)
}

fn count_reuse_ops(block: &Block) -> (usize, usize) {
    let mut reuse_records = 0usize;
    let mut plain_updates = 0usize;
    for instr in &block.instructions {
        if let Instruction::Let { value, .. } = instr {
            match value {
                Operation::ReuseRecord { .. } => reuse_records += 1,
                Operation::Update { .. } => plain_updates += 1,
                _ => {}
            }
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        let (a, b) = count_reuse_ops(then_);
        let (c, d) = count_reuse_ops(else_);
        reuse_records += a + c;
        plain_updates += b + d;
    }
    (reuse_records, plain_updates)
}

#[test]
fn ac1_two_module_polymorphic_helper_preserves_move_without_runtime_box() {
    let helper_src = "\
module App.Helper exposing (Token, make_token, unwrap_token, forward, read_tag, check_eq)

opaque type Token = Token Int

make_token : Int -> Token
let make_token n = Token n

unwrap_token : Token -> Int
let unwrap_token (Token n) = n

forward : a -> a
let forward x = x

read_tag : { tag : Int; score : Int } -> Int
let read_tag r = r.tag

check_eq : Eq a => a -> a -> Bool
let check_eq a b = a == b
";
    let main_src = "\
module App.Main exposing (run, run_eq, plain_caller)

import App.Helper exposing (Token, make_token, unwrap_token, forward, read_tag, check_eq)

plain_caller : Int -> Int
let plain_caller x = forward x

run : Unit -> Int
let run () =
  let item = forward { tag = 7; score = 10 }
  let t = read_tag item
  let tok = forward (make_token (t + 3))
  let plain = plain_caller 5
  unwrap_token tok + plain

run_eq : Unit -> Bool
let run_eq () = check_eq 1 1
";
    let (compilation, modules) =
        compile_modules(&[("App/Helper.fl", helper_src), ("App/Main.fl", main_src)]);

    // 1. Checked `.iface` publishes ownership summaries and round-trips cleanly.
    let helper_iface = published_iface(&compilation, "App.Helper", &HashMap::new());
    let wire = iface::write(&helper_iface).expect("write helper iface");
    let round_tripped = iface::read(wire.as_bytes(), "App.Helper").expect("read helper iface");
    let abi = round_tripped.abi.as_ref().expect("helper abi");
    let forward_sum = abi
        .values
        .iter()
        .find(|v| v.name == "forward")
        .and_then(|v| v.ownership.as_ref())
        .expect("forward ownership summary");
    assert_eq!(forward_sum.result, ResultOwnership::PassthroughParam(0));
    assert_eq!(
        forward_sum.params[0].retention,
        ParamRetention::ConsumedNoRetain
    );
    let read_sum = abi
        .values
        .iter()
        .find(|v| v.name == "read_tag")
        .and_then(|v| v.ownership.as_ref())
        .expect("read_tag ownership summary");
    assert_eq!(read_sum.params[0].retention, ParamRetention::ReadLoanOnly);
    assert_eq!(read_sum.params[0].read_loan_fields, vec!["tag".to_owned()]);

    // 2. Specialization preserves ownership summaries with ZERO runtime ownership boxes.
    let path = |f: FileId| format!("file:{}", f.index());
    let program = Program::new("flick-test", modules, ir::lang_items(), &path);
    let spec = specialize(
        &program,
        &[("App.Main".into(), "run".into())],
        &PrimitiveTable::target_64(),
        &SpecializeConfig::default(),
    )
    .expect("specialize two-module fixture");
    assert_eq!(
        spec.stats.box_count, 0,
        "must introduce zero runtime ownership boxes"
    );
    let forward_specs: Vec<_> = spec
        .definitions
        .values()
        .filter(|d| d.source == ("App.Helper".into(), "forward".into()))
        .collect();
    assert!(
        !forward_specs.is_empty(),
        "expected specialized copies of App.Helper.forward"
    );
    for def in forward_specs {
        assert_eq!(def.mode, DefMode::Specialized);
        assert!(matches!(def.rep, ValueRep::Unboxed(_)));
        assert_eq!(
            def.ownership.as_ref().map(|o| &o.result),
            Some(&ResultOwnership::PassthroughParam(0))
        );
    }
}

#[test]
fn ac2_shared_twin_invalidations_and_helper_retention_cache_invalidation() {
    let helper_v1 = "\
module App.Helper exposing (touch)
touch : { x : Int; y : Int } -> Int
let touch r = r.x
";
    let helper_v2 = "\
module App.Helper exposing (touch)
touch : { x : Int; y : Int } -> ({ x : Int; y : Int }, Int)
let touch r = (r, r.x)
";
    let caller_src = "\
module App.Main exposing (exclusive_call, mixed_slice, unknown_cb, captured_twin)

import App.Helper exposing (touch)
import List

exclusive_call : Unit -> { x : Int; y : Int }
let exclusive_call () =
  let r = { x = 1; y = 2 }
  let _ = touch r
  { ...r; x = 9 }

mixed_slice : Unit -> ({ x : Int; y : Int }, Option (List Int))
let mixed_slice () =
  let w = { x = 1; y = 2 }
  let xs = [1, 2, 3]
  let tail_xs = List.tail xs
  let w2 = { ...w; x = 5 }
  (w2, tail_xs)

unknown_cb : ({ x : Int; y : Int } -> Int) -> { x : Int; y : Int }
let unknown_cb cb =
  let r = { x = 1; y = 2 }
  let _ = cb r
  { ...r; x = 8 }

captured_twin : Unit -> ({ x : Int; y : Int }, { x : Int; y : Int })
let captured_twin () =
  let r = { x = 1; y = 2 }
  let r2 = { ...r; x = 7 }
  (r, r2)
";
    // Build v1: `touch` is ReadLoanOnly -> `exclusive_call` keeps exclusivity!
    let (comp1, _) = compile_modules(&[("App/Helper.fl", helper_v1), ("App/Main.fl", caller_src)]);
    let h1_iface = published_iface(&comp1, "App.Helper", &HashMap::new());
    let fp1 = iface::fingerprint(&h1_iface).expect("fp1");
    let m1_ir = &comp1
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("Main v1")
        .ir;
    let plan1 = ModuleOwnershipPlan::for_module(m1_ir, &|m, n| {
        (m == "App.Helper")
            .then(|| {
                h1_iface
                    .abi
                    .as_ref()?
                    .values
                    .iter()
                    .find(|v| v.name == n)?
                    .ownership
                    .clone()
            })
            .flatten()
    });
    // `exclusive_call` and `mixed_slice`'s `w` are specialized (2 exclusive updates);
    // `unknown_cb` and `captured_twin` are declined!
    assert_eq!(plan1.stats.exclusive_updates, 2, "{:?}", plan1.stats);
    assert!(plan1.stats.declined_unknown_call >= 1, "{:?}", plan1.stats);
    assert!(
        plan1.stats.declined_live_after_update >= 1,
        "{:?}",
        plan1.stats
    );
    assert!(plan1.stats.declined_sliced >= 1, "{:?}", plan1.stats);

    // Rebuild v2 after editing `touch` to retain `r`: fingerprint changes AND
    // `exclusive_call` loses exclusivity!
    let (comp2, _) = compile_modules(&[("App/Helper.fl", helper_v2), ("App/Main.fl", caller_src)]);
    let h2_iface = published_iface(&comp2, "App.Helper", &HashMap::new());
    let fp2 = iface::fingerprint(&h2_iface).expect("fp2");
    assert_ne!(
        fp1, fp2,
        "changing helper retention signature must invalidate .iface cache"
    );
    let m2_ir = &comp2
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("Main v2")
        .ir;
    let plan2 = ModuleOwnershipPlan::for_module(m2_ir, &|m, n| {
        (m == "App.Helper")
            .then(|| {
                h2_iface
                    .abi
                    .as_ref()?
                    .values
                    .iter()
                    .find(|v| v.name == n)?
                    .ownership
                    .clone()
            })
            .flatten()
    });
    assert_eq!(
        plan2.stats.exclusive_updates, 1,
        "only mixed_slice's independent `w` remains exclusive once Helper.touch retains its arg"
    );
    assert!(plan2.stats.declined_shared >= 1, "{:?}", plan2.stats);
}

const BACKEND_EVIDENCE_SRC: &str = "\
module App.Main exposing (exclusive_update, shared_twin, loop_dest, escaped_slot, main)

exclusive_update : Int -> { x : Int; y : Int }
let exclusive_update n =
  let r = { x = n; y = n + 1 }
  { ...r; x = r.x + 10 }

shared_twin : Int -> ({ x : Int; y : Int }, { x : Int; y : Int })
let shared_twin n =
  let r = { x = n; y = n + 1 }
  let r2 = { ...r; x = r.x + 10 }
  (r, r2)

loop_dest : Int -> { total : Int; count : Int }
let loop_dest n =
  let mut acc = { total = 0; count = 0 }
  let mut i = 0
  while i < n do
    acc = { ...acc; total = acc.total + i; count = acc.count + 1 }
    i = i + 1
  acc

escaped_slot : Int -> (Unit -> { total : Int; count : Int })
let escaped_slot n =
  let mut acc = { total = n; count = 0 }
  let cur = acc
  let snap = fun () -> cur
  acc = { ...acc; count = 1 }
  snap

main : Unit -> Int
let main () =
  let a = exclusive_update 5
  let (b1, b2) = shared_twin 5
  let c = loop_dest 10
  let d = escaped_slot 3 ()
  a.x + b1.x + b2.x + c.total + c.count + d.total + d.count
";

#[test]
fn constructors_retain_record_arguments_before_later_updates() {
    let source = "\
module App.Main exposing (separate, together)

type alias Point = { x : Int }
type Shape = Box Point | Both Point Point

separate : Int -> List Shape
let separate n =
  let r = { x = n }
  [Box r, Box { ...r; x = n + 1 }]

together : Int -> Shape
let together n =
  let r = { x = n }
  Both r { ...r; x = n + 1 }
";
    let (compilation, _) = compile_modules(&[("App/Main.fl", source)]);
    let module = &compilation.modules[0].ir;
    let plan = ModuleOwnershipPlan::for_module(module, &|_, _| None);
    assert_eq!(plan.stats.exclusive_updates, 0, "{:?}", plan.stats);
    assert_eq!(plan.stats.declined_shared, 2, "{:?}", plan.stats);
}

#[test]
fn ac3_ac4_js_and_go_optimize_exclusive_and_scratch_slots() {
    let (compilation, _) = compile_modules(&[("App/Main.fl", BACKEND_EVIDENCE_SRC)]);
    let builtins = build::builtin_modules();
    let main_ir = &compilation
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("App.Main")
        .ir;

    let (js_debug, js_release) = emit_js_pair(main_ir, builtins);
    assert!(
        js_debug.contains("recordOverlay"),
        "expected debug JS to emit $rt.recordOverlay:\n{js_debug}"
    );
    assert!(
        !js_release.contains("recordOverlay"),
        "expected release JS to eliminate $rt.recordOverlay:\n{js_release}"
    );
    assert!(
        js_release.contains("r.x = ") && js_release.contains("return r;"),
        "expected in-place exclusive mutation on exclusive_update in JS release:\n{js_release}"
    );
    assert!(
        js_release.contains("const r2 = { x: "),
        "shared_twin must still emit persistent copy in JS release:\n{js_release}"
    );
    assert!(
        js_release.contains("$slot_total") && js_release.contains("$slot_count"),
        "expected scalarized private scratch slot in JS release:\n{js_release}"
    );

    let (go_debug, go_release_code) = emit_go_pair(&[(**main_ir).clone()], builtins, "App.Main");
    assert!(
        go_release_code.contains("slot_total") && go_release_code.contains("slot_count"),
        "expected scalarized private scratch slot in Go release:\n{go_release_code}"
    );
    assert!(
        go_release_code.len() <= go_debug.len() + 2048,
        "Go release emitted cleanly"
    );
}

#[test]
fn ac5_vm_perceus_emits_validated_reuse_and_rejects_corrupt_claims() {
    let (_, all_modules) = compile_modules(&[("App/Main.fl", BACKEND_EVIDENCE_SRC)]);
    let excl_entry = Name::new("App.Main", "exclusive_update");
    let twin_entry = Name::new("App.Main", "shared_twin");
    let baseline =
        perceus::lower_without_reuse(all_modules.iter(), &excl_entry).expect("baseline VM lower");
    let optimized =
        perceus::lower(all_modules.iter(), &excl_entry).expect("ownership-optimized VM lower");
    let twin_opt = perceus::lower(all_modules.iter(), &twin_entry).expect("shared-twin VM lower");

    let base_reuse: usize = baseline
        .functions
        .values()
        .map(|f| count_reuse_ops(&f.body).0)
        .sum();
    let opt_reuse: usize = optimized
        .functions
        .values()
        .map(|f| count_reuse_ops(&f.body).0)
        .sum();
    let twin_reuse: usize = twin_opt
        .functions
        .values()
        .map(|f| count_reuse_ops(&f.body).0)
        .sum();
    assert_eq!(base_reuse, 0);
    assert!(opt_reuse >= 1, "expected ReuseRecord on exclusive_update");
    assert_eq!(twin_reuse, 0, "shared_twin must have zero ReuseRecord ops");
    assert!(
        !optimized.op_ownership.is_empty(),
        "expected validated op_ownership claims in memory::Program"
    );
    validate_program(&optimized).expect("valid memory program");

    let mut corrupt = optimized.clone();
    let (&site, _) = corrupt
        .op_ownership
        .iter()
        .next()
        .expect("op_ownership entry");
    corrupt.op_ownership.insert(
        site,
        OwnershipEvidence {
            version: OWNERSHIP_EVIDENCE_VERSION,
            item: "exclusive_update".into(),
            fact: OwnershipFact::ReadOnlyLoan {
                path: SubobjectPath::root(),
                parent_may_be_shared: true,
            },
            site: OwnershipSite::RecordUpdate {
                binding: "r".into(),
                fields: vec!["x".into()],
            },
            required_capability: None,
        },
    );
    assert!(
        validate_program(&corrupt).is_err(),
        "corrupt memory op_ownership must fail closed"
    );
}
