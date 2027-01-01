const QUANT_TRANS: &str = "\
module App.Trans exposing (MonadTrans(..), ReaderT(..), run_reader)

/// Quantified monad transformer.
class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type ReaderT r m a = ReaderT (r -> m a)

run_reader : (ReaderT r m a)^c -> r^d -> (m a)^(c + d)
let run_reader (ReaderT f) r = f r

instance Functor m => Functor (ReaderT r m) =
  let map f (ReaderT g) = ReaderT (fun r -> map f (g r))

instance Applicative m => Applicative (ReaderT r m) =
  let pure x = ReaderT (fun _ -> pure x)
  let map2 f (ReaderT ga) (ReaderT gb) = ReaderT (fun r -> map2 f (ga r) (gb r))

instance Monad m => Monad (ReaderT r m) =
  let flat_map f (ReaderT g) = ReaderT (fun r -> flat_map (fun a -> run_reader (f a) r) (g r))

instance MonadTrans (ReaderT r) =
  let lift ma = ReaderT (fun _ -> ma)
";

const QUANT_USE: &str = "\
module App.Use exposing (lifted_add, run_it)
import App.Trans exposing (MonadTrans(..), run_reader)

lifted_add : (MonadTrans t, MonadTrans u, Monad m) => Int -> (m Int)^c -> (t (u m) Int)^c
let lifted_add delta ma = map (+ delta) (lift (lift ma))

run_it : Int -> Option Int
let run_it x = run_reader (run_reader (lifted_add 7 (Some x)) 1) 2
";

const QUANT_OTHER: &str = "\
module App.Other exposing (ok)
ok : Int
let ok = 1
";

fn quant_host(trans: &str, consumer: &str) -> Memory {
    Memory(BTreeMap::from([
        (PathBuf::from("/p/src/App/Trans.fl"), trans.to_owned()),
        (PathBuf::from("/p/src/App/Use.fl"), consumer.to_owned()),
        (PathBuf::from("/p/src/App/Other.fl"), QUANT_OTHER.to_owned()),
    ]))
}

fn quant_roots() -> [PathBuf; 2] {
    [
        PathBuf::from("/p/src/App/Use.fl"),
        PathBuf::from("/p/src/App/Other.fl"),
    ]
}

fn quant_analyze(
    host: &Memory,
    cache: Option<&mut ModuleCache>,
) -> (BTreeMap<String, Arc<Typing>>, Vec<String>) {
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let roots = quant_roots();
    let analysis = match cache {
        Some(cache) => analyze_with(host, &mut sources, Some(&project), &roots, cache),
        None => analyze(host, &mut sources, Some(&project), &roots),
    };
    let typings = analysis
        .modules
        .iter()
        .map(|m| (m.name.clone(), Arc::clone(&m.typing)))
        .collect();
    let diagnostics = analysis
        .diagnostics
        .iter()
        .map(|d| format!("{} {}", d.code, d.message))
        .collect();
    (typings, diagnostics)
}

fn quant_compile(
    host: &Memory,
    cache: Option<&mut ModuleCache>,
) -> (Vec<String>, BTreeMap<String, String>) {
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let roots = quant_roots();
    let output = run(
        host,
        &mut sources,
        Some(&project),
        &roots,
        Mode::Compile,
        cache,
        None,
    );
    let diagnostics = output
        .diagnostics
        .iter()
        .map(|d| format!("{} {}", d.code, d.message))
        .collect();
    let ir_by_module = output
        .compilation
        .modules
        .iter()
        .map(|m| (m.name.clone(), ir::print(&m.ir)))
        .collect();
    (diagnostics, ir_by_module)
}

#[test]
fn quantified_superclass_incremental_cache_matches_cold_across_edits() {
    let mut cache = ModuleCache::default();
    let base_host = quant_host(QUANT_TRANS, QUANT_USE);
    let (first, first_diags) = quant_analyze(&base_host, Some(&mut cache));
    assert!(first_diags.is_empty(), "{first_diags:?}");
    let (again, again_diags) = quant_analyze(&base_host, Some(&mut cache));
    assert!(again_diags.is_empty(), "{again_diags:?}");
    assert!(Arc::ptr_eq(&first["App.Trans"], &again["App.Trans"]));
    assert!(Arc::ptr_eq(&first["App.Use"], &again["App.Use"]));
    assert!(Arc::ptr_eq(&first["App.Other"], &again["App.Other"]));

    // Edit 1a: comments-only edit in producer reuses consumer and unrelated module.
    let comment_host = quant_host(
        &QUANT_TRANS.replace(
            "/// Quantified monad transformer.",
            "/// Updated comment without semantic change.",
        ),
        QUANT_USE,
    );
    let (commented, comment_diags) = quant_analyze(&comment_host, Some(&mut cache));
    assert_eq!(comment_diags, quant_analyze(&comment_host, None).1);
    assert!(comment_diags.is_empty(), "{comment_diags:?}");
    assert!(!Arc::ptr_eq(&again["App.Trans"], &commented["App.Trans"]));
    assert!(Arc::ptr_eq(&again["App.Use"], &commented["App.Use"]));
    assert!(Arc::ptr_eq(&again["App.Other"], &commented["App.Other"]));

    // Edit 1b: quantified binder alpha-rename (`m -> n`) matches clean build and reuses unrelated module.
    let alpha_host = quant_host(
        &QUANT_TRANS.replace(
            "class (forall m. Monad m => Monad (t m)) => MonadTrans",
            "class (forall n. Monad n => Monad (t n)) => MonadTrans",
        ),
        QUANT_USE,
    );
    let (alpha, alpha_diags) = quant_analyze(&alpha_host, Some(&mut cache));
    assert_eq!(alpha_diags, quant_analyze(&alpha_host, None).1);
    assert!(alpha_diags.is_empty(), "{alpha_diags:?}");
    assert!(Arc::ptr_eq(&commented["App.Other"], &alpha["App.Other"]));

    // Edit 2a: changing quantified superclass head invalidates consumer and matches cold FLICK-C001.
    let head_host = quant_host(
        &QUANT_TRANS.replace(
            "class (forall m. Monad m => Monad (t m)) => MonadTrans",
            "class (forall m. Monad m => Functor (t m)) => MonadTrans",
        ),
        QUANT_USE,
    );
    let (head_warm, head_diags) = quant_analyze(&head_host, Some(&mut cache));
    let (_, head_cold) = quant_analyze(&head_host, None);
    assert!(!Arc::ptr_eq(&alpha["App.Use"], &head_warm["App.Use"]));
    assert!(
        head_diags.iter().any(|d| d.starts_with("FLICK-C001")),
        "{head_diags:?}"
    );
    assert_eq!(head_diags, head_cold);

    // Edit 2b: changing quantified premise / kind / capture contract invalidates consumer cleanly.
    let capture_host = quant_host(
        &QUANT_TRANS.replace(
            "lift : forall c m a. Monad m => (m a)^c -> (t m a)^c",
            "lift : forall m a. Monad m => m a -> t m a",
        ),
        QUANT_USE,
    );
    let (_, cap_warm_diags) = quant_analyze(&capture_host, Some(&mut cache));
    let (_, cap_cold_diags) = quant_analyze(&capture_host, None);
    assert_eq!(cap_warm_diags, cap_cold_diags);
    assert!(
        !cap_warm_diags.is_empty(),
        "dropping capture polymorphism on lift must invalidate capture-polymorphic consumer"
    );

    // Restore clean baseline before Edit 3a.
    let (_, restored_diags) = quant_analyze(&base_host, Some(&mut cache));
    assert!(restored_diags.is_empty(), "{restored_diags:?}");

    // Edit 3a: adding a competing/overlapping instance invalidates consumer with FLICK-C003 matching cold.
    let overlap_src = format!(
        "{QUANT_TRANS}\ninstance MonadTrans (ReaderT Int) =\n  let lift ma = ReaderT (fun _ -> ma)\n"
    );
    let overlap_host = quant_host(&overlap_src, QUANT_USE);
    let (_, overlap_warm) = quant_analyze(&overlap_host, Some(&mut cache));
    let (_, overlap_cold) = quant_analyze(&overlap_host, None);
    assert!(
        overlap_warm.iter().any(|d| d.starts_with("FLICK-C003")),
        "overlapping MonadTrans instance must emit C003: {overlap_warm:?}"
    );
    assert_eq!(overlap_warm, overlap_cold);

    // Edit 3b: changing selected instance method body re-lowers producer IR identically to cold compile.
    let mut compile_cache = ModuleCache::default();
    let (base_c_diags, base_ir) = quant_compile(&base_host, Some(&mut compile_cache));
    assert!(base_c_diags.is_empty(), "{base_c_diags:?}");
    let body_host = quant_host(
        &QUANT_TRANS.replace(
            "let lift ma = ReaderT (fun _ -> ma)",
            "let lift ma = ReaderT (fun _ -> flat_map pure ma)",
        ),
        QUANT_USE,
    );
    let (warm_c_diags, warm_ir) = quant_compile(&body_host, Some(&mut compile_cache));
    let (cold_c_diags, cold_ir) = quant_compile(&body_host, None);
    assert!(warm_c_diags.is_empty(), "{warm_c_diags:?}");
    assert_eq!(warm_c_diags, cold_c_diags);
    assert_eq!(warm_ir, cold_ir);
    assert_ne!(warm_ir["App.Trans"], base_ir["App.Trans"]);
}

#[cfg(feature = "native-project")]
#[test]
fn quantified_superclass_module_store_persists_invalidates_and_recovers() {
    let saved: Saved = Arc::default();
    let base_host = quant_host(QUANT_TRANS, QUANT_USE);

    let compile_with_store = |host: &Memory| {
        let mut cache = ModuleCache::of_process("quant-compat", &saved);
        let (diags, ir_map) = quant_compile(host, Some(&mut cache));
        (diags, ir_map, cache.taken())
    };

    // Process 1: cold compile populates store.
    let (d1, ir1, hits1) = compile_with_store(&base_host);
    assert!(d1.is_empty(), "{d1:?}");
    assert_eq!(hits1, 0);

    // Process 2: unchanged fresh process restores all 3 modules from store.
    let (d2, ir2, hits2) = compile_with_store(&base_host);
    assert!(d2.is_empty(), "{d2:?}");
    assert_eq!(ir2, ir1);
    assert_eq!(hits2, 3);

    // Process 3: Edit 1a (comment-only) restores consumer & unrelated module from store.
    let comment_host = quant_host(
        &QUANT_TRANS.replace(
            "/// Quantified monad transformer.",
            "/// Fresh process comment edit.",
        ),
        QUANT_USE,
    );
    let (d3, ir3, hits3) = compile_with_store(&comment_host);
    assert!(d3.is_empty(), "{d3:?}");
    assert_eq!(hits3, 2, "App.Use and App.Other must be restored from ModuleStore");
    assert_eq!(ir3["App.Use"], ir1["App.Use"]);

    // Process 4: Edit 3a (competing instance) matches cold diagnostics.
    let overlap_host = quant_host(
        &format!(
            "{QUANT_TRANS}\ninstance MonadTrans (ReaderT Int) =\n  let lift ma = ReaderT (fun _ -> ma)\n"
        ),
        QUANT_USE,
    );
    let (d4, _, _) = compile_with_store(&overlap_host);
    let (cold_d4, _) = quant_compile(&overlap_host, None);
    assert!(d4.iter().any(|d| d.starts_with("FLICK-C003")), "{d4:?}");
    assert_eq!(d4, cold_d4);

    // Process 5: Edit 3b (method body edit) matches cold compiled IR.
    let body_host = quant_host(
        &QUANT_TRANS.replace(
            "let lift ma = ReaderT (fun _ -> ma)",
            "let lift ma = ReaderT (fun _ -> flat_map pure ma)",
        ),
        QUANT_USE,
    );
    let (d5, ir5, _) = compile_with_store(&body_host);
    let (cold_d5, cold_ir5) = quant_compile(&body_host, None);
    assert!(d5.is_empty(), "{d5:?}");
    assert_eq!(d5, cold_d5);
    assert_eq!(ir5, cold_ir5);

    // Corrupt entries fail safely and trigger a clean rebuild: the values
    // alone, then the graph too.
    compile_with_store(&base_host);
    for values_only in [true, false] {
        let graph = |name: &str| !name.starts_with('[');
        for (name, bytes) in saved.lock().expect("the store").iter_mut() {
            if !(values_only && graph(name)) {
                bytes.truncate(bytes.len() / 2);
            }
        }
        let (d6, ir6, _) = compile_with_store(&base_host);
        assert!(d6.is_empty(), "{d6:?}");
        assert_eq!(ir6, ir1);
    }
}

#[test]
fn quantified_superclass_inline_module_relocates_identically_to_json() {
    let parent = "\
module App.Parent exposing (parent_lifted, parent_run)
module Child exposing (MonadTrans(..), ReaderT(..), run_reader) =
  class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =
    lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
  type ReaderT r m a = ReaderT (r -> m a)
  run_reader : (ReaderT r m a)^c -> r^d -> (m a)^(c + d)
  let run_reader (ReaderT f) r = f r
  instance Functor m => Functor (ReaderT r m) =
    let map f (ReaderT g) = ReaderT (fun r -> map f (g r))
  instance Applicative m => Applicative (ReaderT r m) =
    let pure x = ReaderT (fun _ -> pure x)
    let map2 f (ReaderT ga) (ReaderT gb) = ReaderT (fun r -> map2 f (ga r) (gb r))
  instance Monad m => Monad (ReaderT r m) =
    let flat_map f (ReaderT g) = ReaderT (fun r -> flat_map (fun a -> run_reader (f a) r) (g r))
  instance MonadTrans (ReaderT r) =
    let lift ma = ReaderT (fun _ -> ma)

parent_lifted : (Child.MonadTrans t, Child.MonadTrans u, Monad m) => Int -> (m Int)^c -> (t (u m) Int)^c
let parent_lifted delta ma = map (+ delta) (Child.lift (Child.lift ma))

parent_run : Int -> Option Int
let parent_run x = Child.run_reader (Child.run_reader (parent_lifted 3 (Some x)) 1) 2
";
    let external = "\
module App.External exposing (ext_run)
import App.Parent exposing (parent_run)

ext_run : Int -> Option Int
let ext_run x = parent_run x
";
    let host = Memory(BTreeMap::from([
        (PathBuf::from("/p/src/App/Parent.fl"), parent.to_owned()),
        (PathBuf::from("/p/src/App/External.fl"), external.to_owned()),
    ]));
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let analysis = analyze(
        &host,
        &mut sources,
        Some(&project),
        &[PathBuf::from("/p/src/App/External.fl")],
    );
    assert!(
        analysis.diagnostics.is_empty(),
        "quantified inline relocation must succeed: {:?}",
        analysis.diagnostics
    );
    let parent_compiled = analysis
        .compilation
        .modules
        .iter()
        .find(|m| m.name == "App.Parent")
        .expect("compiled App.Parent");
    let parent_json = serde_json::to_string(&*parent_compiled.ir).expect("parent IR json");
    assert!(
        parent_json.contains("\"Lambda\""),
        "relocated inline module must keep Dict::Lambda: {parent_json}"
    );
    assert!(
        parent_json.contains("\"Apply\""),
        "relocated parent helper must keep Dict::Apply: {parent_json}"
    );
}
