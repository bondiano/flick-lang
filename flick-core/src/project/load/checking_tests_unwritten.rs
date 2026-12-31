//! What a check finds of other modules without a name of it in the text.

use super::names::Checkout;
use super::*;
use crate::source::Span;

/// The compiler asks for some values by names that the text does not have.
#[test]
fn a_value_that_the_compiler_looks_for_has_a_module_checked_again() {
    const TYPE: &str =
        "import Codec\n\ntype alias UserName = { name : String }\n  deriving Schema\n";
    const EMPTY: &str = "spare : Int\nlet spare = 1\n";
    let cases = [
        (
            "import A.Base exposing (UserName)\nimport HttpApi.Derive\n\nuse : PureCodec Json UserName\nlet use = (HttpApi.Derive.wire_codec : PureCodec Json UserName)\n",
            TYPE,
            "user_name : PureCodec Json UserName\nlet user_name = Codec.json UserName.schema\n",
        ),
        (
            "import A.Base as Option\n\nuse : Option Int -> Int\nlet use o =\n  match o with\n  | Some x -> x\n  | None -> 0\n",
            EMPTY,
            "with_default : Int -> Option Int -> Int\nlet with_default d _ = d\n",
        ),
        (
            "import A.Base exposing (..)\n\nonce : (Int -> Int) -> Int\nlet once f = f spare\n\nuse : Int\nlet use = once (fun x -> x)\n",
            EMPTY,
            "identity : Int -> Int\nlet identity n = n + 1\n",
        ),
    ];
    let found = |host: &Checkout, cache: Option<&mut ModuleCache>| {
        let roots = ["Base", "Use"].map(|name| format!("/p/src/A/{name}.fl").into());
        let all = said_for(host, &roots, Mode::Compile, cache, 0, |project| {
            let at = Span::new(project.config_file, 0, 0);
            project.config.dependencies = (["std", "stream", "http"].into_iter())
                .map(|name| Dependency {
                    name: name.into(),
                    source: Source::Path(format!("../repository/packages/{name}")),
                    span: at,
                })
                .collect();
        });
        (all.0, all.1.get("A.Use").and_then(|(_, ir)| ir.clone()))
    };
    for (reader, base, value) in cases {
        let hosts = ["", value].map(|value| {
            Checkout(with_use(
                &format!("module A.Base exposing (..)\n\n{base}\n{value}"),
                &format!("module A.Use exposing (use)\n\n{reader}"),
            ))
        });
        let [without, with] = hosts.each_ref().map(|host| found(host, None));
        assert!(without != with, "{value} changes nothing: {:?}", with.0);
        let mut cache = ModuleCache::default();
        for (host, clean) in [(0, &without), (1, &with), (0, &without)] {
            let kept = found(&hosts[host], Some(&mut cache));
            assert!(kept == *clean, "{value}: {:?}, not {:?}", kept.0, clean.0);
        }
    }
}

/// The type of a value decides which modules a check knows, and those say how
/// a value they declare is called wherever it is passed on.
#[test]
fn the_modules_that_unnamed_values_mention_are_read() {
    const FAR: &str = "module A.Far exposing (T, make, twice)\n\ntype T = T Int\n\nmake : Int -> T\nlet make n = T n\n\ntwice : ~(Eff r e Int)^c ->{r; e} Int\nlet twice job = await job + await job\n";
    const USE: &str = "module A.Use exposing (use)\n\nimport A.Mid exposing (twice)\n\nask : Int ->{IO} Int\nlet ask n = n\n\nuse : Int ->{IO} Int\nlet use n = twice (ask n)\n";
    let hosts = ["Int\nlet spare = 1", "A.Far.T\nlet spare = A.Far.make 1"].map(|spare| {
        let mid = format!(
            "module A.Mid exposing (spare, twice)\n\nimport A.Far exposing (twice)\n\nspare : {spare}\n"
        );
        let files = [("Far", FAR), ("Mid", &mid), ("Use", USE)];
        let files = files.map(|(name, text)| (format!("/p/src/A/{name}.fl").into(), text.into()));
        Memory(BTreeMap::from(files))
    });
    let clean = hosts.each_ref().map(|host| said(host, Mode::Compile, None));
    let mut cache = ModuleCache::default();
    for n in [0, 1, 0, 1] {
        let kept = said(&hosts[n], Mode::Compile, Some(&mut cache));
        assert!(kept == clean[n], "{n}: {:?}, not {:?}", kept.0, clean[n].0);
    }
    assert!(clean[1].0.is_empty(), "{:?}", clean[1].0);
    assert!(clean[0].0.is_empty(), "{:?}", clean[0].0);
}
