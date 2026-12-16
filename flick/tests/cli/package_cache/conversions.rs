//! Conversion evidence must survive publication and have a single owner
//! independent of the order in which a client discovers the instances.
use super::*;
use flick_core::iface;

const PROVIDER: &str = r"module Geo exposing (UserId(..), Seconds(..), Box(..), Positive(..), ValidationError(..))

import Std.Base exposing (Into(..), From(..), TryInto(..))

unboxed type UserId = UserId String

instance Into String UserId =
  let into = UserId

type Seconds = Seconds Int

instance From Seconds Int =
  let from_value n = Seconds (60 * n)

type Box a = Box a

instance Into a b => From (Box b) (Box a) =
  let from_value (Box x) = Box (into x)

type Positive = Positive Int
type ValidationError = NonPositive Int
  deriving Show

instance TryInto Int Positive ValidationError =
  let try_into n = if n > 0 then Ok (Positive n) else Err (NonPositive n)
";

const CLIENT: &str = r#"module App.Main exposing (main)

import Geo exposing (UserId(..), Seconds(..), Box(..), Positive(..), ValidationError(..))
import Std.Base exposing (Into(..), From(..), TryInto(..))
import Int
import UInt8
import Host
import Platform

timeout : Into a Seconds => a -> Int
let timeout value =
  let Seconds n = into value
  n

checked : TryInto a b e => a -> Result e b
let checked = try_into

main : Unit ->{Host.Console} Unit
let main () =
  let UserId id = into "u-42"
  let Seconds direct = from_value 2
  let boxed : Box Seconds = into (Box 3)
  let (Box (Seconds nested)) = boxed
  let validated : Result ValidationError Positive = checked (-1)
  let parsed : Result Int.ParseError Int = checked "12x"
  let narrowed : Result UInt8.NarrowError UInt8 = checked 256
  Platform.stdout_line id
  Platform.stdout_line (show nested)
  Platform.stdout_line (show (direct, timeout 2, timeout (Seconds 41)))
  match validated with
  | Err e -> Platform.stdout_line (show e)
  | Ok _ -> Platform.stdout_line "unexpected success"
  Platform.stdout_line (show parsed)
  Platform.stdout_line (show narrowed)
"#;

#[test]
fn conversions_run_from_source_and_saved_interfaces() {
    let (root, geo) = fetched("package-cache-conversions");
    declare_std(&root);
    fs::write(&geo, PROVIDER).expect("provider");
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(args)
            .current_dir(root.join("app"))
            .env("FLICK_STORE", root.join("store"))
            .env("XDG_CACHE_HOME", root.join("cache"))
            .output()
            .expect("run flick");
        assert!(out.status.success(), "{out:?}");
        out.stdout
    };
    let mut source_interface = None;
    for seconds in [41, 42] {
        if seconds == 42 {
            // Force a new consumer to use the published provider alone.
            fs::remove_file(&geo).expect("withdraw provider source");
        }
        let client = CLIENT.replace("Seconds 41", &format!("Seconds {seconds}"));
        fs::write(root.join("app/src/App/Main.fl"), client).expect("consumer");
        let stdout = run(&["run", "--target", "vm", "--offline"]);
        let expected = format!(
            "u-42\n180\n(120, 120, {seconds})\nNonPositive -1\nErr (InvalidInt \"12x\")\nErr (OutOfRange 256)\n"
        );
        assert_eq!(String::from_utf8_lossy(&stdout), expected);
        // Inspection and VM execution have separate package caches.
        let bytes = run(&["inspect", "Geo", "--emit", "iface", "--offline"]);
        let published = iface::read(&bytes, "Geo").expect("public interface");
        if let Some(original) = &source_interface {
            assert_eq!(original, &published);
        } else {
            source_interface = Some(published);
        }
    }
    // A companion is explicit-only and a standalone Into has no reverse implication.
    let bad = CLIENT
        .replace(
            "  let Seconds direct = from_value 2",
            "  let accidental : Seconds = (2 : Int)\n  let Seconds direct = accidental",
        )
        .replace("into \"u-42\"", "from_value \"u-42\"");
    fs::write(root.join("app/src/App/Main.fl"), bad).expect("reject invalid uses");
    let (status, err) = flick_output(&root, "cache", &["check", "--offline"]);
    assert_eq!(status, Some(1), "{err}");
    for part in ["FLICK-T003", "FLICK-C001", "From UserId String"] {
        assert!(err.contains(part), "{err}");
    }
}

const MANIFEST: &str = concat!(
    "schema-version = 1\n[project]\nkind = \"lib\"\n[dependencies]\nstd = \"",
    env!("CARGO_PKG_VERSION"),
    "\"\n"
);

#[test]
fn conflicting_source_and_target_instances_meet_at_the_consumer() {
    // The target imports only the type. The source's generic instance
    // lives in a separate module that the consumer can import independently.
    let target = format!("{MANIFEST}source = {{ path = \"../source\" }}\n");
    let app = format!("{target}duration = {{ path = \"../duration\" }}\n");
    let root = project(
        "conversion-conflicts",
        &[
            ("source/flick.toml", MANIFEST),
            (
                "source/src/Provider.fl",
                "module Provider exposing (Source(..))\ntype Source a = Source (Source a)\n",
            ),
            (
                "source/src/General.fl",
                r"module General exposing (..)
import Provider exposing (Source(..))
impossible : Source a -> b
let rec impossible (Source rest) = impossible rest
instance Into (Source a) b =
  let into = impossible
",
            ),
            ("duration/flick.toml", &target),
            ("app/flick.toml", &app),
            (
                "app/src/Relay.fl",
                "module Relay exposing (..)\nimport General\n",
            ),
        ],
    );
    for instance in [
        "instance Into (Source Int) Target =\n  let into _ = Target",
        "instance From Target (Source Int) =\n  let from_value _ = Target",
    ] {
        let specific = format!(
            "module Specific exposing (Target(..))\nimport Provider exposing (Source)\ntype Target = Target\n{instance}\n"
        );
        let path = root.join("duration/src");
        fs::create_dir_all(&path).expect("duration sources");
        fs::write(path.join("Specific.fl"), specific).expect("target instance");
        for imports in [
            "import General\nimport Specific",
            "import Specific\nimport General",
            "import Relay\nimport Specific",
        ] {
            let client = format!("module Client exposing (..)\n{imports}\n");
            fs::write(root.join("app/src/Client.fl"), client).expect("client");
            let (status, err) = flick_output(&root, "cache", &["check"]);
            assert_eq!(status, Some(1), "{err}");
            assert_eq!(err.matches("error[").count(), 1, "{err}");
            for part in [
                "FLICK-C003",
                "Client.fl",
                "General",
                "Specific",
                "Into (Source Int) Target",
            ] {
                assert!(err.contains(part), "{imports}: {err}");
            }
        }
    }
}

#[test]
fn nested_alias_and_error_arguments_do_not_grant_ownership() {
    let app = format!("{MANIFEST}foreign = {{ path = \"../foreign\" }}\n");
    let root = project(
        "conversion-ownership",
        &[
            ("foreign/flick.toml", MANIFEST),
            (
                "foreign/src/Foreign.fl",
                "module Foreign exposing (Id(..))\ntype Id = Id Int\n",
            ),
            ("app/flick.toml", &app),
            (
                "app/src/Client.fl",
                r"module Client exposing (..)
import Foreign exposing (Id(..))
type Local = Local
type alias Alias = Id
type Wrapper a = Wrapper a
type Any = Any

instance Into Id (Wrapper Id) =
  let into = Wrapper
instance Into a Any =
  let into _ = Any

instance Into Int Alias =
  let into = Id
instance Into Id (List Local) =
  let into _ = []
instance TryInto String Id Local =
  let try_into _ = Err Local
",
            ),
        ],
    );
    let (status, err) = flick_output(&root, "cache", &["check"]);
    assert_eq!(status, Some(1), "{err}");
    assert_eq!(err.matches("error[FLICK-C006]").count(), 3, "{err}");
    assert_eq!(err.matches("error[").count(), 3, "{err}");
}

#[test]
fn explicit_identity_is_rejected_in_the_defining_package() {
    let app = format!("{MANIFEST}units = {{ path = \"../units\" }}\n");
    let root = project(
        "conversion-identity-conflict",
        &[
            ("units/flick.toml", MANIFEST),
            (
                "units/src/Units.fl",
                r"module Units exposing (Seconds(..))
type Seconds = Seconds Int
instance Into Seconds Seconds =
  let into (Seconds n) = Seconds (n + 1)
",
            ),
            ("app/flick.toml", &app),
            (
                "app/src/Client.fl",
                "module Client exposing (..)\nimport Units\n",
            ),
        ],
    );
    let (status, err) = flick_output(&root, "cache", &["check"]);
    assert_eq!(status, Some(1), "{err}");
    for part in ["FLICK-C003", "Units.fl", "Into Seconds Seconds", "identity"] {
        assert!(err.contains(part), "{err}");
    }
}
