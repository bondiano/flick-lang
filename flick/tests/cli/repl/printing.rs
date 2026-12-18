//! How the REPL prints values: typed results, `Show` overrides, opaque
//! types, truncation, cycles, and wrapping at the terminal width.

use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use super::{run_repl_piped, stderr, stdout};

#[test]
fn repl_prints_typed_values_show_overrides_opaque_types_truncation_and_cycles() {
    let script = "\
[1, 2, 3]
{ name = \"a\"; age = 3 }
Some (Ok 1)
identity
type Secret = Secret String
instance Show Secret =
  let show _ = \"<redacted>\"

Secret \"hunter2\"
type Box a = Box a
instance Show a => Show (Box a) =
  let show (Box x) = \"Box<\" ++ show x ++ \">\"

Box 42
Box identity
type Point = Point Int Int deriving Show
Point 3 4
show (Point 3 4)
import OrderedMap
OrderedMap.empty
[OrderedMap.empty]
List.range 0 10000
import Ref
type Node = Node (Ref (Option Node))
let! r = Ref.make (None : Option Node)
let! () = Ref.set r (Some (Node r))
r
:quit
";
    let out = run_repl_piped(script);
    assert!(
        out.status.success(),
        "repl failed: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        err_text.is_empty(),
        "unexpected repl stderr:\n{err_text}\nstdout:\n{out_text}"
    );
    // Piped stdout is non-TTY: must contain zero ANSI escape codes.
    assert!(
        !out_text.contains('\x1b'),
        "non-TTY output contained ANSI escapes:\n{out_text:?}"
    );

    assert!(
        out_text.contains("[1, 2, 3] : List Int"),
        "missing list output:\n{out_text}"
    );
    assert!(
        out_text.contains("{ name = \"a\", age = 3 } : ")
            || out_text.contains("{ age = 3, name = \"a\" } : "),
        "missing record output:\n{out_text}"
    );
    assert!(
        out_text.contains("Some (Ok 1) : forall (linear a). (Option (Result a Int))^{none}"),
        "missing nested constructor output:\n{out_text}"
    );
    assert!(
        out_text.contains("<function> : a -> a"),
        "missing function output:\n{out_text}"
    );
    assert!(
        out_text.contains("<redacted> : Secret"),
        "explicit handwritten Show should override structural output:\n{out_text}"
    );
    assert!(
        out_text.contains("Box<42> : (Box Int)^{none}"),
        "parameterized explicit Show should run when inner Show resolves:\n{out_text}"
    );
    assert!(
        out_text.contains("Box <function> : "),
        "parameterized explicit Show should fall back to structural when inner Show is absent:\n{out_text}"
    );
    assert!(
        out_text.contains("Point 3 4 : Point"),
        "deriving Show should use structural output:\n{out_text}"
    );
    assert!(
        out_text.contains("<OrderedMap> : OrderedMap a b"),
        "opaque std type should print <OrderedMap> without leaking internals:\n{out_text}"
    );
    assert!(
        out_text.contains("[<OrderedMap>] : List (OrderedMap a b)"),
        "nested opaque std type should print [<OrderedMap>]:\n{out_text}"
    );
    assert!(
        out_text.contains("… (9900 more)"),
        "10,000-element list should truncate with ellipsis and remaining count:\n{out_text}"
    );
    assert!(
        out_text.contains("ref (Some (Node <cycle>)) : Ref (Option Node)"),
        "cyclic Ref should render <cycle>:\n{out_text}"
    );
}

#[test]
fn repl_respects_columns_width_40_and_120() {
    let script = "{ username = \"ada_lovelace\"; role = \"admin\"; active = true }\n:quit\n";
    let run_with_cols = |cols: &str| {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["repl"])
            .current_dir(&repo)
            .env("PATH", "")
            .env("COLUMNS", cols)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn flick repl");
        child
            .stdin
            .take()
            .expect("piped stdin")
            .write_all(script.as_bytes())
            .expect("write repl stdin");
        let out = child.wait_with_output().expect("wait repl");
        assert!(
            out.status.success(),
            "repl failed (COLUMNS={cols}): status={:?}\nstdout={}\nstderr={}",
            out.status,
            stdout(&out),
            stderr(&out)
        );
        assert!(
            stderr(&out).is_empty(),
            "unexpected stderr (COLUMNS={cols}): {}",
            stderr(&out)
        );
        stdout(&out)
    };

    let wide = run_with_cols("120");
    let narrow = run_with_cols("40");
    assert!(!wide.contains('\x1b'));
    assert!(!narrow.contains('\x1b'));
    // At width 120 the record and type fit on a single line; at width 40 they wrap across lines.
    assert_eq!(wide.lines().count(), 1, "expected 1 line at 120:\n{wide}");
    assert!(
        narrow.lines().count() >= 5,
        "expected multiline wrap at 40:\n{narrow}"
    );
    assert!(
        narrow.contains("\n  : {"),
        "expected type to wrap cleanly under value at 40:\n{narrow}"
    );
}
