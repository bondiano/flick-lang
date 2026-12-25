use super::{TempProject, run_repl_in};

#[test]
fn repl_client_rejects_listener_and_retains_previous_binding() {
    let proj = TempProject::new("runtime");
    proj.write(
        "flick.toml",
        r#"schema-version = 1

[project]
kind = "lib"
source-dir = "src"

[dependencies]
std = "0.5.0"
void-http = "0.5.0"

[target.vm]
runtime = "client"
"#,
    );
    let script = r#"import Http.Server
import Http.ServerResponse
let n = 41
let listener () = scope s { let _ = Http.Server.serve { host = "127.0.0.1"; port = 0; gracefulShutdownTimeout = None } (fun _ -> Http.ServerResponse.text "ok" Http.ServerResponse.defaults); () }
n + 1
:quit
"#;
    let out = run_repl_in(&proj.dir, &["--keep-going"], Some(script));
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "42 : Int",
        "{err}"
    );
    assert!(
        err.contains("client") && err.contains("http-listener"),
        "{err}"
    );

    #[cfg(feature = "http")]
    {
        let out = run_repl_in(&proj.dir, &["--runtime", "server"], Some(script));
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "42 : Int");
    }
}
