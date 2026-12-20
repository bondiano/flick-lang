use super::super::common::{flick_in, project};

const MAIN: &str = "module App.Main exposing (main)

import Arena
import Buffer
import Host
import Platform

main : () ->{State, Host.Console} Unit
let main () = scope {
  let slots = Arena.make ()
  let _ = Arena.alloc slots 1
  match (Arena.allocator Arena.managed_memory, Arena.budget 64) with
  | (Ok source, Some limit) ->
    match Arena.make_in source limit with
    | Ok arena -> Platform.stdout_line (show (Arena.remaining arena))
    | Err _ -> Platform.stdout_line \"refused\"
  | _ -> ()
}
";

/// Direct Wasm has no arena allocator. Both kinds of arena are refused at
/// build time by name, not by a generic kernel or seed binding error.
#[test]
fn direct_wasm_refuses_arenas_by_name_at_build_time() {
    let root = project(
        "wasm_arena_refusal",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\
                     [dependencies]\nstd = \"{}\"\n",
                    env!("CARGO_PKG_VERSION")
                ),
            ),
            ("src/App/Main.fl", MAIN),
        ],
    );
    let build = flick_in(&root, &["build", "--offline", "--target", "wasm"]);
    let stderr = String::from_utf8_lossy(&build.stderr);
    assert!(!build.status.success(), "{stderr}");
    assert!(stderr.contains("FLICK-P012"), "{stderr}");
    assert!(
        stderr.contains("direct Wasm does not support arenas"),
        "{stderr}"
    );
    assert!(!stderr.contains("unsupported kernel arity"), "{stderr}");
    assert!(
        !stderr.contains("unsupported Wasm seed foreign binding"),
        "{stderr}"
    );
}
