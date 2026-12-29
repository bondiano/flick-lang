//! Choose a single owner for each family of reachable adapter bindings.

use super::builtin_modules_of;
use crate::codegen::EffectBridge;
use crate::ir::Module;
use crate::project::Compilation;
use flick_backend_support::bridge_select;

pub fn select(
    compilation: &Compilation,
    available: EffectBridge,
    runners: &[(String, String)],
) -> EffectBridge {
    select_modules_with_roots(
        compilation.modules.iter().map(|module| &*module.ir),
        available,
        runners
            .iter()
            .map(|(_, module)| (module.clone(), "run".to_owned()))
            .collect(),
    )
}

#[cfg(test)]
fn select_modules<'a>(
    modules: impl Iterator<Item = &'a Module>,
    available: EffectBridge,
) -> EffectBridge {
    select_modules_with_roots(modules, available, Vec::new())
}

fn select_modules_with_roots<'a>(
    modules: impl Iterator<Item = &'a Module>,
    available: EffectBridge,
    pending: Vec<(String, String)>,
) -> EffectBridge {
    bridge_select::select(modules, builtin_modules_of(true).iter(), available, pending)
}

#[cfg(test)]
mod tests {
    use super::{select_modules, select_modules_with_roots};
    use crate::codegen::EffectBridge;
    use crate::ir::tests::lower_text;
    use std::iter::once;

    #[test]
    fn portable_views_keep_the_bridge_idle() {
        let module = lower_text(
            "App",
            "module App exposing (label)\nimport Ui.Node as N\nlabel : N.Node Unit\nlet label = N.text \"portable\"\n",
        )
        .expect("lowers");
        assert_eq!(
            select_modules(once(&module), EffectBridge::Available),
            EffectBridge::Available
        );
    }

    const PROCEDURE: &str = "greet : Rpc.Rpc \"greet\" (String ->{r} String)\n\
         let greet = Rpc.make (Record.label : Record.Label \"greet\") |> Rpc.with_payload (Codec.json Schema.string) |> Rpc.with_success (Codec.json Schema.string)\n";

    #[test]
    fn a_client_of_a_procedure_keeps_rpc_on_flicks_runtime() {
        let text = format!(
            "module App exposing (run)\n\nimport Codec\nimport Rpc\nimport Schema\n{PROCEDURE}run : Unit ->{{Async; Rpc.ClientError}} String\nlet run () = Rpc.call \"/rpc\" greet \"Ada\"\n"
        );
        let module = lower_text("App", &text).expect("lowers");
        assert_eq!(
            select_modules(once(&module), EffectBridge::Available),
            EffectBridge::Available
        );
    }

    #[test]
    fn a_server_takes_every_web_binding_from_the_adapter() {
        let text = format!(
            "module App exposing (port, run)\n\nimport Codec\nimport Rpc\nimport Schema\n{PROCEDURE}run : Unit ->{{Async; Rpc.ClientError}} String\nlet run () = Rpc.call \"/rpc\" greet \"Ada\"\nport : Rpc.Server s -> Float\nlet port = Rpc.port\n"
        );
        let module = lower_text("App", &text).expect("lowers");
        assert_eq!(
            select_modules(once(&module), EffectBridge::Available),
            EffectBridge::AvailableWithWeb
        );
    }

    #[test]
    fn an_http_response_on_rt_keeps_the_rpc_client_on_flicks_runtime() {
        let text = format!(
            "module App exposing (page, run)\n\nimport Codec\nimport Rpc\nimport Http.ClientResponse\nimport Http.ServerResponse\nimport Schema\n{PROCEDURE}run : Unit ->{{Async; Rpc.ClientError}} String\nlet run () = Rpc.call \"/rpc\" greet \"Ada\"\npage : Http.ClientResponse.ClientResponse -> Http.ServerResponse.ServerResponse\nlet page = Http.ServerResponse.from_client_response\n"
        );
        let module = lower_text("App", &text).expect("lowers");
        assert_eq!(
            select_modules(once(&module), EffectBridge::Available),
            EffectBridge::Available
        );
    }

    #[test]
    fn a_cloudflare_runner_owns_web_values_without_a_source_reference_to_its_run() {
        let module = lower_text("App", "module App exposing (main)\n\nimport Http.ServerResponse\nmain : Unit -> Http.ServerResponse.ServerResponse\nlet main () = Http.ServerResponse.empty Http.ServerResponse.defaults\n").expect("lowers");
        assert_eq!(
            select_modules_with_roots(
                once(&module),
                EffectBridge::Available,
                vec![("Runner.Cloudflare".to_owned(), "run".to_owned())]
            ),
            EffectBridge::AvailableWithWeb
        );
    }

    #[test]
    fn pure_streams_stay_on_rt_without_effect_adapter() {
        let module = lower_text(
            "App",
            "module App exposing (main)\n\nimport Stream\n\
             main : Unit ->{} List Int\n\
             let main () = Stream.run_collect (Stream.map (+ 1) (Stream.range 1 5))\n",
        )
        .expect("lowers");
        assert_eq!(
            select_modules(once(&module), EffectBridge::Available),
            EffectBridge::Available
        );
    }

    #[test]
    fn adapter_only_stream_binding_switches_whole_stream_family_to_adapter() {
        let module = lower_text(
            "App",
            r"module App exposing (main)

import PubSub
import Stream
main : Unit ->{Alloc} List Int
let main () =
  let hub : PubSub.PubSub Int = PubSub.unbounded { replay = None }
  Stream.run_collect (Stream.take 1 (Stream.from_pubsub hub))
",
        )
        .expect("lowers");
        assert_eq!(
            select_modules(once(&module), EffectBridge::Available),
            EffectBridge::AvailableWithStream
        );
    }
}
