//! Byte-for-byte JSON Schema 2020-12 and `OpenAPI` 3.1 parity regression tests
//! across JS RT, JS Effect, and Go for codec block optionality policies
//! (`optional_field`, `on_missing`, `option_as_nullish`, `option_as_null`) and
//! `ignore_extra_fields`.

use crate::common::project;
use crate::schema_export::{GO_LIB, LIB, export_bytes};

const BLOCK_POLICIES_CODEC_WIRE: &str = r#"module Lib.Wire exposing (Patch, OpenBody, patch_json, open_body_json)

type alias Patch = {
  id : String
  opt : Option String
  def : String
  nullish : Option String
  nullable : Option String
} deriving Schema

type alias OpenBody = { id : String; note : Option String }
  deriving Schema

patch_json : PureCodec Json Patch
let patch_json = codec Patch.schema {
  id = field "id" String.json
  opt = optional_field "opt" String.json
  def = field "def" String.json |> on_missing (fun () -> "default")
  nullish = field "nullish" (option_as_nullish String.json)
  nullable = field "nullable" (option_as_null String.json)
}

open_body_json : PureCodec Json OpenBody
let open_body_json =
  ignore_extra_fields
    (codec OpenBody.schema {
      id = field "id" String.json
      note = optional_field "note" String.json
    })
"#;

const BLOCK_POLICIES_API_WIRE: &str = r#"module Lib.Wire exposing (Query, Patch, OpenBody, query_json, patch_json, open_body_json, update_item, api)

import HttpApi

type alias Query = { q : String; tag : Option String }
  deriving Schema

type alias Patch = {
  id : String
  opt : Option String
  def : String
  nullish : Option String
  nullable : Option String
} deriving Schema

type alias OpenBody = { id : String; note : Option String }
  deriving Schema

query_json : PureCodec Json Query
let query_json = codec Query.schema {
  q = field "q" String.json
  tag = optional_field "tag" String.json
}

patch_json : PureCodec Json Patch
let patch_json = codec Patch.schema {
  id = field "id" String.json
  opt = optional_field "opt" String.json
  def = field "def" String.json |> on_missing (fun () -> "default")
  nullish = field "nullish" (option_as_nullish String.json)
  nullable = field "nullable" (option_as_null String.json)
}

open_body_json : PureCodec Json OpenBody
let open_body_json =
  ignore_extra_fields
    (codec OpenBody.schema {
      id = field "id" String.json
      note = optional_field "note" String.json
    })

update_item : HttpApi.Endpoint "update_item" (HttpApi.Request Unit Query Unit Patch ->{r;} OpenBody)
let update_item =
  HttpApi.endpoint HttpApi.Post "/items" (Record.label : Record.Label "update_item")
    |> HttpApi.with_query query_json
    |> HttpApi.with_payload patch_json
    |> HttpApi.with_success 200 open_body_json

api : HttpApi.Api r { items : { update_item : HttpApi.Request Unit Query Unit Patch ->{r;} OpenBody } }
let api =
  HttpApi.api "Items"
    |> HttpApi.add_group (HttpApi.group (Record.label : Record.Label "items") |> HttpApi.add update_item)
"#;

fn assert_block_policy_openapi_shape(openapi_bytes: &[u8]) {
    let doc: serde_json::Value = serde_json::from_slice(openapi_bytes).expect("valid OpenAPI JSON");
    let post = &doc["paths"]["/items"]["post"];
    let params = post["parameters"].as_array().expect("parameters array");
    let param_required = |name: &str| {
        params
            .iter()
            .find(|p| p["name"] == name)
            .and_then(|p| p["required"].as_bool())
    };
    assert_eq!(param_required("q"), Some(true), "{doc}");
    assert_eq!(param_required("tag"), Some(false), "{doc}");

    let payload_schema = &post["requestBody"]["content"]["application/json"]["schema"];
    assert_eq!(
        payload_schema["required"],
        serde_json::json!(["id", "nullable"]),
        "optional_field, on_missing, and option_as_nullish must not be required:\n{payload_schema}"
    );
    assert_eq!(
        payload_schema["additionalProperties"],
        serde_json::json!(false),
        "closed block must emit additionalProperties: false:\n{payload_schema}"
    );

    let success_schema = &post["responses"]["200"]["content"]["application/json"]["schema"];
    assert_eq!(
        success_schema["required"],
        serde_json::json!(["id"]),
        "open block optional_field must not be required:\n{success_schema}"
    );
    assert!(
        success_schema.get("additionalProperties").is_none(),
        "ignore_extra_fields must omit additionalProperties:\n{success_schema}"
    );
}

#[test]
#[ignore = "needs Go and Node"]
fn openapi_export_parity_for_block_optional_policies() {
    let effect_lib = format!("{LIB}\n[target.js]\nruntime = \"effect\"\n");

    // 1. JSON Schema 2020-12 parity across JS RT, JS Effect, and Go for closed
    // optional policies (`optional_field`, `on_missing`, `option_as_nullish`,
    // `option_as_null`) and `ignore_extra_fields`.
    let rt_codec_dir = project(
        "schema_export_block_policies_codec_rt",
        &[
            ("flick.toml", LIB),
            ("src/Lib/Wire.fl", BLOCK_POLICIES_CODEC_WIRE),
        ],
    );
    let effect_codec_dir = project(
        "schema_export_block_policies_codec_effect",
        &[
            ("flick.toml", &effect_lib),
            ("src/Lib/Wire.fl", BLOCK_POLICIES_CODEC_WIRE),
        ],
    );
    let go_codec_dir = project(
        "schema_export_block_policies_codec_go",
        &[
            ("flick.toml", GO_LIB),
            ("src/Lib/Wire.fl", BLOCK_POLICIES_CODEC_WIRE),
        ],
    );

    for (symbol, file) in [
        ("Lib.Wire.patch_json", "patch.json"),
        ("Lib.Wire.open_body_json", "open.json"),
    ] {
        let args = [
            "schema",
            "export",
            symbol,
            "--target",
            "json-schema-2020-12",
            "--out",
            file,
        ];
        let rt_bytes = export_bytes(&rt_codec_dir, &args, file, false);
        let effect_bytes = export_bytes(&effect_codec_dir, &args, file, false);
        let go_bytes = export_bytes(&go_codec_dir, &args, file, true);
        assert_eq!(rt_bytes, effect_bytes, "JS RT vs JS Effect {symbol}");
        assert_eq!(rt_bytes, go_bytes, "JS RT vs Go {symbol}");
    }

    // 2. OpenAPI 3.1 parity between JS Effect and Go, with independent checks
    // on required parameters, required request fields, and open response schema.
    let effect_api_dir = project(
        "schema_export_block_policies_api_effect",
        &[
            ("flick.toml", &effect_lib),
            ("src/Lib/Wire.fl", BLOCK_POLICIES_API_WIRE),
        ],
    );
    let go_api_dir = project(
        "schema_export_block_policies_api_go",
        &[
            ("flick.toml", GO_LIB),
            ("src/Lib/Wire.fl", BLOCK_POLICIES_API_WIRE),
        ],
    );
    let api_args = [
        "schema",
        "export",
        "Lib.Wire.api",
        "--target",
        "openapi-3.1",
        "--out",
        "openapi.json",
    ];
    let effect_api = export_bytes(&effect_api_dir, &api_args, "openapi.json", false);
    let go_api = export_bytes(&go_api_dir, &api_args, "openapi.json", true);

    assert_block_policy_openapi_shape(&go_api);
    assert_eq!(
        effect_api, go_api,
        "JS Effect vs Go openapi-3.1 block optionality parity"
    );
}
