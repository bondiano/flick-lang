package flickrt

import (
	"encoding/json"
	"reflect"
	"testing"
)

// A codec block's JSON Schema lists only mandatory keys in `required`:
// `optional_field`, `on_missing` / `on_missing_effect`, and `option_as_nullish`
// are omitted from `required`, while `option_as_null` stays required.
// `ignore_extra_fields` omits `additionalProperties: false`.
func TestBlockJsonSchemaRequiredAndOpenness(t *testing.T) {
	def := Fn(func(_ *Fiber, _ Value) Value { return "fallback" })
	closed := CodecBlock("Patch", []Value{
		"req", DslField("req", CodecString),
		"opt", DslOptionalField("opt", CodecString),
		"def", DslOnMissing(def, DslField("def", CodecString)),
		"defEff", DslOnMissingEffect(def, DslField("def_eff", CodecString)),
		"nullish", DslField("nullish", CodecOptionNullish(CodecString)),
		"nullable", DslField("nullable", CodecOptionNull(CodecString)),
	})

	raw := CodecJsonSchema("Patch", closed)
	if !isOk(raw) {
		t.Fatalf("closed block export failed: %v", raw)
	}
	var doc map[string]any
	if err := json.Unmarshal([]byte(FromResult(raw).(string)), &doc); err != nil {
		t.Fatalf("invalid JSON: %v", err)
	}
	wantReq := []any{"req", "nullable"}
	if !reflect.DeepEqual(doc["required"], wantReq) {
		t.Fatalf("closed block required = %#v, want %#v", doc["required"], wantReq)
	}
	if doc["additionalProperties"] != false {
		t.Fatalf("closed block additionalProperties = %#v, want false", doc["additionalProperties"])
	}

	// All-optional open block (`ignore_extra_fields`) emits empty `required: []`
	// and omits `additionalProperties`.
	open := CodecIgnoreExtra(CodecBlock("Query", []Value{
		"tag", DslOptionalField("tag", CodecString),
		"limit", DslOptionalField("limit", CodecNumberFromString),
	}))
	rawOpen := CodecJsonSchema("Query", open)
	if !isOk(rawOpen) {
		t.Fatalf("open block export failed: %v", rawOpen)
	}
	var openDoc map[string]any
	if err := json.Unmarshal([]byte(FromResult(rawOpen).(string)), &openDoc); err != nil {
		t.Fatalf("invalid open JSON: %v", err)
	}
	if !reflect.DeepEqual(openDoc["required"], []any{}) {
		t.Fatalf("open block required = %#v, want []", openDoc["required"])
	}
	if _, hasAdditional := openDoc["additionalProperties"]; hasAdditional {
		t.Fatalf("open block should omit additionalProperties, got %#v", openDoc["additionalProperties"])
	}
}

// OpenAPI query and header parameters built from a block codec carry
// `required: false` for optional fields and `required: true` for required ones.
func TestOpenApiParametersRespectBlockOptionality(t *testing.T) {
	query := CodecBlock("ListQuery", []Value{
		"q", DslField("q", CodecString),
		"tag", DslOptionalField("tag", CodecString),
	})
	endpoint := &apiEndpoint{
		name:            "list",
		method:          "GET",
		path:            "/items",
		query:           codecOf(query),
		status:          200,
		successEncoding: encJSON,
		success:         codecOf(CodecString),
	}
	api := &apiDefinition{
		name:   "Items",
		info:   apiInfo{version: "1.0.0"},
		groups: []*apiGroup{{name: "items", endpoints: []*apiEndpoint{endpoint}}},
	}
	raw := HttpApiOpenApi(api)
	if !isOk(raw) {
		t.Fatalf("openapi export failed: %v", raw)
	}
	var doc map[string]any
	if err := json.Unmarshal([]byte(FromResult(raw).(string)), &doc); err != nil {
		t.Fatalf("invalid openapi JSON: %v", err)
	}
	params := doc["paths"].(map[string]any)["/items"].(map[string]any)["get"].(map[string]any)["parameters"].([]any)
	got := map[string]bool{}
	for _, p := range params {
		m := p.(map[string]any)
		got[m["name"].(string)] = m["required"].(bool)
	}
	want := map[string]bool{"q": true, "tag": false}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("query parameter required flags = %#v, want %#v", got, want)
	}
}
