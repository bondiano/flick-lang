package main

import (
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"reflect"
	"strconv"
	"strings"

	"flick.app/flickrt"
)

type replPrintLimits struct {
	MaxDepth        int `json:"max_depth"`
	MaxListItems    int `json:"max_list_items"`
	MaxRecordFields int `json:"max_record_fields"`
}

type replValueShape struct {
	Kind   string            `json:"kind"`
	Name   string            `json:"name,omitempty"`
	Elem   *replValueShape   `json:"elem,omitempty"`
	Inner  *replValueShape   `json:"inner,omitempty"`
	Items  []*replValueShape `json:"items,omitempty"`
	Fields [][]any           `json:"fields,omitempty"`
}

type replTypeDescriptor struct {
	Display      string          `json:"display"`
	OpaqueName   string          `json:"opaque_name,omitempty"`
	IsFunction   bool            `json:"is_function,omitempty"`
	ErrorDisplay string          `json:"error_display,omitempty"`
	Shape        *replValueShape `json:"shape,omitempty"`
}

type replEvalRequest struct {
	PhraseID     uint32              `json:"phrase_id"`
	Module       string              `json:"module"`
	Entry        string              `json:"entry,omitempty"`
	IsTask       bool                `json:"is_task,omitempty"`
	ShowEntry    string              `json:"show_entry,omitempty"`
	ExpectedType *replTypeDescriptor `json:"expected_type,omitempty"`
	Limits       *replPrintLimits    `json:"limits,omitempty"`
	Action       string              `json:"action,omitempty"`
}

func loadReplRequest() replEvalRequest {
	req := replEvalRequest{
		Limits: &replPrintLimits{
			MaxDepth:        16,
			MaxListItems:    100,
			MaxRecordFields: 64,
		},
	}
	path := os.Getenv("FLICK_REPL_REQUEST_FILE")
	if path == "" {
		return req
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return req
	}
	_ = json.Unmarshal(data, &req)
	if req.Limits == nil {
		req.Limits = &replPrintLimits{
			MaxDepth:        16,
			MaxListItems:    100,
			MaxRecordFields: 64,
		}
	}
	return req
}

func writeReplPayload(payload map[string]any) {
	path := os.Getenv("FLICK_REPL_RESULT_FILE")
	if path == "" {
		return
	}
	data, err := json.Marshal(payload)
	if err != nil {
		return
	}
	_ = os.WriteFile(path, data, 0o600)
}

func replRunEntry(
	isDecl bool,
	fn func(*flickrt.Fiber) flickrt.Value,
	showFn func(*flickrt.Fiber, flickrt.Value) flickrt.Value,
) {
	req := loadReplRequest()
	outcome := flickrt.RunRepl(func(fb *flickrt.Fiber) flickrt.Value {
		val := fn(fb)
		if !isDecl && showFn != nil {
			shown := showFn(fb, val)
			return replShownSentinel{text: fmt.Sprint(shown)}
		}
		return val
	})
	switch outcome.Kind {
	case "interrupted":
		writeReplPayload(map[string]any{
			"op":        "interrupted",
			"finalized": outcome.Finalized,
		})
	case "typed_error":
		rendered := outcome.ErrorText
		if outcome.ErrorValue != nil {
			rendered = renderWireCompact(encodeReplWireValue(outcome.ErrorValue, nil, req.Limits))
		}
		out := map[string]any{
			"status":   "typed_error",
			"rendered": rendered,
		}
		if req.ExpectedType != nil && req.ExpectedType.ErrorDisplay != "" {
			out["error_type"] = req.ExpectedType.ErrorDisplay
		}
		writeReplPayload(map[string]any{"op": "result", "outcome": out})
	case "unhandled_effect":
		writeReplPayload(map[string]any{
			"op": "result",
			"outcome": map[string]any{
				"status": "unhandled_effect",
				"effect": outcome.Effect,
				"op":     outcome.Op,
			},
		})
	case "fault":
		writeReplPayload(map[string]any{
			"op": "result",
			"outcome": map[string]any{
				"status":  "fault",
				"message": outcome.Message,
			},
		})
	default:
		if isDecl {
			writeReplPayload(map[string]any{
				"op":      "result",
				"outcome": map[string]any{"status": "declaration"},
			})
			return
		}
		if s, ok := outcome.Value.(replShownSentinel); ok {
			writeReplPayload(map[string]any{
				"op": "result",
				"outcome": map[string]any{
					"status": "value",
					"value":  map[string]any{"kind": "shown", "text": s.text},
				},
			})
			return
		}
		wire := encodeReplWireValue(outcome.Value, req.ExpectedType, req.Limits)
		writeReplPayload(map[string]any{
			"op": "result",
			"outcome": map[string]any{
				"status": "value",
				"value":  wire,
			},
		})
	}
}

type replShownSentinel struct{ text string }

func encodeReplWireValue(
	v flickrt.Value,
	desc *replTypeDescriptor,
	limits *replPrintLimits,
) map[string]any {
	if desc != nil && desc.OpaqueName != "" {
		return map[string]any{"kind": "opaque", "type_name": desc.OpaqueName}
	}
	var shape *replValueShape
	display := ""
	if desc != nil {
		shape = desc.Shape
		display = desc.Display
	}
	seen := map[uintptr]bool{}
	return encodeReplInner(v, shape, display, limits, 0, seen)
}

func isTupleDisplay(display string) bool {
	return strings.HasPrefix(display, "(") && strings.Contains(display, ",")
}

func fieldShapeMap(shape *replValueShape) map[string]*replValueShape {
	if shape == nil || shape.Kind != "record" || len(shape.Fields) == 0 {
		return nil
	}
	out := make(map[string]*replValueShape, len(shape.Fields))
	for _, pair := range shape.Fields {
		if len(pair) < 2 {
			continue
		}
		name, ok := pair[0].(string)
		if !ok {
			continue
		}
		raw, err := json.Marshal(pair[1])
		if err != nil {
			continue
		}
		var sub replValueShape
		if json.Unmarshal(raw, &sub) == nil {
			out[name] = &sub
		}
	}
	return out
}

func encodeReplInner(
	v flickrt.Value,
	shape *replValueShape,
	display string,
	limits *replPrintLimits,
	depth int,
	seen map[uintptr]bool,
) map[string]any {
	if shape != nil && shape.Kind == "opaque" {
		return map[string]any{"kind": "opaque", "type_name": shape.Name}
	}
	if depth > limits.MaxDepth {
		return map[string]any{"kind": "ellipsis"}
	}
	if v == nil {
		return map[string]any{"kind": "unit"}
	}
	switch x := v.(type) {
	case flickrt.UnitType:
		return map[string]any{"kind": "unit"}
	case bool:
		return map[string]any{"kind": "bool", "value": x}
	case int8:
		return map[string]any{"kind": "number", "text": strconv.FormatInt(int64(x), 10)}
	case int16:
		return map[string]any{"kind": "number", "text": strconv.FormatInt(int64(x), 10)}
	case int32:
		return map[string]any{"kind": "number", "text": strconv.Itoa(int(x))}
	case int64:
		return map[string]any{"kind": "number", "text": strconv.FormatInt(x, 10)}
	case uint8:
		return map[string]any{"kind": "number", "text": strconv.FormatUint(uint64(x), 10)}
	case uint16:
		return map[string]any{"kind": "number", "text": strconv.FormatUint(uint64(x), 10)}
	case uint32:
		return map[string]any{"kind": "number", "text": strconv.FormatUint(uint64(x), 10)}
	case uint64:
		return map[string]any{"kind": "number", "text": strconv.FormatUint(x, 10)}
	case float32:
		return map[string]any{"kind": "number", "text": flickrt.ShowNumber(float64(x))}
	case float64:
		return map[string]any{"kind": "number", "text": flickrt.ShowNumber(x)}
	case *big.Int:
		text := x.String()
		if shape == nil || (shape.Kind != "int64" && shape.Kind != "uint64") {
			if display != "Int64" && display != "UInt64" {
				text += "n"
			}
		}
		return map[string]any{"kind": "number", "text": text}
	case string:
		return map[string]any{"kind": "string", "value": x}
	case flickrt.Eff:
		return map[string]any{"kind": "task"}
	case flickrt.Fn, flickrt.Fn2, flickrt.Fn3, flickrt.Poly:
		if shape != nil && shape.Kind == "task" {
			return map[string]any{"kind": "task"}
		}
		return map[string]any{"kind": "function"}
	case *flickrt.Ref:
		ptr := reflect.ValueOf(x).Pointer()
		if seen[ptr] {
			return map[string]any{"kind": "cycle"}
		}
		seen[ptr] = true
		var innerShape *replValueShape
		if shape != nil && shape.Kind == "ref" {
			innerShape = shape.Inner
		}
		inner := encodeReplInner(flickrt.RefGet(x), innerShape, "", limits, depth+1, seen)
		delete(seen, ptr)
		return map[string]any{"kind": "ref", "inner": inner}
	case []flickrt.Value:
		if (shape != nil && shape.Kind == "tuple") || (shape == nil && isTupleDisplay(display)) {
			items := make([]any, len(x))
			for i, elem := range x {
				var es *replValueShape
				if shape != nil && i < len(shape.Items) {
					es = shape.Items[i]
				}
				items[i] = encodeReplInner(elem, es, "", limits, depth+1, seen)
			}
			return map[string]any{"kind": "tuple", "items": items}
		}
		take := len(x)
		if take > limits.MaxListItems {
			take = limits.MaxListItems
		}
		var es *replValueShape
		if shape != nil && shape.Kind == "list" {
			es = shape.Elem
		}
		items := make([]any, take)
		for i := 0; i < take; i++ {
			items[i] = encodeReplInner(x[i], es, "", limits, depth+1, seen)
		}
		return map[string]any{
			"kind":      "list",
			"items":     items,
			"truncated": len(x) - take,
		}
	case flickrt.Constructed:
		rv := reflect.ValueOf(x)
		var ptr uintptr
		if rv.Kind() == reflect.Pointer {
			ptr = rv.Pointer()
			if seen[ptr] {
				return map[string]any{"kind": "cycle"}
			}
			seen[ptr] = true
			defer delete(seen, ptr)
		}
		rawTag := x.TagName()
		name := flickrt.ConstructorName(rawTag)
		switch rawTag {
		case "Success":
			name = "Ok"
		case "Failure":
			name = "Err"
		}
		rawFields := x.Fields()
		fields := make([]any, len(rawFields))
		for i, f := range rawFields {
			fields[i] = encodeReplInner(f, nil, "", limits, depth+1, seen)
		}
		return map[string]any{
			"kind":   "constructor",
			"name":   name,
			"fields": fields,
		}
	case flickrt.RecordView:
		rv := reflect.ValueOf(x)
		var ptr uintptr
		if rv.Kind() == reflect.Pointer {
			ptr = rv.Pointer()
			if seen[ptr] {
				return map[string]any{"kind": "cycle"}
			}
			seen[ptr] = true
			defer delete(seen, ptr)
		}
		fShapes := fieldShapeMap(shape)
		keys := x.Keys()
		take := len(keys)
		if take > limits.MaxRecordFields {
			take = limits.MaxRecordFields
		}
		fields := make([]any, take)
		for i := 0; i < take; i++ {
			k := keys[i]
			var fs *replValueShape
			if fShapes != nil {
				fs = fShapes[k]
			}
			fields[i] = []any{k, encodeReplInner(x.At(i), fs, "", limits, depth+1, seen)}
		}
		return map[string]any{
			"kind":      "record",
			"fields":    fields,
			"truncated": len(keys) - take,
		}
	}
	rv := reflect.ValueOf(v)
	if rv.Kind() == reflect.Func {
		if shape != nil && shape.Kind == "task" {
			return map[string]any{"kind": "task"}
		}
		return map[string]any{"kind": "function"}
	}
	typeName := display
	if typeName == "" {
		typeName = fmt.Sprintf("%T", v)
	}
	return map[string]any{"kind": "opaque", "type_name": typeName}
}

func renderWireCompact(v map[string]any) string {
	kind, _ := v["kind"].(string)
	switch kind {
	case "unit":
		return "()"
	case "bool":
		if b, _ := v["value"].(bool); b {
			return "true"
		}
		return "false"
	case "number":
		s, _ := v["text"].(string)
		return s
	case "string":
		s, _ := v["value"].(string)
		return strconv.Quote(s)
	case "shown":
		s, _ := v["text"].(string)
		return s
	case "function":
		return "<function>"
	case "task":
		return "<task>"
	case "cycle":
		return "<cycle>"
	case "ellipsis":
		return "..."
	case "opaque":
		name, _ := v["type_name"].(string)
		return "<" + name + ">"
	case "ref":
		if inner, ok := v["inner"].(map[string]any); ok {
			return "ref " + renderWireCompact(inner)
		}
		return "ref ()"
	case "tuple":
		items, _ := v["items"].([]any)
		parts := make([]string, len(items))
		for i, it := range items {
			if m, ok := it.(map[string]any); ok {
				parts[i] = renderWireCompact(m)
			}
		}
		return "(" + strings.Join(parts, ", ") + ")"
	case "list":
		items, _ := v["items"].([]any)
		parts := make([]string, len(items))
		for i, it := range items {
			if m, ok := it.(map[string]any); ok {
				parts[i] = renderWireCompact(m)
			}
		}
		return "[" + strings.Join(parts, ", ") + "]"
	case "record":
		fields, _ := v["fields"].([]any)
		parts := make([]string, 0, len(fields))
		for _, f := range fields {
			pair, ok := f.([]any)
			if !ok || len(pair) < 2 {
				continue
			}
			k, _ := pair[0].(string)
			if m, ok := pair[1].(map[string]any); ok {
				parts = append(parts, k+" = "+renderWireCompact(m))
			}
		}
		return "{ " + strings.Join(parts, "; ") + " }"
	case "constructor":
		name, _ := v["name"].(string)
		fields, _ := v["fields"].([]any)
		if len(fields) == 0 {
			return name
		}
		parts := make([]string, len(fields))
		for i, f := range fields {
			m, _ := f.(map[string]any)
			s := renderWireCompact(m)
			fk, _ := m["kind"].(string)
			if fk == "constructor" {
				if sub, _ := m["fields"].([]any); len(sub) > 0 {
					s = "(" + s + ")"
				}
			}
			parts[i] = s
		}
		return name + " " + strings.Join(parts, " ")
	default:
		return "<unknown>"
	}
}
