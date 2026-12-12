package flickrt

import (
	"strconv"
	"strings"
)

// Codecs at the edge of the program: input checked to be inert data before
// decoding, and Standard Schema V1 validators for Go callers.

// inertProblem is where `in` meets a value again on the path that leads to
// it, as the JS runtime's check; a value shared by two paths is fine.
// Records and lists are the only values a Go caller can make cyclic.
func inertProblem(in Value) []issue {
	var stack [16]any
	if !hasCycle(in, stack[:0], nil) {
		return nil
	}
	return inertProblemPath(in)
}

func hasCycle(v Value, stack []any, active map[any]bool) bool {
	switch x := v.(type) {
	case *Record:
		for _, a := range stack {
			if a == x {
				return true
			}
		}
		if active != nil && active[x] {
			return true
		}
		if len(stack) < cap(stack) {
			next := append(stack, x)
			for _, val := range x.vals {
				if hasCycle(val, next, active) {
					return true
				}
			}
			return false
		}
		if active == nil {
			active = make(map[any]bool, 16)
		}
		active[x] = true
		for _, val := range x.vals {
			if hasCycle(val, stack, active) {
				delete(active, x)
				return true
			}
		}
		delete(active, x)
		return false
	case RecordView:
		for i := range x.Len() {
			if hasCycle(x.At(i), stack, active) {
				return true
			}
		}
		return false
	case []Value:
		if len(x) == 0 {
			return false
		}
		id := any(&x[0])
		for _, a := range stack {
			if a == id {
				return true
			}
		}
		if active != nil && active[id] {
			return true
		}
		if len(stack) < cap(stack) {
			next := append(stack, id)
			for _, e := range x {
				if hasCycle(e, next, active) {
					return true
				}
			}
			return false
		}
		if active == nil {
			active = make(map[any]bool, 16)
		}
		active[id] = true
		for _, e := range x {
			if hasCycle(e, stack, active) {
				delete(active, id)
				return true
			}
		}
		delete(active, id)
		return false
	}
	return false
}

func inertProblemPath(in Value) []issue {
	active := map[any]bool{}
	var walk func(v Value, path string) []issue
	enter := func(id any, path string, each func() []issue) []issue {
		if active[id] {
			return []issue{{path, "a cycle in the input"}}
		}
		active[id] = true
		defer delete(active, id)
		return each()
	}
	walk = func(v Value, path string) []issue {
		switch x := v.(type) {
		case RecordView:
			if ptr, ok := x.(*Record); ok {
				return enter(ptr, path, func() []issue {
					for i, k := range ptr.keys {
						if p := walk(ptr.vals[i], atPath(path, k)); p != nil {
							return p
						}
					}
					return nil
				})
			}
			for i, k := range x.Keys() {
				if p := walk(x.At(i), atPath(path, k)); p != nil {
					return p
				}
			}
			return nil
		case []Value:
			if len(x) == 0 {
				return nil
			}
			return enter(&x[0], path, func() []issue {
				for i, e := range x {
					if p := walk(e, path+"["+strconv.Itoa(i)+"]"); p != nil {
						return p
					}
				}
				return nil
			})
		}
		return nil
	}
	return walk(in, "")
}

// StandardSchema is `Codec.StandardSchema`: a validator Go code may call
// from any goroutine.
type StandardSchema struct {
	codec codec
	// made is the fiber of where an async validator was made, nil for a
	// synchronous one: its services, and the owner whose closing ends it
	made *Fiber
}

func CodecStandard(c Value) Value { return &StandardSchema{codec: codecOf(c)} }

func CodecStandardAsync(fb *Fiber, c Value) Value { return &StandardSchema{codecOf(c), fb} }

// Validate is `~standard.validate`: `{ value }`, or `{ issues }` each of a
// message and a path of keys.
func (s *StandardSchema) Validate(in Value) Value {
	fb := rootFiber()
	if s.made != nil {
		if o := s.made.owner; o != nil {
			o.mu.Lock()
			open := o.open
			o.mu.Unlock()
			if !open {
				return Rec("issues", []Value{Rec("message", "the scope of this validator has closed")})
			}
		}
		fb.env, fb.owner = s.made.env, s.made.owner
	}
	r, cause := catch(func() Value { return CodecDecodeResult(fb, s.codec, in) })
	if cause != nil {
		return Rec("issues", []Value{Rec("message", "the codec failed")})
	}
	if isOk(r) {
		return Rec("value", value(r))
	}
	var issues []Value
	for _, i := range List(value(r).(*Data).Fields()[0]) {
		path := []Value{}
		if p := record(i).Get("path").(string); p != "(root)" {
			for _, k := range strings.Split(p, ".") {
				path = append(path, k)
			}
		}
		issues = append(issues, Rec("message", record(i).Get("message"), "path", path))
	}
	return Rec("issues", issues)
}
