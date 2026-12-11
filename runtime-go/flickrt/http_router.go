package flickrt

import "strings"

// Http.Router, routing as find-my-way does: a request goes to the route
// whose pattern matches its path, a static segment before a parameter
// before a wildcard, segment by segment, the first route of equal ones; a
// route under a prefix sees the URL without it.

var (
	routeContextKey = "Http.Router.RouteContext"
	routeMissingTag = Tag("Http.ServerError.ServerErrorReason.RouteNotFound")
)

const (
	segStatic = iota
	segConstrained
	segParam
	segWildcard
)

type segment struct {
	kind    int
	text    string
	nameVal Value
	pattern *routePattern
}

var wildcardNameVal Value = "*"

// A route: its method ("" for every one), its path, the prefix it was put
// under, and the segments of its pattern without the wildcard.
type route struct {
	method    string
	path      string
	prefix    string
	hasPrefix bool
	segs      []segment
	wildcard  bool
	handler   Value
}

func newRoute(method, path, prefix string, hasPrefix bool, handler Value) *route {
	rt := &route{method: method, path: path, prefix: prefix, hasPrefix: hasPrefix, handler: handler}
	pattern := path
	if pattern == "*" {
		pattern = "/*"
	}
	if strings.HasSuffix(pattern, "/*") {
		rt.wildcard, pattern = true, pattern[:len(pattern)-2]
	}
	parts := patternSegments(strings.TrimPrefix(pattern, "/"))
	for i, p := range parts {
		if p == "" && i < len(parts)-1 {
			continue
		}
		rt.segs = append(rt.segs, routeSegment(p))
	}
	if rt.wildcard && len(rt.segs) == 1 && rt.segs[0].kind == segStatic && rt.segs[0].text == "" {
		rt.segs = nil
	}
	return rt
}

func HttpRoute(method, path, handler Value) Value {
	m := ""
	if d, ok := some(method); ok {
		m = methodName(d)
	}
	return newRoute(m, path.(string), "", false, handler)
}

func removeTrailingSlash(path string) string { return strings.TrimSuffix(path, "/") }

// prefixPath is the path under the prefix.
func prefixPath(path, prefix string) string {
	prefix = removeTrailingSlash(prefix)
	switch path {
	case "*":
		return prefix + "/*"
	case "/":
		return prefix
	}
	return prefix + path
}

func PrefixPath(prefix, path Value) Value { return prefixPath(path.(string), prefix.(string)) }

func PrefixRoute(prefix, r Value) Value {
	rt, p := r.(*route), prefix.(string)
	under := removeTrailingSlash(p)
	if rt.hasPrefix {
		under = prefixPath(rt.prefix, p)
	}
	return newRoute(rt.method, prefixPath(rt.path, p), under, true, rt.handler)
}

func collapseSlashes(path string) string {
	for strings.Contains(path, "//") {
		path = strings.ReplaceAll(path, "//", "/")
	}
	return path
}

// routerConfig is find-my-way's options, by default: trailing and
// duplicate slashes ignored, case ignored, parameters of 100 characters.
type routerConfig struct {
	trailing, duplicates, caseSensitive bool
	maxParam                            int32
}

func configFlag(o RecordView, name string, otherwise bool) bool {
	if b, ok := some(o.Get(name)); ok {
		return b.(bool)
	}
	return otherwise
}

func configOf(v Value) routerConfig {
	o := AsRecord(v)
	c := routerConfig{
		trailing:      configFlag(o, "ignoreTrailingSlash", true),
		duplicates:    configFlag(o, "ignoreDuplicateSlashes", true),
		caseSensitive: configFlag(o, "caseSensitive", false),
		maxParam:      100,
	}
	if n, ok := some(o.Get("maxParamLength")); ok {
		c.maxParam = n.(int32)
	}
	return c
}

// appendPathSegments appends the normalized path segments of a request URL
// onto `dst` (typically a stack array) without allocating a slice via Split.
func (c routerConfig) appendPathSegments(dst []string, url string) []string {
	if !strings.HasPrefix(url, "/") {
		url = removeHost(url)
	}
	for i := 0; i < len(url); i++ {
		if b := url[i]; b == '?' || b == ';' || b == '#' {
			url = url[:i]
			break
		}
	}
	if len(url) <= 1 {
		return append(dst, "")
	}
	if c.duplicates {
		i := 0
		for i < len(url) && url[i] == '/' {
			i++
		}
		if i == len(url) {
			return append(dst, "")
		}
		for i < len(url) {
			start := i
			for i < len(url) && url[i] != '/' {
				i++
			}
			dst = append(dst, url[start:i])
			if i == len(url) {
				break
			}
			for i < len(url) && url[i] == '/' {
				i++
			}
			if i == len(url) {
				if !c.trailing {
					dst = append(dst, "")
				}
				break
			}
		}
		return dst
	}
	if c.trailing && url[len(url)-1] == '/' {
		url = url[:len(url)-1]
	}
	s := url[1:]
	for {
		i := strings.IndexByte(s, '/')
		if i < 0 {
			return append(dst, s)
		}
		dst = append(dst, s[:i])
		s = s[i+1:]
	}
}

// pathSegments are the segments of the path of a request URL, as
// find-my-way normalizes it.
func (c routerConfig) pathSegments(url string) []string {
	return c.appendPathSegments(nil, url)
}

// decoded is a segment percent-decoded, or as it is if it cannot be.
func decoded(s string) string {
	if strings.IndexByte(s, '%') < 0 {
		return s
	}
	if d, ok := decodeURIComponent(s); ok {
		return d
	}
	return s
}

// match checks the constraints and extracts parameters in the same pass.
func (rt *route) match(c routerConfig, method string, path []string, params []routeParam) ([]routeParam, bool) {
	if rt.method != "" && rt.method != method {
		return nil, false
	}
	segs := rt.segs
	if c.trailing && len(segs) > 1 && segs[len(segs)-1].text == "" && segs[len(segs)-1].kind == segStatic {
		segs = segs[:len(segs)-1]
	}
	if len(path) < len(segs) || len(path) > len(segs) && !rt.wildcard {
		return nil, false
	}
	for i, s := range segs {
		p := path[i]
		switch s.kind {
		case segParam:
			if p == "" {
				return nil, false
			}
			v := decoded(p)
			if int32(len(v)) > c.maxParam && stringLength(v) > c.maxParam {
				return nil, false
			}
			params = append(params, routeParam{s.nameVal, s.text, v})
		case segConstrained:
			v := decoded(p)
			var ok bool
			params, ok = s.pattern.match(c, v, params)
			if !ok {
				return nil, false
			}
		default:
			if !c.same(s.text, p) {
				if strings.IndexByte(p, '%') < 0 || !c.same(s.text, decoded(p)) {
					return nil, false
				}
			}
		}
	}
	if rt.wildcard && len(path) > len(segs) {
		params = append(params, routeParam{wildcardNameVal, "*", decoded(strings.Join(path[len(segs):], "/"))})
	}
	return params, true
}

func (c routerConfig) same(a, b string) bool {
	if a == b {
		return true
	}
	if c.caseSensitive {
		return false
	}
	return strings.EqualFold(a, b)
}

// before is whether `rt` takes the path before `other`, both matching it:
// at the first segment of another kind, the static or parametric one.
func (rt *route) before(other *route, c routerConfig, routes []Value, method string) bool {
	for i := 0; ; i++ {
		a, b := rt.kindAt(i), other.kindAt(i)
		if a != b || a == segWildcard || a < segStatic {
			return a < b
		}
		if a == segConstrained {
			left, right := rt.segs[i].pattern, other.segs[i].pattern
			if len(left.prefix) != len(right.prefix) {
				return len(left.prefix) > len(right.prefix)
			}
			if left.constrained != right.constrained {
				return left.constrained
			}
			if left.suffix != right.suffix {
				if left.suffix != "" && (right.suffix == "" || strings.HasSuffix(left.suffix, right.suffix)) {
					return true
				}
				if right.suffix != "" && (left.suffix == "" || strings.HasSuffix(right.suffix, left.suffix)) {
					return false
				}
			}
			if !left.sameMatcher(right) {
				// Distinct equal-priority parameter nodes keep creation order,
				// even when their first registered route does not match.
				for _, value := range routes {
					registered := value.(*route)
					if registered.method != "" && registered.method != method {
						continue
					}
					if registered.sharesNodes(c, rt, i) {
						return true
					}
					if registered.sharesNodes(c, other, i) {
						return false
					}
				}
			}
		}
	}
}

func (rt *route) kindAt(i int) int {
	if i < len(rt.segs) {
		return rt.segs[i].kind
	}
	if rt.wildcard {
		return segWildcard
	}
	return segStatic - 1
}
func (rt *route) sharesNodes(c routerConfig, other *route, through int) bool {
	if len(rt.segs) <= through {
		return false
	}
	for i := range through + 1 {
		left, right := rt.segs[i], other.segs[i]
		if left.kind != right.kind {
			return false
		}
		if left.kind == segStatic && !c.same(left.text, right.text) {
			return false
		}
		if left.kind == segConstrained && (!c.same(left.pattern.prefix, right.pattern.prefix) || !left.pattern.sameMatcher(right.pattern)) {
			return false
		}
	}
	return true
}

var (
	routeContextKeys      = []string{"params"}
	emptyRouteParams      = []Value{}
	routeContextParamsEff = Value(Eff(func(fb *Fiber) Value {
		impl, ok := fb.env.get(routeContextKey)
		if !ok {
			panic(Defect{"Service not found: " + routeContextKey})
		}
		if rc, ok := impl.(*routeContext); ok {
			return rc.values
		}
		return Run(fb, Apply(fb, AsRecord(impl).Get("params"), Unit))
	}))
	routeContextParamsFn = Value(Fn(func(*Fiber, Value) Value {
		return routeContextParamsEff
	}))
	emptyRouteContext = &routeContext{values: emptyRouteParams}
)

// routeContext implements RecordView for Http.Router.RouteContext without
// allocating a *Record, closure, or pair slices per matched request.
type routeContext struct {
	fiber  Fiber
	env    env
	values []Value
	valBuf [3]Value // single-param [outer, key, value] backing slab
}

func (rc *routeContext) Get(k string) Value {
	if k == "params" {
		return routeContextParamsFn
	}
	panic(Defect{"record has no `" + k + "`"})
}

func (rc *routeContext) Lookup(k string) (Value, bool) {
	if k == "params" {
		return routeContextParamsFn, true
	}
	return nil, false
}

func (rc *routeContext) Keys() []string { return routeContextKeys }
func (rc *routeContext) Len() int       { return 1 }
func (rc *routeContext) At(i int) Value {
	if i == 0 {
		return routeContextParamsFn
	}
	panic(Defect{"record index out of range"})
}

// routeFrame pairs a derived Fiber and env node in one small allocation for
// 0-parameter routes that share emptyRouteContext.
type routeFrame struct {
	fiber Fiber
	env   env
}

func findRaw(c routerConfig, routes []Value, method string, path []string, scratch, selected []routeParam) (*route, []routeParam) {
	var best *route
	for _, r := range routes {
		rt := r.(*route)
		if best != nil && !rt.before(best, c, routes, method) {
			continue
		}
		if values, ok := rt.match(c, method, path, scratch[:0]); ok {
			best, selected, scratch = rt, values, selected[:0]
		}
	}
	return best, selected
}

func find(c routerConfig, routes []Value, method string, path []string) (*route, []Value) {
	var first, second [8]routeParam
	best, selected := findRaw(c, routes, method, path, first[:0], second[:0])
	params := make([]Value, len(selected))
	for i, p := range selected {
		params[i] = []Value{p.name, p.value}
	}
	return best, params
}

// HttpRouter handles a request by its routes, a `HEAD` by the `GET` route
// when it has none of its own; a route's handler gets the parameters as
// the service RouteContext.
func HttpRouter(fb *Fiber, config, routes, request Value) Value {
	q, c := requestOf(request), configOf(config)
	var segBuf [16]string
	path := c.appendPathSegments(segBuf[:0], q.url)
	routeList := List(routes)
	var first, second [8]routeParam
	best, selected := findRaw(c, routeList, q.method, path, first[:0], second[:0])
	if best == nil && q.method == "HEAD" {
		best, selected = findRaw(c, routeList, "GET", path, first[:0], second[:0])
	}
	if best == nil {
		return Fail(NewData(serverErrorTag, NewData(routeMissingTag, q.details(fb, None))))
	}
	if best.hasPrefix {
		q = q.modified()
		q.url = sliceUrl(q.url, prefixSegments(best.prefix, c.duplicates), c.duplicates)
	}
	if len(selected) == 0 {
		frame := &routeFrame{
			fiber: *fb,
			env:   env{key: routeContextKey, v: emptyRouteContext, next: fb.env},
		}
		frame.fiber.env = &frame.env
		return Run(&frame.fiber, Apply(&frame.fiber, best.handler, q))
	}
	rc := &routeContext{fiber: *fb}
	if len(selected) == 1 {
		rc.valBuf[1] = selected[0].name
		rc.valBuf[2] = selected[0].value
		rc.valBuf[0] = rc.valBuf[1:3:3]
		rc.values = rc.valBuf[:1:1]
	} else {
		n := len(selected)
		slab := make([]Value, n*3)
		for i, p := range selected {
			pair := slab[n+2*i : n+2*i+2 : n+2*i+2]
			pair[0] = p.name
			pair[1] = p.value
			slab[i] = pair
		}
		rc.values = slab[:n:n]
	}
	rc.env = env{key: routeContextKey, v: rc, next: fb.env}
	rc.fiber.env = &rc.env
	return Run(&rc.fiber, Apply(&rc.fiber, best.handler, q))
}

// prefixSegments is how many segments of a URL the prefix takes.
func prefixSegments(prefix string, duplicates bool) int {
	n := 0
	for i := 0; i < len(prefix); i++ {
		if prefix[i] == '/' && (!duplicates || i == 0 || prefix[i-1] != '/') {
			n++
		}
	}
	return n
}

// sliceUrl is the URL without its first `n` segments.
func sliceUrl(url string, n int, duplicates bool) string {
	i := 0
	for ; n > 0; n-- {
		if duplicates {
			for i < len(url) && url[i] == '/' {
				i++
			}
		} else if i < len(url) && url[i] == '/' {
			i++
		}
		for i < len(url) && !strings.ContainsRune("/?;#", rune(url[i])) {
			i++
		}
	}
	if i < len(url) {
		return url[i:]
	}
	return "/"
}

func routeParams(fb *Fiber) []Value {
	impl, ok := fb.env.get(routeContextKey)
	if !ok {
		panic(Defect{"Service not found: " + routeContextKey})
	}
	if rc, ok := impl.(*routeContext); ok {
		return rc.values
	}
	return List(Run(fb, Apply(fb, AsRecord(impl).Get("params"), Unit)))
}

func RouterParamsUnknown(pairs Value) Value {
	ps := List(pairs)
	out := newRecord(len(ps))
	for _, p := range ps {
		k, v := pairOf(p)
		out.put(k, v)
	}
	return out
}

// RouterSchemaParams decodes the parameters of the query and of the path,
// the path's over the query's.
func RouterSchemaParams(fb *Fiber, c, request Value) Value {
	in := paramsRecord(searchParamsOf(requestOf(request).url))
	for _, p := range routeParams(fb) {
		k, v := pairOf(p)
		in.put(k, v)
	}
	return CodecDecode(fb, c, in)
}

// requestInput is what the router's decoders read of a request.
func requestInput(fb *Fiber, r Value, body Value) *Record {
	q := requestOf(r)
	in := newRecord(7)
	in.put("method", q.method)
	in.put("url", q.url)
	in.put("cookies", q.cookieValues())
	in.put("headers", q.headerRecord())
	in.put("pathParams", RouterParamsUnknown(routeParams(fb)))
	in.put("searchParams", paramsRecord(searchParamsOf(q.url)))
	if body != nil {
		in.put("body", body)
	}
	return in
}

func RouterSchemaNoBody(fb *Fiber, c, request Value) Value {
	return CodecDecode(fb, c, requestInput(fb, request, nil))
}

func RouterSchemaJson(fb *Fiber, c, request Value) Value {
	return CodecDecode(fb, c, requestInput(fb, request, RequestJson(fb, request)))
}
