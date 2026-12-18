package flickrt

import "sync"

// Node-backed service registration shared by `Stdio.node`, `FileSystem.node`,
// and native byte streams (`StreamStdin`) without coupling `stdio.go` to
// `stream_io.go` or `filesystem.go`.

var (
	platformErrorTag = Tag("PlatformError.PlatformError.PlatformError")
	systemReasonTag  = Tag("PlatformError.Reason.System")
	nodesMu          sync.Mutex
	nodes            = map[*Record]bool{} // the services `Stdio.node` and `FileSystem.node` made
)

// markNode records a service of `Stdio.node` or `FileSystem.node`.
func markNode(impl Value) Value {
	nodesMu.Lock()
	nodes[impl.(*Record)] = true
	nodesMu.Unlock()
	return impl
}

// requireNode fails with NotFound, as the js platform does, when the
// service of `key` is not node's and so has no native streams.
func requireNode(fb *Fiber, key, module, method, path string) {
	impl, ok := fb.env.get(key)
	rec, isRec := impl.(*Record)
	nodesMu.Lock()
	native := ok && isRec && nodes[rec]
	nodesMu.Unlock()
	if !native {
		Fail(NewData(platformErrorTag, NewData(systemReasonTag, Rec(
			"tag", Nullary(Tag("PlatformError.SystemErrorTag.NotFound")), "module_", module, "method", method,
			"description", Some("the implementation of the service has no native streams"),
			"syscall", None, "pathOrDescriptor", Some(path)))))
	}
}
