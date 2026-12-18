package flickrt

import "strings"

// LoggerToFile is `Logger.to_file`: the lines of `l` appended to the file,
// which the fiber's FileSystem service opens into the layer's scope,
// a batch at a time. Kept separate from logger.go so programs using logging
// without file sinks do not reach FileSystem helpers.
func LoggerToFile(file, options, path, l Value) Value {
	f := record(file)
	window := defaultLogFileWindow
	if w, ok := some(f.Get("batchWindow")); ok {
		window = dur(w)
	}
	flag := f.Get("flag")
	if !isSome(flag) {
		flag = Some(Nullary(Tag("FileSystem.OpenFlag.AppendRead")))
	}
	open := Rec("flag", flag, "mode", f.Get("mode"), "noFollow", false)
	return loggerLayer(options, func(fb *Fiber, scope *Owner) []Value {
		fs, ok := fb.env.get("FileSystem.FileSystem")
		if !ok {
			panic(Defect{"Service not found: FileSystem.FileSystem"})
		}
		opened := Run(Within(fb, scope), Apply(fb, Apply(fb, AsRecord(fs).Get("open"), open), path))
		return []Value{batched(fb, scope, loggerOf(l), window, func(fb *Fiber, out []Value) {
			lines := make([]string, len(out))
			for i, line := range out {
				lines[i] = line.(string)
			}
			// a failed write is ignored
			catch(func() Value {
				file := fsFileOf(opened)
				file.mu.Lock()
				defer file.mu.Unlock()
				return file.write([]byte(strings.Join(lines, "\n")+"\n"), "writeAll")
			})
		})}
	})
}
