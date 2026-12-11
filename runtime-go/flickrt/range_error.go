package flickrt

// rangeError is a JS RangeError: a binding that catches it, as the JS
// adapter's do, gives its message; uncaught it is a defect.
type rangeError string

func (e rangeError) Error() string { return "RangeError: " + string(e) }

// catchRange is `f()`, or the message of the RangeError it throws.
func catchRange[A any](f func() A) (out A, message string, failed bool) {
	defer func() {
		if r := recover(); r != nil {
			e, ok := r.(rangeError)
			if !ok {
				panic(r)
			}
			message, failed = string(e), true
		}
	}()
	return f(), "", false
}
