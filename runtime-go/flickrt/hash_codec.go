package flickrt

// keyCodec carries canonical hash and Value boundary conversions for a
// Go-comparable key type K inside a Witness.
type keyCodec[K comparable] struct {
	hash   func(K) int32
	boxK   func(K) Value
	unboxK func(Value) K
}

func (c *keyCodec[K]) toValue(k K) Value {
	if c.boxK != nil {
		return c.boxK(k)
	}
	return k
}

func (c *keyCodec[K]) fromValue(v Value) (K, bool) {
	if c.unboxK != nil {
		return c.unboxK(v), true
	}
	k, ok := v.(K)
	return k, ok
}

func eqHashComparableWitness[K comparable](hashFn func(K) int32, boxK func(K) Value, unboxK func(Value) K) *Witness {
	kc := &keyCodec[K]{hash: hashFn, boxK: boxK, unboxK: unboxK}
	return &Witness{
		eqFn: func(_ *Fiber, a, b Value) bool {
			ka, okA := kc.fromValue(a)
			kb, okB := kc.fromValue(b)
			return okA && okB && ka == kb
		},
		hashFn: func(_ *Fiber, a Value) int32 {
			ka, _ := kc.fromValue(a)
			return hashFn(ka)
		},
		kind:  witnessComparable,
		codec: kc,
	}
}

// EqHashComparable builds a canonical witness for a Go-comparable key type K.
func EqHashComparable[K comparable](hashFn func(K) int32, boxK func(K) Value, unboxK func(Value) K) Value {
	return eqHashComparableWitness(hashFn, boxK, unboxK)
}

func boxKeyWith[K comparable](k K, boxK func(K) Value) Value {
	if boxK != nil {
		return boxK(k)
	}
	return k
}

func unboxValAny[V any](v Value) (V, bool) {
	if val, ok := v.(V); ok {
		return val, true
	}
	if v == nil {
		var zero V
		if any(zero) == nil {
			return zero, true
		}
	}
	var zero V
	return zero, false
}
