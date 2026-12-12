package flickrt

// Typed allocation-free Opt / OptBool / OptRef lookup helpers for HashMap.get
// and HashMap.get_hash: hits never allocate a `*Data` `Some(v)` wrapper.

func optFromLookup[V any](v Value, found bool) Opt[V] {
	if !found {
		return Opt[V]{}
	}
	if v == nil {
		var zero V
		return Opt[V]{Val: zero, Ok: true}
	}
	return Opt[V]{Val: v.(V), Ok: true}
}

func optUnboxFromLookup[V any](v Value, found bool, unbox func(Value) V) Opt[V] {
	if !found {
		return Opt[V]{}
	}
	return Opt[V]{Val: unbox(v), Ok: true}
}

func HashMapGetOpt[V any](fb *Fiber, k, m Value) Opt[V] {
	return optFromLookup[V](hashMapLookup(fb, k, m))
}

func HashMapGetOptUnbox[V any](fb *Fiber, k, m Value, unbox func(Value) V) Opt[V] {
	v, ok := hashMapLookup(fb, k, m)
	return optUnboxFromLookup(v, ok, unbox)
}

func HashMapGetBool(fb *Fiber, k, m Value) OptBool {
	if v, ok := hashMapLookup(fb, k, m); ok {
		return SomeBool(AsBool(v))
	}
	return OptBoolNone
}

func HashMapGetRef(fb *Fiber, k, m Value) OptRef {
	if v, ok := hashMapLookup(fb, k, m); ok {
		return SomeRef(v)
	}
	return NoneRef
}

func HashMapGetInt[V any](fb *Fiber, k int32, m Value) Opt[V] {
	if tm, ok := m.(*typedMap[int32, V]); ok {
		if v, found := tm.root.find(k, optimize(k)); found {
			return Opt[V]{Val: v, Ok: true}
		}
		return Opt[V]{}
	}
	return optFromLookup[V](hashMapLookup(fb, k, m))
}

func HashMapGetIntUnbox[V any](fb *Fiber, k int32, m Value, unbox func(Value) V) Opt[V] {
	if tm, ok := m.(*typedMap[int32, Value]); ok {
		if v, found := tm.root.find(k, optimize(k)); found {
			return Opt[V]{Val: unbox(v), Ok: true}
		}
		return Opt[V]{}
	}
	v, ok := hashMapLookup(fb, k, m)
	return optUnboxFromLookup(v, ok, unbox)
}

func HashMapGetIntBool(fb *Fiber, k int32, m Value) OptBool {
	if tm, ok := m.(*typedMap[int32, bool]); ok {
		if v, found := tm.root.find(k, optimize(k)); found {
			return SomeBool(v)
		}
		return OptBoolNone
	}
	if v, found := hashMapLookup(fb, k, m); found {
		return SomeBool(AsBool(v))
	}
	return OptBoolNone
}

func HashMapGetIntRef(fb *Fiber, k int32, m Value) OptRef {
	if tm, ok := m.(*typedMap[int32, Value]); ok {
		if v, found := tm.root.find(k, optimize(k)); found {
			return SomeRef(v)
		}
		return NoneRef
	}
	if v, found := hashMapLookup(fb, k, m); found {
		return SomeRef(v)
	}
	return NoneRef
}

func HashMapGetString[V any](fb *Fiber, k string, m Value) Opt[V] {
	if tm, ok := m.(*typedMap[string, V]); ok {
		if v, found := tm.root.find(k, hashString(k)); found {
			return Opt[V]{Val: v, Ok: true}
		}
		return Opt[V]{}
	}
	return optFromLookup[V](hashMapLookup(fb, k, m))
}

func HashMapGetStringUnbox[V any](fb *Fiber, k string, m Value, unbox func(Value) V) Opt[V] {
	if tm, ok := m.(*typedMap[string, Value]); ok {
		if v, found := tm.root.find(k, hashString(k)); found {
			return Opt[V]{Val: unbox(v), Ok: true}
		}
		return Opt[V]{}
	}
	v, ok := hashMapLookup(fb, k, m)
	return optUnboxFromLookup(v, ok, unbox)
}

func HashMapGetStringBool(fb *Fiber, k string, m Value) OptBool {
	if tm, ok := m.(*typedMap[string, bool]); ok {
		if v, found := tm.root.find(k, hashString(k)); found {
			return SomeBool(v)
		}
		return OptBoolNone
	}
	if v, found := hashMapLookup(fb, k, m); found {
		return SomeBool(AsBool(v))
	}
	return OptBoolNone
}

func HashMapGetStringRef(fb *Fiber, k string, m Value) OptRef {
	if tm, ok := m.(*typedMap[string, Value]); ok {
		if v, found := tm.root.find(k, hashString(k)); found {
			return SomeRef(v)
		}
		return NoneRef
	}
	if v, found := hashMapLookup(fb, k, m); found {
		return SomeRef(v)
	}
	return NoneRef
}

func HashMapGetComparable[K comparable, V any](fb *Fiber, k K, m Value, boxK func(K) Value) Opt[V] {
	if tm, ok := m.(*typedMap[K, V]); ok {
		if v, found := tm.root.find(k, tm.meta.hash(k)); found {
			return Opt[V]{Val: v, Ok: true}
		}
		return Opt[V]{}
	}
	return optFromLookup[V](hashMapLookup(fb, boxKeyWith(k, boxK), m))
}

func HashMapGetComparableUnbox[K comparable, V any](fb *Fiber, k K, m Value, boxK func(K) Value, unbox func(Value) V) Opt[V] {
	if tm, ok := m.(*typedMap[K, Value]); ok {
		if v, found := tm.root.find(k, tm.meta.hash(k)); found {
			return Opt[V]{Val: unbox(v), Ok: true}
		}
		return Opt[V]{}
	}
	v, ok := hashMapLookup(fb, boxKeyWith(k, boxK), m)
	return optUnboxFromLookup(v, ok, unbox)
}

func HashMapGetComparableBool[K comparable](fb *Fiber, k K, m Value, boxK func(K) Value) OptBool {
	if tm, ok := m.(*typedMap[K, bool]); ok {
		if v, found := tm.root.find(k, tm.meta.hash(k)); found {
			return SomeBool(v)
		}
		return OptBoolNone
	}
	if v, found := hashMapLookup(fb, boxKeyWith(k, boxK), m); found {
		return SomeBool(AsBool(v))
	}
	return OptBoolNone
}

func HashMapGetComparableRef[K comparable](fb *Fiber, k K, m Value, boxK func(K) Value) OptRef {
	if tm, ok := m.(*typedMap[K, Value]); ok {
		if v, found := tm.root.find(k, tm.meta.hash(k)); found {
			return SomeRef(v)
		}
		return NoneRef
	}
	if v, found := hashMapLookup(fb, boxKeyWith(k, boxK), m); found {
		return SomeRef(v)
	}
	return NoneRef
}

func HashMapGetHashOpt[V any](fb *Fiber, k Value, h int32, m Value) Opt[V] {
	return optFromLookup[V](hashMapLookupHash(fb, k, h, m))
}

func HashMapGetHashOptUnbox[V any](fb *Fiber, k Value, h int32, m Value, unbox func(Value) V) Opt[V] {
	v, ok := hashMapLookupHash(fb, k, h, m)
	return optUnboxFromLookup(v, ok, unbox)
}

func HashMapGetHashBool(fb *Fiber, k Value, h int32, m Value) OptBool {
	if v, ok := hashMapLookupHash(fb, k, h, m); ok {
		return SomeBool(AsBool(v))
	}
	return OptBoolNone
}

func HashMapGetHashRef(fb *Fiber, k Value, h int32, m Value) OptRef {
	if v, ok := hashMapLookupHash(fb, k, h, m); ok {
		return SomeRef(v)
	}
	return NoneRef
}
