package flickrt

import (
	"slices"
	"testing"
)

type fakePgConn struct {
	calls *[]string
}

func (c *fakePgConn) Exec(_ Context, text string, _ []*string) (*PgResult, error) {
	*c.calls = append(*c.calls, text)
	return &PgResult{}, nil
}

func (c *fakePgConn) Release(_ bool) {}

type fakePgPool struct {
	calls []string
}

func (p *fakePgPool) Acquire(_ Context) (PgConn, error) {
	return &fakePgConn{calls: &p.calls}, nil
}

func (p *fakePgPool) Close() {}

func runWithFakePg(pool *fakePgPool, body func(*Fiber) Value) (Value, *Cause) {
	db := (&pgDatabase{pool: pool}).service()
	fb := rootFiber()
	var out Value
	var cause *Cause
	out, cause = catch(func() Value {
		return withEnv(fb, databaseKey, db, Eff(body))
	})
	return out, cause
}

func dbErrCode(cause *Cause) string {
	if cause == nil || cause.kind != causeFail {
		return ""
	}
	d, ok := cause.err.(*Data)
	if !ok || d.Tag != sqlDbErrorTag {
		return ""
	}
	return record(d.Fields()[0]).Get("code").(string)
}

func TestDatabaseTransactionWithOptionsAndNesting(t *testing.T) {
	pool := &fakePgPool{}
	_, cause := runWithFakePg(pool, func(fb *Fiber) Value {
		return DatabaseTransactionWith(fb, "REPEATABLE READ", true, Eff(func(fb *Fiber) Value {
			DatabaseTransactionWith(fb, "REPEATABLE READ", true, Eff(func(fb *Fiber) Value {
				return Unit
			}))
			DatabaseTransaction(fb, Eff(func(fb *Fiber) Value {
				return Unit
			}))
			return Unit
		}))
	})
	if cause != nil {
		t.Fatalf("unexpected failure: %#v", cause)
	}
	want := []string{
		"BEGIN ISOLATION LEVEL REPEATABLE READ, READ ONLY",
		"SAVEPOINT flick_savepoint_1",
		"RELEASE SAVEPOINT flick_savepoint_1",
		"SAVEPOINT flick_savepoint_1",
		"RELEASE SAVEPOINT flick_savepoint_1",
		"COMMIT",
	}
	if !slices.Equal(pool.calls, want) {
		t.Fatalf("calls:\n got %v\nwant %v", pool.calls, want)
	}
}

func TestDatabaseTransactionWithRejectsIncompatibleNestingBeforeSQL(t *testing.T) {
	pool := &fakePgPool{}
	var isoCode, rwCode string
	_, cause := runWithFakePg(pool, func(fb *Fiber) Value {
		return DatabaseTransactionWith(fb, "REPEATABLE READ", true, Eff(func(fb *Fiber) Value {
			_, isoCause := catch(func() Value {
				return DatabaseTransactionWith(fb, "SERIALIZABLE", true, Eff(func(_ *Fiber) Value {
					return Unit
				}))
			})
			isoCode = dbErrCode(isoCause)
			_, rwCause := catch(func() Value {
				return DatabaseTransactionWith(fb, "REPEATABLE READ", false, Eff(func(_ *Fiber) Value {
					return Unit
				}))
			})
			rwCode = dbErrCode(rwCause)
			return Unit
		}))
	})
	if cause != nil {
		t.Fatalf("unexpected outer failure: %#v", cause)
	}
	if isoCode != "25001" || rwCode != "25001" {
		t.Fatalf("got codes (%q, %q), want (\"25001\", \"25001\")", isoCode, rwCode)
	}
	want := []string{
		"BEGIN ISOLATION LEVEL REPEATABLE READ, READ ONLY",
		"COMMIT",
	}
	if !slices.Equal(pool.calls, want) {
		t.Fatalf("calls:\n got %v\nwant %v", pool.calls, want)
	}
}

func TestDatabaseTransactionWithNestedInsidePlainTransaction(t *testing.T) {
	pool := &fakePgPool{}
	var diffCode string
	_, cause := runWithFakePg(pool, func(fb *Fiber) Value {
		return DatabaseTransaction(fb, Eff(func(fb *Fiber) Value {
			DatabaseTransactionWith(fb, "READ COMMITTED", true, Eff(func(_ *Fiber) Value {
				return Unit
			}))
			_, diffCause := catch(func() Value {
				return DatabaseTransactionWith(fb, "REPEATABLE READ", true, Eff(func(_ *Fiber) Value {
					return Unit
				}))
			})
			diffCode = dbErrCode(diffCause)
			return Unit
		}))
	})
	if cause != nil {
		t.Fatalf("unexpected outer failure: %#v", cause)
	}
	if diffCode != "25001" {
		t.Fatalf("got code %q, want \"25001\"", diffCode)
	}
	want := []string{
		"BEGIN",
		"SAVEPOINT flick_savepoint_1",
		"RELEASE SAVEPOINT flick_savepoint_1",
		"COMMIT",
	}
	if !slices.Equal(pool.calls, want) {
		t.Fatalf("calls:\n got %v\nwant %v", pool.calls, want)
	}
}
