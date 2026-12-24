package flickrt

import (
	"math/big"
	"testing"
)

func TestSqlTemplateSplicesATemplateUsedAsASubquery(t *testing.T) {
	accounts := Rec("name", "a$1", "columns", []Value{SqlColumn("owner", "bigint", false, Unit)})
	users := Rec("name", "users", "columns", []Value{SqlColumn("name", "text", false, Unit)})
	owners := SqlTemplate(Rec(
		"text", `SELECT "a"."owner" AS "owner" FROM "a$1" AS "a" WHERE ("a"."owner" > $1)`,
		"tables", []Value{accounts},
		"params", []Value{Rec("name", "$min", "nullable", false, "table", int32(0), "column", "owner", "value", big.NewInt(3))},
		"columns", []Value{},
	))
	outer := record(SqlTemplate(Rec(
		"text", `SELECT 1 FROM "users" AS "u" WHERE (("u"."name" = $1) AND ("u"."id" IN ($2))) LIMIT $3`,
		"tables", []Value{users},
		"params", []Value{
			Rec("name", "name", "nullable", false, "table", int32(0), "column", "name"),
			Rec("name", "$owners", "nullable", false, "sql_kind", "template", "value", owners),
			Rec("name", "n", "nullable", false, "sql_kind", "number"),
		},
		"columns", []Value{},
	)))
	want := `SELECT 1 FROM "users" AS "u" WHERE (("u"."name" = $1) AND ("u"."id" IN (SELECT "a"."owner" AS "owner" FROM "a$1" AS "a" WHERE ("a"."owner" > $2)))) LIMIT $3`
	if got := outer.Get("text"); got != want {
		t.Fatalf("text:\n got %v\nwant %v", got, want)
	}
	if n := len(List(outer.Get("tables"))); n != 2 {
		t.Fatalf("tables: %d", n)
	}
	q := SqlBind(outer, Rec("name", "Ada", "n", int32(5))).(*sqlQuery)
	args := sqlArgs(nil, q)
	var got []string
	for _, a := range args {
		got = append(got, *a)
	}
	if len(got) != 3 || got[0] != "Ada" || got[1] != "3" || got[2] != "5" {
		t.Fatalf("args: %v", got)
	}
}

func TestSqlIntKindPreservesInt32AndRejectsFloats(t *testing.T) {
	for _, oid := range []uint32{21, 23, 26} {
		if !acceptsOID("int", oid) {
			t.Fatalf("int should accept OID %d", oid)
		}
	}
	for _, oid := range []uint32{20, 700, 701, 25} {
		if acceptsOID("int", oid) {
			t.Fatalf("int must reject OID %d", oid)
		}
	}

	v, problem := decodeKind("int", "3")
	if problem != "" {
		t.Fatalf("decode int 3: %s", problem)
	}
	if n, ok := v.(int32); !ok || n != 3 {
		t.Fatalf("decoded type/value = %T(%v), want int32(3)", v, v)
	}
	if v, problem = decodeKind("int", "-2147483648"); problem != "" || v != int32(-2147483648) {
		t.Fatalf("decode min int32 = %T(%v), %q", v, v, problem)
	}
	for _, bad := range []string{"1.5", "2147483648", "-2147483649", "+3", "NaN"} {
		if _, problem := decodeKind("int", bad); problem == "" {
			t.Fatalf("decode int %q should fail", bad)
		}
	}

	enc, problem := encodeKind("int", int32(-42))
	if problem != "" || enc == nil || *enc != "-42" {
		t.Fatalf("encode int -42 = %v, %q", enc, problem)
	}
	if _, problem := encodeKind("int", float64(3)); problem == "" {
		t.Fatalf("encode int should reject float64")
	}

	counters := Rec("name", "counters", "columns", []Value{
		SqlColumn("remaining", "int", false, Unit),
		SqlColumn("bonus", "int", true, Unit),
		SqlColumn("ratio", "number", false, Unit),
	})
	tpl := record(SqlTemplate(Rec(
		"text", `SELECT "c"."remaining", "c"."bonus", "c"."ratio" FROM "counters" AS "c"`,
		"tables", []Value{counters},
		"params", []Value{},
		"columns", []Value{
			Rec("name", "remaining", "nullable", false, "table", int32(0), "column", "remaining"),
			Rec("name", "bonus", "nullable", true, "table", int32(0), "column", "bonus"),
			Rec("name", "ratio", "nullable", false, "table", int32(0), "column", "ratio"),
		},
	)))
	str := func(s string) *string { return &s }
	res := &PgResult{
		Fields: []PgField{{Name: "remaining", OID: 23}, {Name: "bonus", OID: 23}, {Name: "ratio", OID: 701}},
		Rows: [][]*string{
			{str("3"), str("5"), str("1.5")},
			{str("4"), nil, str("2.5")},
		},
	}
	rows := List(decodeTyped(nil, tpl, res))
	if len(rows) != 2 {
		t.Fatalf("rows len = %d", len(rows))
	}
	r0 := record(rows[0])
	if got := AsInt(r0.Get("remaining")) - 1; got != 2 {
		t.Fatalf("r0.remaining - 1 = %d, want 2", got)
	}
	if bonus := r0.Get("bonus"); !IsSome(bonus) || AsInt(UnwrapSome(bonus)) != 5 {
		t.Fatalf("r0.bonus = %#v, want Some(int32(5))", bonus)
	}
	if got := AsFloat(r0.Get("ratio")) + 0.25; got != 1.75 {
		t.Fatalf("r0.ratio + 0.25 = %v, want 1.75", got)
	}
	r1 := record(rows[1])
	if got := AsInt(r1.Get("remaining")); got != 4 {
		t.Fatalf("r1.remaining = %d, want 4", got)
	}
	if !IsNone(r1.Get("bonus")) {
		t.Fatalf("r1.bonus = %#v, want None", r1.Get("bonus"))
	}
}

func TestSqlListIsOneParameterWithEscapedArrayElements(t *testing.T) {
	users := Rec("name", "users", "columns", []Value{SqlColumn("name", "text", false, Unit)})
	tpl := SqlTemplate(Rec(
		"text", `SELECT 1 FROM "users" WHERE "name" = ANY($1)`,
		"tables", []Value{users},
		"params", []Value{Rec("name", "xs", "nullable", false, "table", int32(0), "column", "name", "list", true)},
		"columns", []Value{},
	))
	for _, tc := range []struct {
		values []Value
		want   string
	}{
		{[]Value{}, "{}"},
		{[]Value{`x"',--;\`, "NULL", "", "{x,y}"}, `{"x\"',--;\\","NULL","","{x,y}"}`},
	} {
		query := SqlBind(tpl, Rec("xs", tc.values)).(*sqlQuery)
		args := sqlArgs(nil, query)
		if len(args) != 1 || args[0] == nil || *args[0] != tc.want {
			t.Fatalf("want one array parameter %q, got %v", tc.want, args)
		}
	}
}
