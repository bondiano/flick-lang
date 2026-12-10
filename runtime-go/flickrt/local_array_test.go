package flickrt

import "testing"

func TestLocalArraysShareWritesAndCopyAtTheirEdges(t *testing.T) {
	list := Value([]Value{int32(1), int32(2)})
	a := LocalArrayFromList(list)
	alias := a
	List(alias)[0] = int32(9)
	if List(a)[0] != int32(9) || List(list)[0] != int32(1) {
		t.Fatalf("a write is seen through every handle and not in the source list")
	}
	out := LocalArrayToList(a)
	List(a)[1] = int32(7)
	if List(out)[1] != int32(2) {
		t.Fatalf("a list of the elements is independent of later writes")
	}
	if len(List(LocalArrayMake(int32(0), int32(5)))) != 0 {
		t.Fatalf("zero slots")
	}
}
