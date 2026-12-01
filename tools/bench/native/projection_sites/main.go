// Hand-written Go counterpart of tools/bench/projection_sites.fl.
// Algorithm differences: uses Go slices of nested structs (`address`, `place`,
// `row`) and a `for` loop in `rounds` (Go has no tail-call elimination).
package main

import "fmt"

type address struct {
	zip     int32
	street  int32
	city    int32
	country int32
}

type place struct {
	code    int32
	floor   int32
	door    int32
	address address
}

type row struct {
	name  int32
	place place
}

func sum(xs []int32) int32 {
	var acc int32
	for _, x := range xs {
		acc = (acc + x) % 1000003
	}
	return acc
}

func mapName(rows []row) []int32 {
	out := make([]int32, len(rows))
	for i := range rows {
		out[i] = rows[i].name
	}
	return out
}

func mapPlaceCode(rows []row) []int32 {
	out := make([]int32, len(rows))
	for i := range rows {
		out[i] = rows[i].place.code
	}
	return out
}

func mapPlaceFloor(rows []row) []int32 {
	out := make([]int32, len(rows))
	for i := range rows {
		out[i] = rows[i].place.floor
	}
	return out
}

func mapPlaceDoor(rows []row) []int32 {
	out := make([]int32, len(rows))
	for i := range rows {
		out[i] = rows[i].place.door
	}
	return out
}

func mapAddrZip(rows []row) []int32 {
	out := make([]int32, len(rows))
	for i := range rows {
		out[i] = rows[i].place.address.zip
	}
	return out
}

func mapAddrStreet(rows []row) []int32 {
	out := make([]int32, len(rows))
	for i := range rows {
		out[i] = rows[i].place.address.street
	}
	return out
}

func mapAddrCity(rows []row) []int32 {
	out := make([]int32, len(rows))
	for i := range rows {
		out[i] = rows[i].place.address.city
	}
	return out
}

func mapAddrCountry(rows []row) []int32 {
	out := make([]int32, len(rows))
	for i := range rows {
		out[i] = rows[i].place.address.country
	}
	return out
}

func site0(rows []row, r row) int32  { return sum(mapName(rows)) + r.place.code + 0 }
func site1(rows []row, r row) int32  { return sum(mapPlaceCode(rows)) + r.place.address.zip + 1 }
func site2(rows []row, r row) int32  { return sum(mapPlaceFloor(rows)) + r.place.address.country + 2 }
func site3(rows []row, r row) int32  { return sum(mapPlaceDoor(rows)) + r.place.floor + 3 }
func site4(rows []row, r row) int32  { return sum(mapAddrZip(rows)) + r.place.address.street + 4 }
func site5(rows []row, r row) int32  { return sum(mapAddrStreet(rows)) + r.name + 5 }
func site6(rows []row, r row) int32  { return sum(mapAddrCity(rows)) + r.place.door + 6 }
func site7(rows []row, r row) int32  { return sum(mapAddrCountry(rows)) + r.place.address.city + 7 }
func site8(rows []row, r row) int32  { return sum(mapName(rows)) + r.place.code + 8 }
func site9(rows []row, r row) int32  { return sum(mapPlaceCode(rows)) + r.place.address.zip + 9 }
func site10(rows []row, r row) int32 { return sum(mapPlaceFloor(rows)) + r.place.address.country + 10 }
func site11(rows []row, r row) int32 { return sum(mapPlaceDoor(rows)) + r.place.floor + 11 }
func site12(rows []row, r row) int32 { return sum(mapAddrZip(rows)) + r.place.address.street + 12 }
func site13(rows []row, r row) int32 { return sum(mapAddrStreet(rows)) + r.name + 13 }
func site14(rows []row, r row) int32 { return sum(mapAddrCity(rows)) + r.place.door + 14 }
func site15(rows []row, r row) int32 { return sum(mapAddrCountry(rows)) + r.place.address.city + 15 }
func site16(rows []row, r row) int32 { return sum(mapName(rows)) + r.place.code + 16 }
func site17(rows []row, r row) int32 { return sum(mapPlaceCode(rows)) + r.place.address.zip + 17 }
func site18(rows []row, r row) int32 { return sum(mapPlaceFloor(rows)) + r.place.address.country + 18 }
func site19(rows []row, r row) int32 { return sum(mapPlaceDoor(rows)) + r.place.floor + 19 }
func site20(rows []row, r row) int32 { return sum(mapAddrZip(rows)) + r.place.address.street + 20 }
func site21(rows []row, r row) int32 { return sum(mapAddrStreet(rows)) + r.name + 21 }
func site22(rows []row, r row) int32 { return sum(mapAddrCity(rows)) + r.place.door + 22 }
func site23(rows []row, r row) int32 { return sum(mapAddrCountry(rows)) + r.place.address.city + 23 }
func site24(rows []row, r row) int32 { return sum(mapName(rows)) + r.place.code + 24 }
func site25(rows []row, r row) int32 { return sum(mapPlaceCode(rows)) + r.place.address.zip + 25 }
func site26(rows []row, r row) int32 { return sum(mapPlaceFloor(rows)) + r.place.address.country + 26 }
func site27(rows []row, r row) int32 { return sum(mapPlaceDoor(rows)) + r.place.floor + 27 }
func site28(rows []row, r row) int32 { return sum(mapAddrZip(rows)) + r.place.address.street + 28 }
func site29(rows []row, r row) int32 { return sum(mapAddrStreet(rows)) + r.name + 29 }
func site30(rows []row, r row) int32 { return sum(mapAddrCity(rows)) + r.place.door + 30 }
func site31(rows []row, r row) int32 { return sum(mapAddrCountry(rows)) + r.place.address.city + 31 }
func site32(rows []row, r row) int32 { return sum(mapName(rows)) + r.place.code + 32 }
func site33(rows []row, r row) int32 { return sum(mapPlaceCode(rows)) + r.place.address.zip + 33 }
func site34(rows []row, r row) int32 { return sum(mapPlaceFloor(rows)) + r.place.address.country + 34 }
func site35(rows []row, r row) int32 { return sum(mapPlaceDoor(rows)) + r.place.floor + 35 }
func site36(rows []row, r row) int32 { return sum(mapAddrZip(rows)) + r.place.address.street + 36 }
func site37(rows []row, r row) int32 { return sum(mapAddrStreet(rows)) + r.name + 37 }
func site38(rows []row, r row) int32 { return sum(mapAddrCity(rows)) + r.place.door + 38 }
func site39(rows []row, r row) int32 { return sum(mapAddrCountry(rows)) + r.place.address.city + 39 }
func site40(rows []row, r row) int32 { return sum(mapName(rows)) + r.place.code + 40 }
func site41(rows []row, r row) int32 { return sum(mapPlaceCode(rows)) + r.place.address.zip + 41 }
func site42(rows []row, r row) int32 { return sum(mapPlaceFloor(rows)) + r.place.address.country + 42 }
func site43(rows []row, r row) int32 { return sum(mapPlaceDoor(rows)) + r.place.floor + 43 }
func site44(rows []row, r row) int32 { return sum(mapAddrZip(rows)) + r.place.address.street + 44 }
func site45(rows []row, r row) int32 { return sum(mapAddrStreet(rows)) + r.name + 45 }
func site46(rows []row, r row) int32 { return sum(mapAddrCity(rows)) + r.place.door + 46 }
func site47(rows []row, r row) int32 { return sum(mapAddrCountry(rows)) + r.place.address.city + 47 }
func site48(rows []row, r row) int32 { return sum(mapName(rows)) + r.place.code + 48 }
func site49(rows []row, r row) int32 { return sum(mapPlaceCode(rows)) + r.place.address.zip + 49 }
func site50(rows []row, r row) int32 { return sum(mapPlaceFloor(rows)) + r.place.address.country + 50 }
func site51(rows []row, r row) int32 { return sum(mapPlaceDoor(rows)) + r.place.floor + 51 }
func site52(rows []row, r row) int32 { return sum(mapAddrZip(rows)) + r.place.address.street + 52 }
func site53(rows []row, r row) int32 { return sum(mapAddrStreet(rows)) + r.name + 53 }
func site54(rows []row, r row) int32 { return sum(mapAddrCity(rows)) + r.place.door + 54 }
func site55(rows []row, r row) int32 { return sum(mapAddrCountry(rows)) + r.place.address.city + 55 }
func site56(rows []row, r row) int32 { return sum(mapName(rows)) + r.place.code + 56 }
func site57(rows []row, r row) int32 { return sum(mapPlaceCode(rows)) + r.place.address.zip + 57 }
func site58(rows []row, r row) int32 { return sum(mapPlaceFloor(rows)) + r.place.address.country + 58 }
func site59(rows []row, r row) int32 { return sum(mapPlaceDoor(rows)) + r.place.floor + 59 }
func site60(rows []row, r row) int32 { return sum(mapAddrZip(rows)) + r.place.address.street + 60 }
func site61(rows []row, r row) int32 { return sum(mapAddrStreet(rows)) + r.name + 61 }
func site62(rows []row, r row) int32 { return sum(mapAddrCity(rows)) + r.place.door + 62 }
func site63(rows []row, r row) int32 { return sum(mapAddrCountry(rows)) + r.place.address.city + 63 }

func quarter0(rows []row, r row) int32 {
	return site0(rows, r) + site1(rows, r) + site2(rows, r) + site3(rows, r) +
		site4(rows, r) + site5(rows, r) + site6(rows, r) + site7(rows, r) +
		site8(rows, r) + site9(rows, r) + site10(rows, r) + site11(rows, r) +
		site12(rows, r) + site13(rows, r) + site14(rows, r) + site15(rows, r)
}

func quarter1(rows []row, r row) int32 {
	return site16(rows, r) + site17(rows, r) + site18(rows, r) + site19(rows, r) +
		site20(rows, r) + site21(rows, r) + site22(rows, r) + site23(rows, r) +
		site24(rows, r) + site25(rows, r) + site26(rows, r) + site27(rows, r) +
		site28(rows, r) + site29(rows, r) + site30(rows, r) + site31(rows, r)
}

func quarter2(rows []row, r row) int32 {
	return site32(rows, r) + site33(rows, r) + site34(rows, r) + site35(rows, r) +
		site36(rows, r) + site37(rows, r) + site38(rows, r) + site39(rows, r) +
		site40(rows, r) + site41(rows, r) + site42(rows, r) + site43(rows, r) +
		site44(rows, r) + site45(rows, r) + site46(rows, r) + site47(rows, r)
}

func quarter3(rows []row, r row) int32 {
	return site48(rows, r) + site49(rows, r) + site50(rows, r) + site51(rows, r) +
		site52(rows, r) + site53(rows, r) + site54(rows, r) + site55(rows, r) +
		site56(rows, r) + site57(rows, r) + site58(rows, r) + site59(rows, r) +
		site60(rows, r) + site61(rows, r) + site62(rows, r) + site63(rows, r)
}

func all(rows []row, r row) int32 {
	return (quarter0(rows, r) + quarter1(rows, r) + quarter2(rows, r) + quarter3(rows, r)) % 1000003
}

func rounds(rows []row, left, acc int32) int32 {
	if len(rows) == 0 {
		return acc
	}
	r := rows[0]
	for left != 0 {
		acc = (acc*31 + all(rows, r)) % 1000003
		left--
	}
	return acc
}

func makeRow(i int32) row {
	addr := address{zip: i, street: i + 1, city: i + 2, country: i + 3}
	return row{name: i, place: place{code: i * 2, floor: i % 7, door: i % 11, address: addr}}
}

func main() {
	rows := make([]row, 1000)
	for i := int32(0); i < 1000; i++ {
		rows[i] = makeRow(i)
	}
	fmt.Println(rounds(rows, 200, 0))
}
