// Idiomatic manual Go counterpart of tools/bench/fp/flick/persistent_map_retained.fl.
// Go maps are mutable, so retaining an immutable midpoint snapshot copies the map via maps.Clone.
package main

import (
	"fmt"
	"maps"
)

func phase1Value(k int32) int32     { return (k*17 + 5) % 997 }
func phase2Overwrite(k int32) int32 { return (k*29 + 11) % 997 }
func phase2New(k int32) int32       { return (k*43 + 7) % 997 }

func main() {
	const mid int32 = 256
	const total = mid * 2
	const overwriteEnd = mid / 2
	const removeEnd = overwriteEnd + mid/4

	snapshot := make(map[int32]int32, mid)
	for k := int32(0); k < mid; k++ {
		snapshot[k] = phase1Value(k)
	}

	latest := maps.Clone(snapshot)
	for k := int32(0); k < overwriteEnd; k++ {
		latest[k] = phase2Overwrite(k)
	}
	for k := overwriteEnd; k < removeEnd; k++ {
		delete(latest, k)
	}
	for k := mid; k < total; k++ {
		latest[k] = phase2New(k)
	}

	var snapChecksum, snapUnchanged int32
	for k := int32(0); k < mid; k++ {
		if v, ok := snapshot[k]; ok {
			if v == phase1Value(k) {
				snapUnchanged++
			}
			snapChecksum = (snapChecksum*31 + v) % 1000003
		}
	}

	var finalChecksum, finalPresent int32
	for k := int32(0); k < total; k++ {
		if v, ok := latest[k]; ok {
			finalChecksum = (finalChecksum*31 + v) % 1000003
			finalPresent++
		}
	}

	fmt.Printf("snap_size=%d snap_checksum=%d snap_unchanged=%d final_size=%d final_checksum=%d final_present=%d\n",
		len(snapshot), snapChecksum, snapUnchanged, len(latest), finalChecksum, finalPresent)
}
