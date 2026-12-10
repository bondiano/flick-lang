//! Single-process sample for the record-shape benchmark in tools/bench.

mod inputs;
mod projection;
mod reads;

use std::env;
use std::error::Error;
use std::result;

use flick_vm::engine::EngineMetrics;
use flick_vm::record_shapes::{RecordReadCache, RecordShapeConfig};
use flick_vm::reference::Heap;
use serde_json::{Value as Json, json};

type Result<T> = result::Result<T, Box<dyn Error>>;

#[derive(Clone, Copy)]
enum Mode {
    Name,
    Static,
    Shapes,
    Mono,
    Poly,
    Transitions,
    SharedStatic,
}

impl Mode {
    fn parse(name: &str) -> Result<Self> {
        match name {
            "name" => Ok(Self::Name),
            "static" => Ok(Self::Static),
            "shape" => Ok(Self::Shapes),
            "mono" => Ok(Self::Mono),
            "poly" => Ok(Self::Poly),
            "transitions" => Ok(Self::Transitions),
            "shared-static" => Ok(Self::SharedStatic),
            _ => Err(format!("unknown record variant {name}").into()),
        }
    }

    fn heap(self) -> Heap {
        let config = match self {
            Self::Name | Self::Static => RecordShapeConfig::Named,
            _ => RecordShapeConfig::Shared {
                read_cache: match self {
                    Self::Mono => RecordReadCache::Mono,
                    Self::Poly => RecordReadCache::Poly,
                    _ => RecordReadCache::Off,
                },
                cache_transitions: matches!(self, Self::Transitions),
            },
        };
        Heap::with_record_shapes(config)
    }

    fn static_slots(self) -> bool {
        matches!(self, Self::Static | Self::SharedStatic)
    }
}

fn metrics(m: EngineMetrics) -> Json {
    json!({
        "dispatches": m.dispatches, "frames": m.frames,
        "namedLookups": m.record_name_reads, "staticReads": m.record_slot_reads,
        "staticFallbacks": m.record_slot_fallbacks, "labelComparisons": m.record_label_comparisons,
        "cacheHits": m.record_cache_hits, "cacheMisses": m.record_cache_misses,
        "cacheEntries": m.record_cache_entries, "cacheBytes": m.record_cache_bytes,
        "cacheAllocations": m.record_cache_allocations,
    })
}

fn heap_stats(heap: &Heap) -> Json {
    let objects = heap.stats();
    let shapes = heap.record_shape_stats();
    json!({
        "vmAllocations": objects.allocations, "vmLiveObjects": objects.live_objects,
        "vmPeakObjects": objects.peak_live_objects, "logicalLiveBytes": heap.live_bytes(),
        "recordStorageBytes": shapes.record_storage_bytes, "recordStorageBuffers": shapes.record_storage_buffers,
        "descriptorAllocations": shapes.descriptor_allocations, "descriptorBytes": shapes.descriptor_bytes,
        "internerBytes": shapes.interner_bytes, "transitionCacheBytes": shapes.transition_cache_bytes,
        "transitionCacheEntries": shapes.transition_cache_entries, "transitionHits": shapes.transition_cache_hits,
        "transitionMisses": shapes.transition_cache_misses, "transitionCacheAllocations": shapes.transition_cache_allocations,
    })
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let sample = match args.as_slice() {
        [kind, mode, width, shapes, n, measure] if kind == "read" || kind == "edits" => {
            let mode = Mode::parse(mode)?;
            let width = width.parse()?;
            let shapes = shapes.parse()?;
            let shape_count_allowed =
                matches!(shapes, 1 | 2 | 4 | 16) || (kind == "edits" && shapes == 64);
            if !matches!(width, 4 | 32) || !shape_count_allowed {
                return Err("unsupported record width or shape count".into());
            }
            match (kind.as_str(), measure.as_str()) {
                ("read", "time" | "count") => {
                    reads::sample(mode, width, shapes, n.parse()?, measure == "count")?
                }
                ("edits", "time") => inputs::edit_sample(mode, width, shapes, n.parse()?)?,
                _ => return Err("expected read time/count or edits time".into()),
            }
        }
        [kind, mode, path, measure]
            if kind == "projection" && matches!(measure.as_str(), "time" | "count") =>
        {
            projection::sample(Mode::parse(mode)?, path.as_ref(), measure == "count")?
        }
        _ => {
            return Err("expected read|edits MODE WIDTH SHAPES COUNT time|count or projection MODE IMAGE time|count".into());
        }
    };
    println!("{sample}");
    Ok(())
}
