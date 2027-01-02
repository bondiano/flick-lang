#[cfg(all(target_os = "linux", target_env = "gnu"))]
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};

use wasmtime::{Caller, Config, Engine, Linker, Module};

use super::{HeapInstance, WordHeap, use_heap_memory};
use crate::{HeapWords, PIN_RESERVATION_BYTES};

#[derive(Default)]
struct Words(HeapWords);

impl WordHeap for Words {
    fn words(&self) -> &HeapWords {
        &self.0
    }
}

const MODULE: &str = r#"(module
  (import "heap" "push" (func $push (param i64) (result i32)))
  (import "heap" "fail" (func $fail))
  (memory 0 65536)
  (func (export "read") (param i32) (result i64) (i64.load (local.get 0)))
  (func (export "read_far") (param i32) (result i64) (i64.load offset=33554424 (local.get 0)))
  (func (export "write") (param i32 i64) (i64.store (local.get 0) (local.get 1)))
  (func (export "push_and_read") (param i64) (result i64)
    (i64.load (i32.shl (call $push (local.get 0)) (i32.const 3))))
  (func (export "fail") (call $fail)))"#;

fn instance_pre() -> wasmtime::InstancePre<Words> {
    let mut config = Config::new();
    use_heap_memory(&mut config);
    let engine = Engine::new(&config).expect("engine");
    let mut linker = Linker::new(&engine);
    linker
        .func_wrap(
            "heap",
            "push",
            |mut caller: Caller<'_, Words>, word: i64| {
                let words = &mut caller.data_mut().0;
                words.resize(words.len() + 1, word.cast_unsigned());
                i32::try_from(words.len() - 1).expect("small heap")
            },
        )
        .expect("push");
    linker
        .func_wrap("heap", "fail", || -> () { panic!("import failed") })
        .expect("fail");
    let module = Module::new(&engine, wat::parse_str(MODULE).expect("wat")).expect("module");
    linker.instantiate_pre(&module).expect("link")
}

fn pinned(words: &[u64]) -> Words {
    let mut heap = Words(HeapWords::from_vec(words.to_vec()));
    assert!(heap.0.pin());
    heap
}

fn read(
    instance: &mut HeapInstance<Words>,
    heap: &mut Words,
    export: &str,
    at: i32,
) -> Option<i64> {
    instance
        .with(heap, |store, instance| {
            let read = instance.get_typed_func::<i32, i64>(&mut *store, export);
            read.expect("export").call(store, at).ok()
        })
        .expect("over this heap")
}

#[test]
fn compiled_code_shares_the_words_of_its_heap() {
    let pre = instance_pre();
    let mut heap = pinned(&[1, 2, 3]);
    let mut instance = HeapInstance::new(&pre, &heap).expect("instance");
    assert_eq!(read(&mut instance, &mut heap, "read", 16), Some(3));

    heap.0[2] = 30;
    assert_eq!(read(&mut instance, &mut heap, "read", 16), Some(30));

    instance.with(&mut heap, |store, instance| {
        let write = instance.get_typed_func::<(i32, i64), ()>(&mut *store, "write");
        write.expect("export").call(store, (8, 20)).expect("write");
    });
    assert_eq!(*heap.0, [1, 20, 30]);
}

#[test]
fn words_an_import_commits_are_readable_at_once() {
    let pre = instance_pre();
    let mut heap = pinned(&vec![0; 8192]);
    let mut instance = HeapInstance::new(&pre, &heap).expect("instance");
    let pushed = instance.with(&mut heap, |store, instance| {
        let push = instance.get_typed_func::<i64, i64>(&mut *store, "push_and_read");
        push.expect("export").call(store, 77).expect("push")
    });
    assert_eq!(pushed, Some(77));
    assert_eq!((heap.0.len(), heap.0[8192]), (8193, 77));
}

#[test]
fn two_heaps_have_an_instance_each() {
    let pre = instance_pre();
    let (mut one, mut two) = (pinned(&[1]), pinned(&[2]));
    let mut over_one = HeapInstance::new(&pre, &one).expect("instance");
    let mut over_two = HeapInstance::new(&pre, &two).expect("instance");
    assert_eq!(read(&mut over_one, &mut one, "read", 0), Some(1));
    assert_eq!(read(&mut over_two, &mut two, "read", 0), Some(2));
    assert!(!over_one.is_over(&two));
    assert!(over_one.with(&mut two, |_, _| ()).is_none());
}

#[test]
fn a_heap_without_a_fixed_address_has_no_instance() {
    let pre = instance_pre();
    let moving = Words(HeapWords::from_vec(vec![1]));
    assert!(HeapInstance::new(&pre, &moving).is_err());

    let mut heap = Words(HeapWords::from_vec(vec![1]));
    assert!(heap.0.pin_within(64 * 1024));
    assert!(
        HeapInstance::new(&pre, &heap).is_err(),
        "a reservation the engine was not compiled for"
    );
}

#[test]
fn a_heap_that_moved_away_is_not_run() {
    let pre = instance_pre();
    let mut heap = pinned(&[5]);
    let mut instance = HeapInstance::new(&pre, &heap).expect("instance");
    heap = pinned(&heap.0);
    assert!(instance.with(&mut heap, |_, _| ()).is_none());
}

#[test]
fn an_access_outside_the_committed_words_traps() {
    let pre = instance_pre();
    let mut heap = pinned(&[1]);
    let mut instance = HeapInstance::new(&pre, &heap).expect("instance");
    let last = i32::from_ne_bytes((u32::MAX - 7).to_ne_bytes());
    assert_eq!(read(&mut instance, &mut heap, "read", 1 << 20), None);
    assert_eq!(read(&mut instance, &mut heap, "read", last), None);
    assert_eq!(
        read(&mut instance, &mut heap, "read_far", last),
        None,
        "the guard"
    );
    assert_eq!(
        read(&mut instance, &mut heap, "read", 0),
        Some(1),
        "still usable"
    );
}

#[test]
fn the_heap_comes_back_after_a_panic() {
    let pre = instance_pre();
    let mut heap = pinned(&[7, 8]);
    let mut instance = HeapInstance::new(&pre, &heap).expect("instance");
    let failed = catch_unwind(AssertUnwindSafe(|| {
        instance.with(&mut heap, |store, instance| {
            let fail = instance.get_typed_func::<(), ()>(&mut *store, "fail");
            let _ = fail.expect("export").call(store, ());
        })
    }));
    assert!(failed.is_err());
    assert_eq!(*heap.0, [7, 8]);
}

#[test]
fn the_words_outlive_the_heap_while_an_instance_uses_them() {
    let pre = instance_pre();
    let heap = pinned(&[9]);
    let instance = HeapInstance::new(&pre, &heap).expect("instance");
    drop(heap);
    drop(instance);
    assert_eq!(PIN_RESERVATION_BYTES, 4 << 30);
}

/// The memory of this process that is in use, in KiB.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn resident_kib() -> usize {
    let status = fs::read_to_string("/proc/self/status").expect("status");
    let line = status.lines().find(|line| line.starts_with("VmRSS:"));
    let size = line.and_then(|line| line.split_whitespace().nth(1));
    size.and_then(|size| size.parse().ok()).expect("VmRSS")
}

#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn freed_memory_goes_back_to_the_system() {
    let mut blocks: Vec<_> = (0..64 << 10).map(|_| vec![1_u8; 1 << 10]).collect();
    // a block at the end keeps the allocator from giving the rest back by itself
    let last = blocks.pop();
    drop(blocks);
    let kept = resident_kib();
    super::release_free_memory();
    let after = resident_kib();
    assert!(after + (48 << 10) < kept, "{kept} KiB, then {after} KiB");
    drop(last);
}
