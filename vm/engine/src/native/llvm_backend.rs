//! Opt-in LLVM-backed [`RegionBackend`] evaluator for hot VM loops (#2539).
//!
//! Consumes [`ValidatedLoopPlan`] *before* the VM's hand-written Wasm emitter
//! runs, lowers the loop plan to LLVM IR, compiles it to core `wasm32` via
//! pinned `opt` + `llc` + `wasm-ld` (with zero `unsafe` and zero LLVM crate
//! dependencies), validates the ABI boundary (`#2531`), and executes it inside
//! Wasmtime while recording compile, transfer, and execution metrics.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use std::env;
use std::fmt;
use std::fs;
use std::process::{self, Command};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Instant;

use flick_vm_core::flat::abi_bridge::{BoundaryLayout, CAP_SCALAR};
use flick_wasmtime_host::{EngineSpec, OptLevel, build_engine};
use wasmtime::{Engine, Instance, Memory, Module, Store, TypedFunc};

use super::MAX_INPUTS;
use super::backend::{LoopCallResult, LoopInstance, RegionBackend, RegionImage, RegionModule};
use super::llvm_loop_ir::LlvmLoopTarget;
use super::plan_descriptor::{TransferMetrics, TransferMetricsSnapshot, ValidatedLoopPlan};
use super::wasmtime_backend::wasmtime_backend;

const STATE_VALS_OFFSET: usize = 0;
const STATE_BUDGET_OFFSET: usize = MAX_INPUTS * 4;

fn llvm_loop_engine() -> Result<&'static Engine, String> {
    static ENGINE: OnceLock<Result<Engine, String>> = OnceLock::new();
    ENGINE
        .get_or_init(|| {
            build_engine(&EngineSpec {
                opt_level: Some(OptLevel::Speed),
                ..EngineSpec::default()
            })
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// Checks whether pinned `opt`, `llc`, and `wasm-ld` are available in `PATH`.
#[must_use]
pub fn llvm_toolchain_available() -> bool {
    ["opt", "llc", "wasm-ld"].iter().all(|tool| {
        Command::new(tool)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    })
}

/// Opt-in LLVM-backed [`RegionBackend`] that intercepts [`ValidatedLoopPlan`]
/// before default Wasm byte emission and delegates pure regions to Wasmtime.
#[derive(Debug, Default)]
pub struct LlvmLoopRegionBackend {
    metrics: Arc<TransferMetrics>,
}

impl LlvmLoopRegionBackend {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn metrics_snapshot(&self) -> TransferMetricsSnapshot {
        self.metrics.snapshot()
    }
}

struct LlvmWasmLoopInstance {
    store: Mutex<Store<()>>,
    memory: Memory,
    entry: TypedFunc<(i32, i32, i32), i32>,
    metrics: Arc<TransferMetrics>,
}

impl fmt::Debug for LlvmWasmLoopInstance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LlvmWasmLoopInstance")
            .finish_non_exhaustive()
    }
}

impl LoopInstance for LlvmWasmLoopInstance {
    fn run(&self, values: [i32; MAX_INPUTS], budget: i64, force_trap: bool) -> LoopCallResult {
        let start = Instant::now();
        let Ok(mut store) = self.store.lock() else {
            return LoopCallResult::Trap;
        };
        let mut buf = [0u8; STATE_BUDGET_OFFSET + 8];
        for (i, val) in values.iter().enumerate() {
            buf[i * 4..(i + 1) * 4].copy_from_slice(&val.to_le_bytes());
        }
        buf[STATE_BUDGET_OFFSET..STATE_BUDGET_OFFSET + 8].copy_from_slice(&budget.to_le_bytes());
        if self
            .memory
            .write(&mut *store, STATE_VALS_OFFSET, &buf)
            .is_err()
        {
            return LoopCallResult::Trap;
        }
        self.metrics
            .transfers_in
            .fetch_add((MAX_INPUTS as u64) + 1, Ordering::Relaxed);

        let Ok(status) = self.entry.call(
            &mut *store,
            (
                i32::try_from(STATE_VALS_OFFSET).unwrap_or(0),
                i32::try_from(STATE_BUDGET_OFFSET).unwrap_or(32),
                i32::from(force_trap),
            ),
        ) else {
            self.metrics.bailouts.fetch_add(1, Ordering::Relaxed);
            return LoopCallResult::Trap;
        };

        if self
            .memory
            .read(&*store, STATE_VALS_OFFSET, &mut buf)
            .is_err()
        {
            return LoopCallResult::Trap;
        }
        let mut out_vals = [0i32; MAX_INPUTS];
        for (i, slot) in out_vals.iter_mut().enumerate() {
            let bytes: [u8; 4] = buf[i * 4..(i + 1) * 4].try_into().unwrap_or([0; 4]);
            *slot = i32::from_le_bytes(bytes);
        }
        let rem_bytes: [u8; 8] = buf[STATE_BUDGET_OFFSET..STATE_BUDGET_OFFSET + 8]
            .try_into()
            .unwrap_or([0; 8]);
        let remaining = i64::from_le_bytes(rem_bytes);

        let elapsed = u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX);
        self.metrics.exec_calls.fetch_add(1, Ordering::Relaxed);
        self.metrics
            .exec_nanos
            .fetch_add(elapsed, Ordering::Relaxed);
        self.metrics
            .transfers_out
            .fetch_add((MAX_INPUTS as u64) + 2, Ordering::Relaxed);
        if status != 0 {
            self.metrics.bailouts.fetch_add(1, Ordering::Relaxed);
        }
        LoopCallResult::Completed {
            status,
            values: out_vals,
            remaining,
        }
    }
}

fn compile_llvm_ir_to_wasm32(llvm_ir: &str) -> Result<Vec<u8>, String> {
    static NEXT_TMP: AtomicU64 = AtomicU64::new(0);
    let seq = NEXT_TMP.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-vm-llvm-{}-{seq}", process::id()));
    fs::create_dir_all(&dir).map_err(|err| format!("create llvm tmp dir: {err}"))?;
    let ir_path = dir.join("loop.ll");
    let opt_path = dir.join("loop.opt.ll");
    let obj_path = dir.join("loop.o");
    let wasm_path = dir.join("loop.wasm");

    let result = (|| -> Result<Vec<u8>, String> {
        fs::write(&ir_path, llvm_ir).map_err(|err| format!("write loop.ll: {err}"))?;
        run_tool(
            "opt",
            &[
                "-passes=verify,default<O2>",
                "-S",
                ir_path.to_str().ok_or("non-utf8 ir path")?,
                "-o",
                opt_path.to_str().ok_or("non-utf8 opt path")?,
            ],
        )?;
        run_tool(
            "llc",
            &[
                "-mtriple=wasm32-unknown-unknown",
                "-O2",
                "-filetype=obj",
                opt_path.to_str().ok_or("non-utf8 opt path")?,
                "-o",
                obj_path.to_str().ok_or("non-utf8 obj path")?,
            ],
        )?;
        run_tool(
            "wasm-ld",
            &[
                "--no-entry",
                "--export=flick_vm_loop_run",
                "--export-memory",
                "--initial-memory=131072",
                obj_path.to_str().ok_or("non-utf8 obj path")?,
                "-o",
                wasm_path.to_str().ok_or("non-utf8 wasm path")?,
            ],
        )?;
        fs::read(&wasm_path).map_err(|err| format!("read loop.wasm: {err}"))
    })();

    let _ = fs::remove_dir_all(&dir);
    result
}

fn run_tool(tool: &str, args: &[&str]) -> Result<(), String> {
    let out = Command::new(tool)
        .args(args)
        .output()
        .map_err(|err| format!("failed to invoke `{tool}`: {err}"))?;
    if !out.status.success() {
        return Err(format!(
            "`{tool}` failed ({}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

impl RegionBackend for LlvmLoopRegionBackend {
    fn compile_loop_plan(
        &self,
        plan: &ValidatedLoopPlan<'_>,
    ) -> Result<Box<dyn LoopInstance>, String> {
        // Validate #2531 ABI contract before lowering or instantiation.
        plan.abi
            .validate_against(BoundaryLayout::profile_64(), CAP_SCALAR)
            .map_err(|err| format!("boundary ABI check failed: {err}"))?;

        let start = Instant::now();
        let llvm_ir = (plan.emit_llvm_ir)(LlvmLoopTarget::Wasm32);
        let wasm_bytes = match compile_llvm_ir_to_wasm32(&llvm_ir) {
            Ok(bytes) => bytes,
            Err(err) => {
                self.metrics
                    .compile_failures
                    .fetch_add(1, Ordering::Relaxed);
                return Err(err);
            }
        };
        let engine = llvm_loop_engine()?;
        let module = Module::new(engine, &wasm_bytes).map_err(|err| err.to_string())?;
        let mut store = Store::new(engine, ());
        let instance = Instance::new(&mut store, &module, &[]).map_err(|err| err.to_string())?;
        let memory = instance
            .get_memory(&mut store, "memory")
            .ok_or_else(|| "LLVM loop wasm missing `memory` export".to_owned())?;
        let entry = instance
            .get_typed_func::<(i32, i32, i32), i32>(&mut store, "flick_vm_loop_run")
            .map_err(|err| err.to_string())?;

        let elapsed = u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX);
        self.metrics.compile_count.fetch_add(1, Ordering::Relaxed);
        self.metrics
            .compile_nanos
            .fetch_add(elapsed, Ordering::Relaxed);
        self.metrics
            .cache_bytes
            .fetch_add(wasm_bytes.len() as u64, Ordering::Relaxed);

        Ok(Box::new(LlvmWasmLoopInstance {
            store: Mutex::new(store),
            memory,
            entry,
            metrics: Arc::clone(&self.metrics),
        }))
    }

    fn instantiate_loop(&self, wasm_bytes: &[u8]) -> Result<Box<dyn LoopInstance>, String> {
        wasmtime_backend().instantiate_loop(wasm_bytes)
    }

    fn compile_regions(&self, image: RegionImage) -> Result<Box<dyn RegionModule>, String> {
        wasmtime_backend().compile_regions(image)
    }
}
