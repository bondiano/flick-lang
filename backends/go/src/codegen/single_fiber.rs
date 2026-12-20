//! Conservative whole-program single-fiber analysis for Go `Ref` lowering.

use std::collections::HashSet;

use flick_ir::{Binding, Expr, ExprKind, Foreign, ItemKind, Module};

use super::Input;

/// Returns whether the whole compiled release program provably executes on a
/// single fiber (no reachable goroutine-spawning runtime primitive, Go FFI,
/// host stdin/process/network service, or test harness).
pub(super) fn is_single_fiber_program(
    input: &Input,
    modules: &[&Module],
    reached: &HashSet<(usize, usize)>,
    specialized: bool,
) -> bool {
    if !specialized || input.test || !input.suites.is_empty() {
        return false;
    }
    for &(m, i) in reached {
        let item = &modules[m].items[i];
        match &item.kind {
            ItemKind::Foreign(f) => {
                if !is_single_fiber_foreign(f) {
                    return false;
                }
                if let Some(catch) = &f.catch
                    && expr_may_spawn_goroutine(catch)
                {
                    return false;
                }
            }
            ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
                if expr_may_spawn_goroutine(body) {
                    return false;
                }
            }
            ItemKind::Instance { methods, .. } => {
                if methods.iter().any(|(_, b)| expr_may_spawn_goroutine(b)) {
                    return false;
                }
            }
            ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }
    true
}

/// Strict allowlist of foreign bindings that never spawn a goroutine that can
/// observe user `Ref` cells. Any unknown module, Go FFI (`go:*`), inline host
/// code, or concurrency/server/process/stream/layer/test primitive returns false.
fn is_single_fiber_foreign(f: &Foreign) -> bool {
    match &f.binding {
        Binding::Global { name } => name.starts_with("Math.") || name.starts_with("Number."),
        Binding::Inline(_) => false,
        Binding::Module { from, name } => match from.as_str() {
            "flick:Array" | "flick:BigInt" | "flick:Chunk" | "flick:DateTime" | "flick:Decimal"
            | "flick:Duration" | "flick:Float" | "flick:HashMap" | "flick:HashSet"
            | "flick:Int" | "flick:Json" | "flick:List" | "flick:Math" | "flick:Number"
            | "flick:Option" | "flick:Order" | "flick:Record" | "flick:RegExp" | "flick:Result"
            | "flick:Schema" | "flick:String" | "flick:Struct" | "flick:Tuple" => true,
            "flick:rt" => is_single_fiber_rt_export(name),
            _ => false,
        },
    }
}

fn is_single_fiber_rt_export(name: &str) -> bool {
    matches!(
        name,
        "refMake"
            | "refGet"
            | "refSet"
            | "refModify"
            | "refSame"
            | "recordLabel"
            | "recordGet"
            | "recordExtend"
            | "recordRemove"
            | "recordMergeDisjoint"
            | "recordLabels"
            | "recordProject"
            | "borrowOwned"
            | "borrowRead"
            | "exitValue"
            | "exitFailure"
            | "succeed"
            | "mapEff"
            | "flatMapEff"
            | "map2Eff"
            | "fromResult"
            | "equals"
            | "compare"
            | "hash"
            | "show"
            | "identity"
            | "flickTodo"
            | "defect"
            | "flickAssert"
            | "flickEcho"
            | "awaitEff"
            | "lazyMake"
            | "lazyMakeLocal"
            | "lazyForce"
            | "lazyDone"
            | "loop"
            | "stdoutLine"
            | "stderrLine"
            | "stdoutWrite"
            | "platformArgs"
            | "platformEnv"
            | "platformVars"
            | "appFail"
            | "failurePrimary"
            | "redactedMake"
            | "redactedReveal"
            | "arenaMake"
            | "arenaAlloc"
            | "arenaGet"
            | "arenaSupport"
            | "arenaMakeIn"
            | "arenaRemaining"
            | "arenaOffset"
            | "arenaPlace"
            | "arenaBufferIn"
            | "arenaCapacity"
            | "arenaRead"
            | "arenaWrite"
            | "arenaElements"
            | "arenaAlignment"
            | "bufferPoolMake"
            | "bufferPoolFree"
            | "bufferPoolAcquire"
            | "bufferPoolRelease"
            | "toInt8"
            | "toInt16"
            | "toInt64"
            | "toUInt8"
            | "toUInt16"
            | "toUInt32"
            | "toUInt64"
            | "toFloat32"
            | "toFloat64"
            | "toBigInt"
            | "showInt64"
            | "showUInt64"
            | "stringLength"
            | "stringTrim"
    ) || name.starts_with("list")
        || name.starts_with("seq")
        || name.starts_with("int")
        || name.starts_with("uint")
        || name.starts_with("float")
        || name.starts_with("bigint")
        || name.starts_with("decimal")
        || name.starts_with("duration")
        || name.starts_with("hashMap")
        || name.starts_with("hashSet")
        || name.starts_with("eqHash")
        || name.starts_with("json")
        || name.starts_with("codec")
        || name.starts_with("schema")
        || name.starts_with("Numeric.")
        || name.starts_with("Float32.")
        || name.starts_with("Int8.")
        || name.starts_with("Int16.")
        || name.starts_with("Int32.")
        || name.starts_with("Int64.")
        || name.starts_with("UInt")
}

fn expr_may_spawn_goroutine(e: &Expr) -> bool {
    let mut spawns = false;
    if let ExprKind::Perform { effect, op, .. } = &e.kind {
        let host_safe = match effect.as_str() {
            "Host.Console" => matches!(op.as_str(), "stdout_line" | "stderr_line" | "stdout_write"),
            "Host.Arguments" | "Host.Environment" | "Host.Random" => true,
            "Host.Clock" => matches!(op.as_str(), "now" | "monotonic_nanos"),
            other => !other.starts_with("Host."),
        };
        if !host_safe {
            return true;
        }
    }
    e.each_child(&mut |c| {
        if !spawns && expr_may_spawn_goroutine(c) {
            spawns = true;
        }
    });
    spawns
}
