//! The glue of a VM plugin built as a WebAssembly component, over the
//! bindings of `wit/vm/vm-plugin.wit` (`flick:vm-plugin@0.2.0`). A plugin
//! implements [`Plugin`] and exports it with
//! [`export_vm_plugin!`](crate::export_vm_plugin) (zero host imports),
//! [`export_vm_async_plugin!`](crate::export_vm_async_plugin), or
//! [`export_vm_desktop_plugin!`](crate::export_vm_desktop_plugin).

use std::borrow::Cow;
use std::cell::RefCell;

#[allow(
    clippy::same_length_and_capacity,
    clippy::too_many_arguments,
    missing_docs
)]
#[doc(hidden)]
pub mod bindings {
    wit_bindgen::generate!({
        world: "vm-plugin",
        path: "wit/vm",
        pub_export_macro: true,
        export_macro_name: "export_component",
        default_bindings_module: "flick_plugin::vm_guest::bindings",
    });
}

pub use bindings::exports::flick::vm_plugin::runtime::Descriptor;
pub use bindings::flick::vm_plugin::types::{
    Buffer, CallOutcome as WireCallOutcome, Function, InputEvent, PollOutcome as WirePollOutcome,
    Value as Wire, WindowSize,
};

/// A value crossing into a call or out of it. `Bytes` the VM lent stay
/// where they are and are borrowed; a call that changes them copies them
/// first (`Cow::to_mut`). `Bytes` the VM moved are owned, and change in
/// place.
#[derive(Debug, Clone, PartialEq)]
pub enum Value<'a> {
    Unit,
    Bool(bool),
    Int(i32),
    Int8(i8),
    Int16(i16),
    Int64(i64),
    Uint8(u8),
    Uint16(u16),
    Uint32(u32),
    Uint64(u64),
    Float(f64),
    Float32(f32),
    String(String),
    Bytes(Cow<'a, [u8]>),
}

/// Outcome of a plugin host function: either an immediate value or a
/// cooperative suspension on a wakeable host task (`task_id`).
#[derive(Debug, Clone, PartialEq)]
pub enum CallOutcome<'a> {
    Ready(Value<'a>),
    Suspend(u64),
}

/// Outcome of polling a previously suspended host task after a wake fired.
#[derive(Debug, Clone, PartialEq)]
pub enum PollOutcome<'a> {
    Pending(u64),
    Ready(Value<'a>),
}

/// What a VM plugin implements. Synchronous plugins override
/// [`Self::invoke_host_function`]; async plugins override
/// [`Self::invoke_host_function_async`], [`Self::poll_task`], and
/// [`Self::cancel_task`].
pub trait Plugin {
    fn describe() -> Descriptor;

    /// # Errors
    /// When `name` is no intrinsic of these arguments, or it fails.
    fn invoke_intrinsic(name: &str, args: Vec<Value<'_>>) -> Result<Value<'static>, String>;

    /// # Errors
    /// When `name` is no host function of these arguments, or it fails.
    fn invoke_host_function(name: &str, args: Vec<Value<'_>>) -> Result<Value<'static>, String> {
        let _ = args;
        Err(format!("no host function `{name}`"))
    }

    /// Invokes a host function that may either return immediately or suspend
    /// the calling Flick fiber on a wakeable host task.
    ///
    /// # Errors
    /// When `name` is no host function of these arguments, or it fails.
    fn invoke_host_function_async(
        name: &str,
        args: Vec<Value<'_>>,
    ) -> Result<CallOutcome<'static>, String> {
        Self::invoke_host_function(name, args).map(CallOutcome::Ready)
    }

    /// Polls a previously suspended host task once its wake fired.
    ///
    /// # Errors
    /// When `task_id` is unknown or fails.
    fn poll_task(task_id: u64) -> Result<PollOutcome<'static>, String> {
        Err(format!("no pending plugin task `{task_id}`"))
    }

    /// Cancels a previously suspended host task when its Flick fiber is aborted.
    fn cancel_task(_task_id: u64) {}

    /// # Errors
    /// When `name` is no pass, or it fails.
    fn run_pass(name: &str, bytecode: Vec<u8>) -> Result<Vec<u8>, String> {
        let _ = bytecode;
        Err(format!("no pass `{name}`"))
    }

    fn hot_intrinsic_wasm(name: &str) -> Option<Vec<u8>> {
        let _ = name;
        None
    }
}

/// Exports a [`Plugin`] as the pure `vm-plugin` world (zero host imports).
#[macro_export]
macro_rules! export_vm_plugin {
    ($plugin:ty) => {
        struct FlickVmPluginExport;

        impl $crate::vm_guest::bindings::exports::flick::vm_plugin::runtime::Guest
            for FlickVmPluginExport
        {
            fn describe() -> $crate::vm_guest::Descriptor {
                <$plugin as $crate::vm_guest::Plugin>::describe()
            }

            fn invoke_intrinsic(
                name: String,
                args: Vec<$crate::vm_guest::Wire>,
            ) -> Result<$crate::vm_guest::Wire, String> {
                $crate::vm_guest::invoke(
                    &name,
                    args,
                    <$plugin as $crate::vm_guest::Plugin>::invoke_intrinsic,
                )
            }

            fn invoke_host_function(
                name: String,
                args: Vec<$crate::vm_guest::Wire>,
            ) -> Result<$crate::vm_guest::WireCallOutcome, String> {
                $crate::vm_guest::invoke_async(
                    &name,
                    args,
                    <$plugin as $crate::vm_guest::Plugin>::invoke_host_function_async,
                )
            }

            fn poll_task(task_id: u64) -> Result<$crate::vm_guest::WirePollOutcome, String> {
                $crate::vm_guest::poll_task(
                    task_id,
                    <$plugin as $crate::vm_guest::Plugin>::poll_task,
                )
            }

            fn cancel_task(task_id: u64) {
                <$plugin as $crate::vm_guest::Plugin>::cancel_task(task_id);
            }

            fn run_pass(name: String, bytecode: Vec<u8>) -> Result<Vec<u8>, String> {
                <$plugin as $crate::vm_guest::Plugin>::run_pass(&name, bytecode)
            }

            fn hot_intrinsic_wasm(name: String) -> Option<Vec<u8>> {
                <$plugin as $crate::vm_guest::Plugin>::hot_intrinsic_wasm(&name)
            }

            fn adopt(bytes: Vec<u8>) -> $crate::vm_guest::Buffer {
                $crate::vm_guest::adopt(bytes)
            }

            fn take(handle: u32) -> Result<Vec<u8>, String> {
                $crate::vm_guest::take(handle)
            }

            fn release(handles: Vec<u32>) {
                $crate::vm_guest::release(&handles);
            }
        }

        $crate::vm_guest::bindings::export_component!(FlickVmPluginExport);
    };
}

/// The buffers the VM holds, by handle; an ended one's handle is reused.
#[derive(Default)]
struct Buffers {
    slots: Vec<Option<Vec<u8>>>,
    free: Vec<u32>,
}

impl Buffers {
    fn put(&mut self, bytes: Vec<u8>) -> Buffer {
        let len = u32::try_from(bytes.len()).expect("a buffer of a 32-bit memory");
        let handle = if let Some(handle) = self.free.pop() {
            self.slots[handle as usize] = Some(bytes);
            handle
        } else {
            self.slots.push(Some(bytes));
            u32::try_from(self.slots.len() - 1).expect("a buffer of a 32-bit memory")
        };
        Buffer { handle, len }
    }

    fn get(&self, buffer: Buffer) -> Result<&[u8], String> {
        self.slots
            .get(buffer.handle as usize)
            .and_then(Option::as_deref)
            .filter(|bytes| bytes.len() == buffer.len as usize)
            .ok_or_else(|| unknown(buffer.handle))
    }

    fn take(&mut self, handle: u32) -> Result<Vec<u8>, String> {
        let bytes = self
            .slots
            .get_mut(handle as usize)
            .and_then(Option::take)
            .ok_or_else(|| unknown(handle))?;
        self.free.push(handle);
        Ok(bytes)
    }
}

fn unknown(handle: u32) -> String {
    format!("no buffer {handle}")
}

thread_local! {
    static BUFFERS: RefCell<Buffers> = RefCell::default();
}

#[doc(hidden)]
pub fn adopt(bytes: Vec<u8>) -> Buffer {
    BUFFERS.with(|buffers| buffers.borrow_mut().put(bytes))
}

#[doc(hidden)]
pub fn take(handle: u32) -> Result<Vec<u8>, String> {
    BUFFERS.with(|buffers| buffers.borrow_mut().take(handle))
}

#[doc(hidden)]
pub fn release(handles: &[u32]) {
    BUFFERS.with(|buffers| {
        let mut buffers = buffers.borrow_mut();
        for &handle in handles {
            // a handle the VM ends twice was ended the first time
            let _ = buffers.take(handle);
        }
    });
}

/// Calls synchronous `f` with `args`, keeping returned bytes in a buffer.
///
/// # Errors
/// When an argument names no buffer, or `f` fails.
#[doc(hidden)]
pub fn invoke(
    name: &str,
    args: Vec<Wire>,
    f: impl for<'a> FnOnce(&str, Vec<Value<'a>>) -> Result<Value<'static>, String>,
) -> Result<Wire, String> {
    BUFFERS.with(|buffers| {
        let result = call_with_args(buffers, name, args, f)?;
        Ok(to_wire(result, &mut buffers.borrow_mut()))
    })
}

/// Calls async-capable host function `f` with `args`.
///
/// # Errors
/// When an argument names no buffer, or `f` fails.
#[doc(hidden)]
pub fn invoke_async(
    name: &str,
    args: Vec<Wire>,
    f: impl for<'a> FnOnce(&str, Vec<Value<'a>>) -> Result<CallOutcome<'static>, String>,
) -> Result<WireCallOutcome, String> {
    BUFFERS.with(|buffers| match call_with_args(buffers, name, args, f)? {
        CallOutcome::Ready(val) => Ok(WireCallOutcome::Ready(to_wire(
            val,
            &mut buffers.borrow_mut(),
        ))),
        CallOutcome::Suspend(task_id) => Ok(WireCallOutcome::Suspend(task_id)),
    })
}

/// Polls a previously suspended task `task_id`.
///
/// # Errors
/// When `f` fails.
#[doc(hidden)]
pub fn poll_task(
    task_id: u64,
    f: impl FnOnce(u64) -> Result<PollOutcome<'static>, String>,
) -> Result<WirePollOutcome, String> {
    match f(task_id)? {
        PollOutcome::Pending(next_id) => Ok(WirePollOutcome::Pending(next_id)),
        PollOutcome::Ready(val) => BUFFERS.with(|buffers| {
            Ok(WirePollOutcome::Ready(to_wire(
                val,
                &mut buffers.borrow_mut(),
            )))
        }),
    }
}

fn call_with_args<R>(
    buffers: &RefCell<Buffers>,
    name: &str,
    args: Vec<Wire>,
    f: impl for<'a> FnOnce(&str, Vec<Value<'a>>) -> Result<R, String>,
) -> Result<R, String> {
    let mut moved = Vec::new();
    for arg in &args {
        if let Wire::OwnedBytes(buffer) = arg {
            moved.push(buffers.borrow_mut().take(buffer.handle)?);
        }
    }
    let table = buffers.borrow();
    let mut moved = moved.into_iter();
    let values = args
        .into_iter()
        .map(|arg| from_wire(arg, &table, &mut moved))
        .collect::<Result<Vec<_>, _>>()?;
    f(name, values)
}

fn from_wire<'a>(
    value: Wire,
    table: &'a Buffers,
    moved: &mut impl Iterator<Item = Vec<u8>>,
) -> Result<Value<'a>, String> {
    Ok(match value {
        Wire::Unit => Value::Unit,
        Wire::Bool(v) => Value::Bool(v),
        Wire::Int(v) => Value::Int(v),
        Wire::Int8(v) => Value::Int8(v),
        Wire::Int16(v) => Value::Int16(v),
        Wire::Int64(v) => Value::Int64(v),
        Wire::Uint8(v) => Value::Uint8(v),
        Wire::Uint16(v) => Value::Uint16(v),
        Wire::Uint32(v) => Value::Uint32(v),
        Wire::Uint64(v) => Value::Uint64(v),
        Wire::Float(v) => Value::Float(v),
        Wire::Float32(v) => Value::Float32(v),
        Wire::String(v) => Value::String(v),
        Wire::Bytes(buffer) => Value::Bytes(Cow::Borrowed(table.get(buffer)?)),
        Wire::OwnedBytes(buffer) => Value::Bytes(Cow::Owned(
            moved.next().ok_or_else(|| unknown(buffer.handle))?,
        )),
    })
}

fn to_wire(value: Value<'static>, table: &mut Buffers) -> Wire {
    match value {
        Value::Unit => Wire::Unit,
        Value::Bool(v) => Wire::Bool(v),
        Value::Int(v) => Wire::Int(v),
        Value::Int8(v) => Wire::Int8(v),
        Value::Int16(v) => Wire::Int16(v),
        Value::Int64(v) => Wire::Int64(v),
        Value::Uint8(v) => Wire::Uint8(v),
        Value::Uint16(v) => Wire::Uint16(v),
        Value::Uint32(v) => Wire::Uint32(v),
        Value::Uint64(v) => Wire::Uint64(v),
        Value::Float(v) => Wire::Float(v),
        Value::Float32(v) => Wire::Float32(v),
        Value::String(v) => Wire::String(v),
        Value::Bytes(bytes) => Wire::OwnedBytes(table.put(bytes.into_owned())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[expect(
        clippy::needless_pass_by_value,
        reason = "the signature of `Plugin::invoke_intrinsic`"
    )]
    fn checksum(name: &str, args: Vec<Value<'_>>) -> Result<Value<'static>, String> {
        match (name, args.as_slice()) {
            ("sum", [Value::Bytes(bytes)]) => {
                Ok(Value::Int(bytes.iter().map(|&b| i32::from(b)).sum()))
            }
            _ => Err("no such intrinsic".to_owned()),
        }
    }

    fn bump(_: &str, args: Vec<Value<'_>>) -> Result<Value<'static>, String> {
        let [Value::Bytes(bytes)] = <[_; 1]>::try_from(args).map_err(|_| "one arg")? else {
            return Err("bytes".to_owned());
        };
        let mut bytes = bytes.into_owned();
        for byte in &mut bytes {
            *byte += 1;
        }
        Ok(Value::Bytes(Cow::Owned(bytes)))
    }

    #[test]
    fn lent_bytes_stay_and_moved_ones_change_in_place() {
        let buffer = adopt(vec![1, 2, 3]);
        let sum = invoke("sum", vec![Wire::Bytes(buffer)], checksum);
        assert!(matches!(sum, Ok(Wire::Int(6))));
        // lent, so still there to be moved next
        let Ok(Wire::OwnedBytes(bumped)) = invoke("bump", vec![Wire::OwnedBytes(buffer)], bump)
        else {
            panic!("bump returns its bytes");
        };
        assert_eq!(take(bumped.handle), Ok(vec![2, 3, 4]));
        // taken, so the handle names nothing
        let stale = invoke("sum", vec![Wire::Bytes(bumped)], checksum);
        assert!(matches!(stale, Err(e) if e == "no buffer 0"));
        release(&[bumped.handle]);
    }
}
