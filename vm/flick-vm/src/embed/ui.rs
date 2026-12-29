//! Native declarative UI sessions. Platform hosts receive immutable JSON and
//! send UTF-8 events. Only the embedded Flick module sees the model.

use std::slice;

use flick_core::types::Type;
use serde::de::IgnoredAny;

use super::mobile::{call, mobile_vm, require_pure};
use super::value::normalize_type;
use super::{EmbedError, EmbedValue as Value, EmbeddedVm, ExportedFunction};

/// One mobile VM and its most recently committed model and snapshot.
pub struct UiApp {
    vm: EmbeddedVm,
    dispatch: ExportedFunction,
    snapshot: ExportedFunction,
    model: Value,
    json: String,
}

impl UiApp {
    /// Check the entire module contract before evaluating the initial model.
    pub fn from_image(bytes: &[u8], module: &str) -> Result<Self, EmbedError> {
        let mut vm = mobile_vm()?;
        vm.load_image_bytes(bytes)?;
        let init = vm.lookup_export(module, "init")?;
        let dispatch = vm.lookup_export(module, "dispatch")?;
        let snapshot = vm.lookup_export(module, "snapshot")?;
        require_pure(&vm, &[&init, &dispatch, &snapshot])?;
        let normalize = |ty: &Type| normalize_type(ty, &vm.session.modules);
        let model = init.return_type();
        let string = Type::con("Prelude", "String");
        if !matches!(init.param_types(), [unit] if normalize(unit) == Type::con("Prelude", "Unit"))
            || !matches!(dispatch.param_types(), [state, message]
                if &normalize(state) == model && normalize(message) == string)
            || dispatch.return_type() != model
            || !matches!(snapshot.param_types(), [state] if &normalize(state) == model)
            || snapshot.return_type() != &string
        {
            return Err(EmbedError::HostError(format!(
                "{module} must export init : Unit -> Model, dispatch : Model -> String -> Model and snapshot : Model -> String"
            )));
        }
        let model = call(&mut vm, &init, &[Value::Unit])?;
        let json = render(&mut vm, &snapshot, &model)?;
        Ok(Self {
            vm,
            dispatch,
            snapshot,
            model,
            json,
        })
    }

    /// Commit only after dispatch and JSON serialization both succeed.
    pub fn send(&mut self, message: &str) -> Result<(), EmbedError> {
        let args = [self.model.clone(), Value::String(message.to_owned())];
        let next = call(&mut self.vm, &self.dispatch, &args)?;
        let json = render(&mut self.vm, &self.snapshot, &next)?;
        self.model = next;
        self.json = json;
        Ok(())
    }

    /// Read the last successful snapshot without entering the VM.
    pub fn snapshot(&self) -> &str {
        &self.json
    }
}

fn render(
    vm: &mut EmbeddedVm,
    snapshot: &ExportedFunction,
    model: &Value,
) -> Result<String, EmbedError> {
    let Value::String(json) = call(vm, snapshot, slice::from_ref(model))? else {
        return Err(EmbedError::HostError("snapshot must return String".into()));
    };
    serde_json::from_str::<IgnoredAny>(&json)
        .map_err(|error| EmbedError::HostError(format!("invalid snapshot JSON: {error}")))?;
    Ok(json)
}
