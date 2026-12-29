//! An event-driven mobile host for a pure Flick library. No platform objects
//! cross the VM boundary. Only a completed frame is visible to the renderer.

use std::{mem, slice};

use flick_core::iface::Namespace;
use flick_core::types::Type;

use super::value::normalize_type;
use super::{CallOutcome, EmbedError, EmbedValue as Value, EmbeddedVm, ExportedFunction};
use crate::runtime::{Distribution, Runtime};
use crate::sandbox::SandboxConfig;

/// One contact in logical viewport units, before gesture recognition.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PointerPhase {
    Down,
    Move,
    Up,
    Cancel,
}

/// Whether to repaint the view and provide the platform's tap feedback.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PointerResult {
    Idle,
    Changed,
    Tapped,
}

#[derive(Clone, Copy)]
enum Contact {
    Pressed(i32, i32),
    Dragging(i32, i32),
}

/// A single UI-thread session. The model stays opaque to both native shells.
pub struct MobileApp {
    vm: EmbeddedVm,
    update: ExportedFunction,
    view: ExportedFunction,
    model: Value,
    viewport: [i32; 2],
    frame: Vec<u8>,
    contact: Option<Contact>,
    supports_drag: bool,
}

impl MobileApp {
    /// Find exactly one module implementing the mobile contract and draw it.
    pub fn from_image(bytes: &[u8]) -> Result<Self, EmbedError> {
        let mut vm = mobile_vm()?;
        let report = vm.load_image_bytes(bytes)?;
        let mut candidates = report.loaded_modules.iter().filter(|name| {
            vm.session.module_interface(name).is_some_and(|iface| {
                ["viewport", "init", "update", "view"]
                    .iter()
                    .all(|export| iface.find(Namespace::Value, export).is_some())
            })
        });
        let (Some(module), None) = (candidates.next(), candidates.next()) else {
            return Err(EmbedError::HostError(
                "expected one module exporting viewport, init, update and view".into(),
            ));
        };
        let viewport = vm.lookup_export(module, "viewport")?;
        let init = vm.lookup_export(module, "init")?;
        let update = vm.lookup_export(module, "update")?;
        let view = vm.lookup_export(module, "view")?;

        // Validate even the functions we won't call until the first tap.
        let model_type = init.return_type();
        let normalize = |ty: &Type| normalize_type(ty, &vm.session.modules);
        let commands = Type::app(
            Type::con("Prelude", "List"),
            Type::con("Vm.Canvas", "Command"),
        );
        require_pure(&vm, &[&viewport, &init, &update, &view])?;
        if !matches!(update.param_types(), [event, model]
                if normalize(event) == Type::con("Vm.Touch", "Touch") && &normalize(model) == model_type)
            || update.return_type() != model_type
            || !matches!(view.param_types(), [model] if &normalize(model) == model_type)
            || view.return_type() != &commands
        {
            return Err(EmbedError::HostError(format!(
                "{module} must export init : Unit -> Model, update : Touch -> Model -> Model and view : Model -> List Command"
            )));
        }
        let dimensions = call(&mut vm, &viewport, &[Value::Unit])?;
        let Some([Value::Int(width), Value::Int(height)]) = dimensions.as_tuple() else {
            return Err(EmbedError::HostError(
                "viewport must return (Int, Int)".into(),
            ));
        };
        if *width <= 0 || *height <= 0 {
            return Err(EmbedError::HostError(
                "viewport dimensions must be positive".into(),
            ));
        }
        let viewport = [*width, *height];
        let model = call(&mut vm, &init, &[Value::Unit])?;
        let frame = render(&mut vm, &view, &model, viewport)?;
        // Images compiled with the original Vm.Touch only know Tap.
        let supports_drag = vm
            .session
            .module_interface("Vm.Touch")
            .is_some_and(|iface| iface.find(Namespace::Constructor, "DragStart").is_some());
        Ok(Self {
            vm,
            update,
            view,
            model,
            viewport,
            frame,
            contact: None,
            supports_drag,
        })
    }

    fn contains(&self, x: i32, y: i32) -> bool {
        (0..self.viewport[0]).contains(&x) && (0..self.viewport[1]).contains(&y)
    }

    /// Interpret a single contact. Crossing the drag threshold consumes the
    /// tap, even if the pointer later returns to its starting position.
    pub fn pointer(
        &mut self,
        phase: PointerPhase,
        x: i32,
        y: i32,
    ) -> Result<PointerResult, EmbedError> {
        use PointerPhase::{Cancel, Down, Up};
        use PointerResult::{Changed, Idle, Tapped};

        let inside = self.contains(x, y);
        let Some(contact) = self.contact else {
            if phase == Down && inside {
                self.contact = Some(Contact::Pressed(x, y));
            }
            return Ok(Idle);
        };
        if !inside || matches!(phase, Cancel | Down) {
            self.contact = None;
            if matches!(contact, Contact::Dragging(..)) {
                self.dispatch(Value::variant("Vm.Touch.Touch.DragCancel", vec![]), None)?;
                return Ok(Changed);
            }
            return Ok(Idle);
        }

        let start = match contact {
            Contact::Pressed(px, py) => {
                // Both points are in bounds. Widen before squaring for large viewports.
                let dx = i64::from(x - px);
                let dy = i64::from(y - py);
                if dx * dx + dy * dy < 8 * 8 {
                    if phase != Up {
                        return Ok(Idle);
                    }
                    self.contact = None;
                    self.tap(x, y)?;
                    return Ok(Tapped);
                }
                self.contact = None;
                if !self.supports_drag {
                    return Ok(Idle);
                }
                Some(touch("Vm.Touch.Touch.DragStart", px, py))
            }
            Contact::Dragging(px, py) => {
                if phase != Up && (x, y) == (px, py) {
                    return Ok(Idle);
                }
                None
            }
        };
        let tag = if phase == Up {
            self.contact = None;
            "Vm.Touch.Touch.DragEnd"
        } else {
            "Vm.Touch.Touch.DragMove"
        };
        self.dispatch(touch(tag, x, y), start)?;
        if phase != Up {
            self.contact = Some(Contact::Dragging(x, y));
        }
        Ok(Changed)
    }

    /// Deliver one logical tap. A failed update or render leaves the previous
    /// model and frame together. Redrawing the same frame never enters the VM.
    pub fn tap(&mut self, x: i32, y: i32) -> Result<(), EmbedError> {
        if !self.contains(x, y) {
            return Ok(());
        }
        self.dispatch(touch("Vm.Touch.Touch.Tap", x, y), None)
    }

    // The first drag sample includes the original press. Run both updates
    // atomically and build only one frame, including for a down/up swipe.
    fn dispatch(&mut self, event: Value, start: Option<Value>) -> Result<(), EmbedError> {
        let (first, second) = match start {
            Some(start) => (start, Some(event)),
            None => (event, None),
        };
        let args = [first, mem::replace(&mut self.model, Value::Unit)];
        let result = call(&mut self.vm, &self.update, &args);
        [_, self.model] = args;
        let mut next = result?;
        if let Some(second) = second {
            next = call(&mut self.vm, &self.update, &[second, next])?;
        }
        let frame = render(&mut self.vm, &self.view, &next, self.viewport)?;
        self.model = next;
        self.frame = frame;
        Ok(())
    }

    /// Packed drawing commands. See `flick_mobile_frame` in `flick_vm.h`.
    #[must_use]
    pub fn frame(&self) -> &[u8] {
        &self.frame
    }

    /// Configures a bounded per-drop work budget on the underlying VM heap.
    pub const fn set_drop_budget(&mut self, budget: Option<usize>) {
        self.vm.set_drop_budget(budget);
    }

    /// Returns the number of queued deferred drop items waiting to be drained.
    #[must_use]
    pub const fn pending_drop_count(&self) -> usize {
        self.vm.pending_drop_count()
    }

    /// Drains up to `budget` queued deferred drop items between frames.
    pub fn drain_drops(&mut self, budget: usize) -> Result<usize, EmbedError> {
        self.vm.drain_drops(budget)
    }
}

fn touch(tag: &str, x: i32, y: i32) -> Value {
    Value::variant(tag, vec![Value::Int(x), Value::Int(y)])
}

pub(super) fn mobile_vm() -> Result<EmbeddedVm, EmbedError> {
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.session
        .set_runtime(Runtime::select(Distribution::Mobile).map_err(EmbedError::HostError)?);
    Ok(vm)
}

pub(super) fn require_pure(
    vm: &EmbeddedVm,
    exports: &[&ExportedFunction],
) -> Result<(), EmbedError> {
    let normalize = |ty: &Type| normalize_type(ty, &vm.session.modules);
    // A curried export may perform effects even if its result isn't an Eff.
    for export in exports {
        let mut ty = normalize(&export.scheme);
        while let Type::Fun {
            effects: None,
            result,
            ..
        } = ty
        {
            ty = normalize(&result);
        }
        if matches!(ty, Type::Fun { .. }) || export.returns_eff() {
            return Err(EmbedError::HostError(format!(
                "{}.{} must be a pure function",
                export.module, export.name
            )));
        }
    }
    Ok(())
}

pub(super) fn call(
    vm: &mut EmbeddedVm,
    export: &ExportedFunction,
    args: &[Value],
) -> Result<Value, EmbedError> {
    match vm.call(export, args)? {
        CallOutcome::Returned(value) => Ok(value),
        CallOutcome::LimitExceeded(limit) => Err(EmbedError::LimitExceeded(limit)),
        CallOutcome::CapabilityDenied {
            capability,
            binding,
        } => Err(EmbedError::CapabilityDenied {
            capability,
            binding,
        }),
        CallOutcome::Fault(message) => Err(EmbedError::Vm(message)),
        CallOutcome::TypedError(_) => Err(EmbedError::HostError(format!(
            "{}.{} returned an unhandled error",
            export.module, export.name
        ))),
    }
}

fn render(
    vm: &mut EmbeddedVm,
    view: &ExportedFunction,
    model: &Value,
    viewport: [i32; 2],
) -> Result<Vec<u8>, EmbedError> {
    let Value::List(commands) = call(vm, view, slice::from_ref(model))? else {
        return Err(EmbedError::HostError(
            "view must return a list of canvas commands".into(),
        ));
    };
    let mut frame = Vec::with_capacity(8 + commands.len() * 32);
    for word in viewport {
        frame.extend_from_slice(&word.to_le_bytes());
    }
    for command in &commands {
        encode(&mut frame, command)?;
    }
    Ok(frame)
}

// Encode each value directly, without allocating owned C handles for the
// command or its fields. Text can include NUL and start at any byte offset.
fn encode(frame: &mut Vec<u8>, command: &Value) -> Result<(), EmbedError> {
    use Value::{Int, Variant};
    let invalid = || EmbedError::HostError("invalid Vm.Canvas command".into());
    let Variant { tag, fields } = command else {
        return Err(invalid());
    };
    let mut text = "";
    let words = match (tag.as_str(), fields.as_slice()) {
        ("Vm.Canvas.Command.Disk", [Int(x), Int(y), Int(r), Int(c)]) if *r >= 0 => {
            [0, *x, *y, *r, 0, 0, *c]
        }
        ("Vm.Canvas.Command.Ring", [Int(x), Int(y), Int(r), Int(w), Int(c)])
            if *r >= 0 && *w > 0 =>
        {
            [1, *x, *y, *r, 0, *w, *c]
        }
        ("Vm.Canvas.Command.Line", [Int(x), Int(y), Int(a), Int(b), Int(w), Int(c)]) if *w > 0 => {
            [2, *x, *y, *a, *b, *w, *c]
        }
        ("Vm.Canvas.Command.Box", [Int(x), Int(y), Int(w), Int(h), Int(r), Int(c)])
            if *w >= 0 && *h >= 0 && *r >= 0 =>
        {
            [3, *x, *y, *w, *h, *r, *c]
        }
        (
            "Vm.Canvas.Command.Label",
            [
                Int(x),
                Int(y),
                Int(size),
                Variant {
                    tag: font,
                    fields: args,
                },
                Int(c),
                Value::String(label),
            ],
        ) if *size > 0 && args.is_empty() => {
            let style = match font.as_str() {
                "Vm.Canvas.Font.Regular" => 0,
                "Vm.Canvas.Font.Bold" => 1,
                "Vm.Canvas.Font.SerifBold" => 2,
                _ => return Err(invalid()),
            };
            text = label;
            [4, *x, *y, *size, style, 0, *c]
        }
        ("Vm.Canvas.Command.Sky", [Int(y), Int(end), Int(color), Int(rgb)]) => {
            [5, 0, *y, 0, *end, *rgb, *color]
        }
        ("Vm.Canvas.Command.Glow", [Int(x), Int(y), Int(r), Int(c)]) if *r > 0 => {
            [6, *x, *y, *r, 0, 0, *c]
        }
        _ => return Err(invalid()),
    };
    let len = i32::try_from(text.len()).map_err(|_| invalid())?;
    for word in words.into_iter().chain([len]) {
        frame.extend_from_slice(&word.to_le_bytes());
    }
    frame.extend_from_slice(text.as_bytes());
    Ok(())
}
