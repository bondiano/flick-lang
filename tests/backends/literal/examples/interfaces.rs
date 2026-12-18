//! Component guest export wiring for `test/literal-interfaces`, the literal
//! fixture variant that declares `flick.interface@0.1.0` in its descriptor.
#![cfg(all(target_arch = "wasm32", not(feature = "guest")))]

use flick_backend::bindings::flick::backend::inputs;
use flick_backend::bindings::{Guest, export_component};
use flick_backend::command::Dependency;
use flick_backend::{
    Backend, BuildRequest, BuildResult, Descriptor, Diagnostic, InputError, Inputs, OptionValue,
    Packages, ProjectFile, TargetSupport,
};
use flick_test_backend::LiteralWithInterfaces;

struct Imports;
impl Inputs for Imports {
    fn read(&mut self, id: &str) -> Result<Vec<u8>, InputError> {
        inputs::read(id)
    }
}

struct Component;
impl Guest for Component {
    fn describe() -> Descriptor {
        LiteralWithInterfaces.describe()
    }
    fn check_target(request: BuildRequest) -> Result<TargetSupport, Vec<Diagnostic>> {
        LiteralWithInterfaces.check_target(&request, &mut Imports)
    }
    fn generate(request: BuildRequest) -> Result<BuildResult, Vec<Diagnostic>> {
        LiteralWithInterfaces.generate(&request, &mut Imports)
    }
    fn package_files() -> Vec<String> {
        LiteralWithInterfaces.package_files()
    }
    fn packages(
        files: Vec<ProjectFile>,
        dependencies: Vec<Dependency>,
        options: Vec<OptionValue>,
    ) -> Packages {
        LiteralWithInterfaces.packages(&files, &dependencies, &options)
    }
}

export_component!(Component);
flick_backend::export_commands!(Component, LiteralWithInterfaces);
