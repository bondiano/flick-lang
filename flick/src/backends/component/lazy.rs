//! A pinned backend component that is read and loaded only when a build
//! calls it. A build that hits its cache takes the component's descriptor
//! and its answers about the project's packages from the store, keyed by
//! the component's digest and the exact input of each call, so it never
//! reads `component.wasm`: a component answers the same input the same way.

use std::fs::File;
use std::io::Read;
use std::num::NonZeroU64;
use std::path::PathBuf;
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use flick_backend::command::Dependency;
use flick_backend::host::{Budget, WasmBackend};
use flick_backend::{
    Backend, BackendPin, BuildRequest, BuildResult, CallTimings, CheckCall, Checked, Descriptor,
    Diagnostic, GenerateCall, Inputs, Limits, OptionValue, Packages, ProjectFile, Severity,
    TargetSupport,
};
use flick_core::project::store;
use sha2::{Digest, Sha256};

use super::super::{foreign, options, runtimes};
use crate::cache::verified;
use crate::{component, saved, timings};

/// The kind of a kept answer, which a checksum binds to its component and input.
const ANSWER_RECORD: &str = "backend-packages-cbor-v1";

/// The size past which a file is no answer of a component.
const ANSWER_LIMIT: usize = 256 << 20;

/// The directory of a backend's answers, in the one named by its digest.
const ANSWERS: &str = "packages";

/// How many answers of one backend are kept: each state of a project's files leaves one.
const KEPT_ANSWERS: usize = 256;

/// How many backends keep their answers: a new Flick brings new ones.
const KEPT_BACKENDS: usize = 8;

/// Where the bytes of a component are, until a call needs them.
pub(crate) enum Source {
    Bytes(Vec<u8>),
    File(PathBuf),
}

pub(crate) struct Lazy {
    pin: BackendPin,
    descriptor: Descriptor,
    source: Source,
    loaded: OnceLock<Result<Arc<WasmBackend>, String>>,
}

impl Lazy {
    /// The component of `pin` in `source`, described from the store when a
    /// component of this digest was described before, else loaded now.
    pub(crate) fn new(pin: BackendPin, source: Source) -> Result<Self, String> {
        let described = timings::timed("backend descriptor cache", || {
            options::read_descriptor(&pin.sha256)
        });
        let loaded = OnceLock::new();
        let descriptor = if let Some(descriptor) = described {
            descriptor
        } else {
            let backend = load(&pin, &source, None).map_err(|why| refusal(&pin, &why))?;
            let descriptor = backend.describe();
            options::save_descriptor(&pin.sha256, &descriptor);
            let _ = loaded.set(Ok(backend));
            descriptor
        };
        Ok(Self {
            pin,
            descriptor,
            source,
            loaded,
        })
    }

    pub(crate) fn descriptor(&self) -> &Descriptor {
        &self.descriptor
    }

    /// The loaded component: read, checked against its pin and compiled once.
    pub(crate) fn wasm(&self) -> Result<&Arc<WasmBackend>, String> {
        self.loaded
            .get_or_init(|| load(&self.pin, &self.source, Some(self.descriptor.clone())))
            .as_ref()
            .map_err(|why| refusal(&self.pin, why))
    }

    /// Whether the component is in memory already.
    pub(super) fn is_loaded(&self) -> bool {
        self.loaded.get().is_some()
    }

    /// A build can override fuel without changing any other user of this pin.
    pub(super) fn generator(
        self: &Arc<Self>,
        fuel: Option<NonZeroU64>,
    ) -> Result<Arc<dyn Backend>, Vec<Diagnostic>> {
        match fuel {
            Some(_) => Ok(Arc::new(self.for_build(fuel)?)),
            None => Ok(self.clone()),
        }
    }

    /// The loaded component for one build, with `fuel` for each of its
    /// generations.
    pub(super) fn for_build(
        &self,
        fuel: Option<NonZeroU64>,
    ) -> Result<WasmBackend, Vec<Diagnostic>> {
        let backend = self.wasm().map_err(Self::refused)?;
        Ok(fuel.map_or_else(
            || backend.for_build(),
            |fuel| backend.with_generation_fuel(fuel),
        ))
    }

    fn refused(why: String) -> Vec<Diagnostic> {
        vec![Diagnostic {
            code: "P013".into(),
            severity: Severity::Error,
            message: why,
            span: None,
            notes: vec![],
        }]
    }
}

/// Why the component of `pin` cannot answer, naming it.
fn refusal(pin: &BackendPin, why: &str) -> String {
    let id = &pin.identity;
    format!("backend {}@{}#{}: {why}", id.id, id.version, pin.sha256)
}

/// The component of `pin` in `source`: verified against its pin once and
/// compiled once a process (reusing a cached verified descriptor when present).
fn load(
    pin: &BackendPin,
    source: &Source,
    cached_descriptor: Option<Descriptor>,
) -> Result<Arc<WasmBackend>, String> {
    if let Some(loaded) = runtimes::find(pin) {
        return Ok(loaded);
    }
    let read;
    let bytes = match source {
        Source::Bytes(bytes) => bytes,
        Source::File(path) => {
            read = timings::timed("backend component read", || bounded(path))?;
            &read
        }
    };
    let started = timings::enabled().then(Instant::now);
    let (loaded, digest_took) = WasmBackend::load_with_descriptor(
        component::engine()?,
        pin.clone(),
        bytes,
        cached_descriptor,
        Budget::default(),
        component::cancellation()?.clone(),
    )?;
    if let Some(started) = started {
        let total = started.elapsed();
        timings::phase("backend component digest", digest_took);
        timings::phase(
            "backend component init (wasmtime load)",
            total.saturating_sub(digest_took),
        );
    }
    let loaded = Arc::new(loaded);
    runtimes::loaded(pin, &loaded);
    Ok(loaded)
}

/// The bytes of the component at `path`, within the artifact size limit.
fn bounded(path: &PathBuf) -> Result<Vec<u8>, String> {
    let limit = Limits::default().artifact_bytes;
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|f| {
            f.take(u64::try_from(limit).unwrap_or(u64::MAX) + 1)
                .read_to_end(&mut bytes)
        })
        .map_err(|e| format!("cannot read backend component: {e}"))?;
    if bytes.len() > limit {
        return Err("backend component exceeds its file size limit".into());
    }
    Ok(bytes)
}

/// The answer of the component of digest `sha256` to the `packages` call of
/// exactly this input, as its place among the kept files of backends.
fn answer_action(
    sha256: &str,
    files: &[ProjectFile],
    dependencies: &[Dependency],
    options: &[OptionValue],
) -> Option<String> {
    let key = answer_key(files, dependencies, options)?;
    Some(format!("{sha256}/{ANSWERS}/{key}"))
}

/// The SHA-256 of a `packages` input, every part framed by its length: the
/// file bytes are hashed as they are, never encoded on the way.
fn answer_key(
    files: &[ProjectFile],
    dependencies: &[Dependency],
    options: &[OptionValue],
) -> Option<String> {
    let mut rest = Vec::new();
    ciborium::into_writer(&(dependencies, options), &mut rest).ok()?;
    let mut hash = Sha256::new();
    let mut part = |bytes: &[u8]| {
        hash.update(u64::try_from(bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
        hash.update(bytes);
    };
    part(&rest);
    for file in files {
        part(file.path.as_bytes());
        part(file.real.as_bytes());
        part(&file.bytes);
    }
    Some(format!("{:x}", hash.finalize()))
}

impl Backend for Lazy {
    fn loaded_pin(&self) -> Option<&BackendPin> {
        Some(&self.pin)
    }

    fn check_cancelled(&self) -> Result<(), Vec<flick_backend::Diagnostic>> {
        match self.loaded.get() {
            Some(Ok(backend)) => backend.check_cancelled(),
            _ => Ok(()),
        }
    }

    fn last_call_timings(&self) -> Option<CallTimings> {
        self.loaded.get()?.as_ref().ok()?.last_call_timings()
    }

    fn describe(&self) -> Descriptor {
        self.descriptor.clone()
    }

    fn check_target(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        let backend = self.wasm().map_err(Self::refused)?;
        backend.check_target(request, inputs)
    }

    fn generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        let backend = self.wasm().map_err(Self::refused)?;
        backend.generate(request, inputs)
    }

    fn generate_twice(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> (GenerateCall, Option<GenerateCall>) {
        match self.wasm() {
            Ok(backend) => backend.generate_twice(request, inputs),
            Err(why) => {
                let failed = GenerateCall {
                    outcome: Err(Self::refused(why)),
                    took: Duration::ZERO,
                    parts: None,
                };
                (failed, None)
            }
        }
    }

    fn check_and_generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
        replay: bool,
    ) -> Checked {
        match self.wasm() {
            Ok(backend) => backend.check_and_generate(request, inputs, replay),
            Err(why) => Checked {
                check: CheckCall {
                    outcome: Err(Self::refused(why)),
                    took: Duration::ZERO,
                    parts: None,
                },
                generated: None,
                generation: Duration::ZERO,
            },
        }
    }

    fn package_files(&self) -> Vec<String> {
        if let Some(patterns) = foreign::cached(&self.pin.sha256) {
            return patterns;
        }
        (self.wasm().ok())
            .and_then(|backend| foreign::package_patterns(&self.pin, backend))
            .unwrap_or_default()
    }

    fn packages(
        &self,
        files: &[ProjectFile],
        dependencies: &[Dependency],
        options: &[OptionValue],
    ) -> Packages {
        let entry = answer_action(&self.pin.sha256, files, dependencies, options)
            .and_then(|action| Some((store::store_dir()?.join("backends").join(&action), action)));
        let kept = (entry.as_ref())
            .and_then(|(path, action)| verified::read(path, ANSWER_RECORD, action, ANSWER_LIMIT))
            .and_then(|bytes| ciborium::from_reader::<Packages, _>(bytes.as_slice()).ok());
        if let Some(answer) = kept {
            return answer;
        }
        let answer = match self
            .wasm()
            .and_then(|b| b.try_packages(files, dependencies, options))
        {
            Ok(answer) => answer,
            Err(why) => {
                return Packages {
                    name: None,
                    version: None,
                    declared: Vec::new(),
                    sources: Vec::new(),
                    runtime: Vec::new(),
                    inputs: Vec::new(),
                    diagnostics: Self::refused(why),
                    needs: Vec::new(),
                };
            }
        };
        let mut bytes = Vec::new();
        if let Some((path, action)) = entry
            && ciborium::into_writer(&answer, &mut bytes).is_ok()
        {
            // a store that cannot be written only costs the next build a call
            let _ = verified::write(&path, ANSWER_RECORD, &action, bytes);
            if let Some(answers) = path.parent() {
                saved::keep_newest(answers, KEPT_ANSWERS);
            }
            if let Some(backends) = path.ancestors().nth(3) {
                saved::keep_newest_dirs(backends, ANSWERS, KEPT_BACKENDS);
            }
        }
        answer
    }
}

#[cfg(test)]
mod tests {
    use flick_backend::ProjectFile;

    use super::answer_key;

    fn file(path: &str, real: &str, bytes: &[u8]) -> ProjectFile {
        ProjectFile {
            path: path.into(),
            real: real.into(),
            bytes: bytes.to_vec(),
        }
    }

    #[test]
    fn the_answer_key_frames_each_part() {
        let key = |files: &[ProjectFile]| answer_key(files, &[], &[]).expect("a key");
        let one = key(&[file("ab", "/r", b"c")]);
        assert_eq!(one, key(&[file("ab", "/r", b"c")]));
        // the same bytes cut in other places are another input
        assert_ne!(one, key(&[file("a", "/r", b"bc")]));
        assert_ne!(one, key(&[file("ab", "/rc", b"")]));
    }
}
