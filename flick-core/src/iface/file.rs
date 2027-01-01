//! The `.iface` file of an interface: its versions, writing and reading.

#[cfg(feature = "native-project")]
use std::borrow::Cow;
#[cfg(feature = "native-project")]
use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

#[cfg(feature = "native-project")]
use super::{Abi, MachineModel, Target};
use super::{IFACE_VERSION, Interface, closed, support};

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
struct File<I> {
    iface_version: u32,
    /// Version of the compiler that wrote the file.
    compiler: String,
    #[serde(flatten)]
    interface: I,
}

/// The file contents for people: pretty JSON with a trailing newline.
pub fn write(interface: &Interface) -> Result<String, String> {
    written(interface, serde_json::to_string_pretty)
}

/// The file contents as a build writes them: the same JSON in one line, a
/// third of the size.
pub fn write_compact(interface: &Interface) -> Result<String, String> {
    written(interface, serde_json::to_string)
}

fn written<'a>(
    interface: &'a Interface,
    json: impl FnOnce(&File<&'a Interface>) -> serde_json::Result<String>,
) -> Result<String, String> {
    let file = File {
        iface_version: IFACE_VERSION,
        compiler: crate::VERSION.to_owned(),
        interface,
    };
    let mut json = json(&file).map_err(|error| publication_error(interface, &error))?;
    json.push('\n');
    Ok(json)
}

/// What a build adds to the interface a check found: the last fields of its
/// file.
#[cfg(feature = "native-project")]
#[derive(Serialize)]
pub(crate) struct Built<'a> {
    pub(crate) abi: Cow<'a, Abi>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub(crate) dependencies: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) source: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) targets: Vec<Target>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) machines: Vec<MachineModel>,
}

#[cfg(feature = "native-project")]
impl Built<'_> {
    /// `checked` as the build publishes it.
    pub(crate) fn interface(&self, checked: &Interface) -> Interface {
        Interface {
            abi: Some((*self.abi).clone()),
            dependencies: self.dependencies.clone(),
            source: self.source.clone(),
            targets: self.targets.clone(),
            machines: self.machines.clone(),
            ..checked.clone()
        }
    }

    /// What [`write_compact`] gives for the published interface, from the
    /// JSON of the checked one, which has none of these fields.
    pub(crate) fn file(&self, checked: &str) -> Result<String, String> {
        let file = File {
            iface_version: IFACE_VERSION,
            compiler: crate::VERSION.to_owned(),
            interface: BTreeMap::<&str, &str>::new(),
        };
        let head = serde_json::to_string(&file).map_err(|error| error.to_string())?;
        let tail = serde_json::to_string(self).map_err(|error| error.to_string())?;
        let parts = [&*head, checked, &*tail].map(|object| &object[1..object.len() - 1]);
        Ok(format!("{{{}}}\n", parts.join(",")))
    }
}

/// The serializers enforce the wire projection as they write it. Walk the
/// types with the recovery predicates only on failure, to name the bad entry.
pub(super) fn publication_error(interface: &Interface, error: &serde_json::Error) -> String {
    let field =
        closed::open_field(interface).map_or_else(String::new, |field| format!(" ({field})"));
    format!(
        "cannot publish interface for `{}`{field}: {error}",
        interface.module
    )
}

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
struct FileHeader {
    iface_version: u32,
    #[serde(default)]
    compiler: Option<String>,
}

fn check_header(iface_version: u32, compiler: Option<&str>) -> Result<(), String> {
    if iface_version != IFACE_VERSION {
        return Err(format!(
            "`iface-version` {iface_version} is not supported; this compiler reads {IFACE_VERSION}"
        ));
    }
    if let Some(compiler) = compiler
        && compiler != crate::VERSION
    {
        return Err(format!(
            "it was written by flick {compiler}, this is flick {}",
            crate::VERSION
        ));
    }
    Ok(())
}

/// Reads the interface of `module`; `Err` explains why the file is unusable.
pub fn read(bytes: &[u8], module: &str) -> Result<Interface, String> {
    let file: File<Interface> = match serde_json::from_slice(bytes) {
        Ok(file) => file,
        Err(error) => {
            if let Ok(header) = serde_json::from_slice::<FileHeader>(bytes) {
                check_header(header.iface_version, header.compiler.as_deref())?;
            }
            return Err(error.to_string());
        }
    };
    check_header(file.iface_version, Some(file.compiler.as_str()))?;
    if file.interface.module != module {
        return Err(format!(
            "it describes `{}`, not `{module}`",
            file.interface.module
        ));
    }
    if let Some(abi) = &file.interface.abi {
        for value in &abi.values {
            for evidence in &value.memory {
                evidence.validate(&evidence.operation).map_err(|why| {
                    format!("invalid memory requirement on '{}': {why}", value.name)
                })?;
            }
            #[cfg(not(slim))]
            if let Some(ownership) = &value.ownership {
                ownership.validate_shape().map_err(|why| {
                    format!("invalid ownership summary on '{}': {why}", value.name)
                })?;
            }
        }
    }
    support::validate(&file.interface)?;
    Ok(file.interface)
}
