//! Flat `Deserialize` implementation for [`Export`] without `#[serde(flatten)]`,
//! keeping the `.iface` JSON schema identical while avoiding
//! `serde::private::de::FlatMapDeserializer` on `wasm32`.

use serde::{Deserialize, Deserializer};

use super::{Decl, Entity, Export, Namespace, Type, TypeDef};

#[derive(Deserialize)]
struct RawExport {
    module: String,
    namespace: Namespace,
    name: String,
    decl: Decl,
    #[serde(default)]
    parent: Option<String>,
    #[serde(rename = "type", default)]
    scheme: Option<Type>,
    #[serde(default)]
    definition: Option<Box<TypeDef>>,
    #[serde(default)]
    blocked: Option<String>,
    #[serde(default)]
    at: Option<[u32; 2]>,
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(default)]
    via: Vec<String>,
}

impl<'de> Deserialize<'de> for Export {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = RawExport::deserialize(deserializer)?;
        Ok(Self {
            entity: Entity {
                module: raw.module,
                namespace: raw.namespace,
                name: raw.name,
            },
            decl: raw.decl,
            parent: raw.parent,
            scheme: raw.scheme,
            definition: raw.definition,
            blocked: raw.blocked,
            at: raw.at,
            #[cfg(not(target_arch = "wasm32"))]
            via: raw.via,
        })
    }
}
