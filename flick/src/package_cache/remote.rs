//! A read-only replica of pinned checked packages. The operator pins the
//! catalog independently of the object service. An object alone grants no
//! authority to associate its contents with a compilation action.

use std::collections::BTreeMap;
use std::env;
use std::fs::File;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use flick_core::ir::identity::{DirectoryHost, LayeredHost};
use flick_core::project::{CachedModule, store};
use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::objects::Objects;
use super::packages::{Entry, bounded_read};
use super::server::{HttpHost, agent, plain_endpoint};
use crate::fetch;

const CATALOG_LIMIT: usize = 1 << 20;
const PROTOCOL: &str = "flick-checked-package-catalog-v2";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Policy {
    endpoint: String,
    namespace: String,
    builder: String,
    catalog_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Catalog {
    protocol: String,
    namespace: String,
    builder: String,
    compiler_sha256: String,
    entries: Vec<Entry>,
}

pub(super) struct Remote {
    policy: Policy,
    compiler: String,
    pub(super) scope: String,
    offline: bool,
    actions: OnceLock<Option<BTreeMap<String, Entry>>>,
    agent: ureq::Agent,
    /// The objects kept for this policy, with the replica behind them.
    pub(super) objects: Objects<LayeredHost<DirectoryHost, HttpHost>>,
}

/// Where what this policy trusts is kept in the cache directory `root`.
pub(super) fn scoped(root: &Path, scope: &str) -> PathBuf {
    root.join("package-trust").join(scope)
}

fn is_digest(text: &str) -> bool {
    text.len() == 64 && (text.bytes()).all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

impl Remote {
    pub(super) fn configured(offline: bool) -> Option<Self> {
        let path = PathBuf::from(env::var_os("FLICK_PACKAGE_CACHE_POLICY")?);
        if !path.is_absolute() {
            return None;
        }
        let policy: Policy = serde_json::from_slice(&bounded_read(&path, 8192)?).ok()?;
        if policy.namespace.is_empty()
            || policy.builder.is_empty()
            || !is_digest(&policy.catalog_sha256)
        {
            return None;
        }
        let agent = agent();
        if !plain_endpoint(&agent, &policy.endpoint) {
            return None;
        }
        let compiler = compiler_digest()?;
        let mut hash = Sha256::new();
        for part in [
            &policy.namespace,
            &policy.builder,
            &policy.catalog_sha256,
            &compiler,
        ] {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part.as_bytes());
        }
        let scope = fetch::hex(&hash.finalize());
        let base = policy.endpoint.trim_end_matches('/').to_owned();
        let replica = HttpHost::new(base, None, agent.clone());
        let kept = DirectoryHost::new(&scoped(&store::cache_dir()?, &scope));
        let objects = LayeredHost::new(kept, Some(replica), Vec::new());
        Some(Self {
            objects: Objects::of(objects, Arc::default()),
            policy,
            compiler,
            scope,
            offline,
            actions: OnceLock::new(),
            agent,
        })
    }

    fn fetch(&self, name: &str, limit: usize) -> Option<Vec<u8>> {
        if self.offline {
            return None;
        }
        let url = format!("{}/{name}", self.policy.endpoint.trim_end_matches('/'));
        let result = self.agent.get(&url).call().ok()?;
        if result.status() != 200 {
            return None;
        }
        let mut bytes = Vec::new();
        result
            .into_reader()
            .take(limit as u64 + 1)
            .read_to_end(&mut bytes)
            .ok()?;
        (bytes.len() <= limit).then_some(bytes)
    }

    fn catalog(&self) -> Option<BTreeMap<String, Entry>> {
        let bytes = self.fetch("catalog.json", CATALOG_LIMIT)?;
        if fetch::hex(&Sha256::digest(&bytes)) != self.policy.catalog_sha256 {
            return None;
        }
        let catalog: Catalog = serde_json::from_slice(&bytes).ok()?;
        if catalog.protocol != PROTOCOL
            || catalog.namespace != self.policy.namespace
            || catalog.builder != self.policy.builder
            || catalog.compiler_sha256 != self.compiler
        {
            return None;
        }
        let mut entries = BTreeMap::new();
        for entry in catalog.entries {
            if !entry
                .action
                .strip_prefix("locked-v1-")
                .is_some_and(is_digest)
                || !entry.is_valid()
                || entries.insert(entry.action.clone(), entry).is_some()
            {
                return None;
            }
        }
        Some(entries)
    }

    /// The modules of the package that the catalog names for `action`, whose
    /// record then is at `index` as if they were checked here.
    pub(super) fn load(&self, index: &Path, action: &str) -> Option<Vec<CachedModule>> {
        if !action.starts_with("locked-v1-") {
            return None;
        }
        let entry = (self.actions.get_or_init(|| self.catalog()).as_ref()?).get(action)?;
        let modules = entry.read(&self.objects)?;
        // a cache that cannot be written still uses what it was given
        let _ = entry.clone().write(index);
        Some(modules)
    }
}

fn compiler_digest() -> Option<String> {
    let mut hash = Sha256::new();
    let mut file = File::open(env::current_exe().ok()?).ok()?;
    io::copy(&mut file, &mut hash).ok()?;
    Some(fetch::hex(&hash.finalize()))
}
