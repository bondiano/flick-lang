//! A read-only replica of pinned checked packages. The operator pins the
//! catalog independently of the object service. An object alone grants no
//! authority to associate its contents with a compilation action.

use std::collections::BTreeMap;
use std::env;
use std::fs::File;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;

use flick_core::project::CachedModule;
use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::objects;
use crate::fetch;

const CATALOG_LIMIT: usize = 1 << 20;
const PROTOCOL: &str = "flick-checked-package-catalog-v1";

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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    action: String,
    object: String,
}

pub(super) struct Remote {
    policy: Policy,
    compiler: String,
    pub(super) scope: String,
    offline: bool,
    actions: OnceLock<Option<BTreeMap<String, String>>>,
    agent: ureq::Agent,
}

impl Remote {
    pub(super) fn configured(offline: bool) -> Option<Self> {
        let path = PathBuf::from(env::var_os("FLICK_PACKAGE_CACHE_POLICY")?);
        if !path.is_absolute() {
            return None;
        }
        let policy: Policy = serde_json::from_slice(&objects::bounded_read(&path, 8192)?).ok()?;
        if policy.namespace.is_empty()
            || policy.builder.is_empty()
            || !objects::is_digest(&policy.catalog_sha256)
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
        Some(Self {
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

    fn catalog(&self) -> Option<BTreeMap<String, String>> {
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
                .is_some_and(objects::is_digest)
                || !objects::is_digest(&entry.object)
                || entries.insert(entry.action, entry.object).is_some()
            {
                return None;
            }
        }
        Some(entries)
    }

    pub(super) fn load(&self, index: &Path, dir: &Path, action: &str) -> Option<Vec<CachedModule>> {
        if !action.starts_with("locked-v1-") {
            return None;
        }
        let actions = self.actions.get_or_init(|| self.catalog()).as_ref()?;
        let address = actions.get(action)?;
        let bytes = objects::bounded_read(&dir.join(address), objects::LIMIT)
            .filter(|payload| objects::address(payload) == *address)
            .or_else(|| self.fetch(&format!("objects/{address}"), objects::LIMIT))?;
        let modules = objects::decode(address, &bytes)?;
        // A read-only local cache can still consume an independently verified result.
        let _ = objects::publish(index, dir, action, address, &bytes);
        Some(modules)
    }
}

/// The agent of a remote cache: no redirects, and five seconds at most.
pub(crate) fn agent() -> ureq::Agent {
    ureq::AgentBuilder::new()
        .user_agent(concat!("flick/", env!("CARGO_PKG_VERSION")))
        .redirects(0)
        .timeout(Duration::from_secs(5))
        .build()
}

/// Whether `endpoint` is an HTTPS address, or HTTP on this machine, with no
/// credentials, query or fragment.
pub(crate) fn plain_endpoint(agent: &ureq::Agent, endpoint: &str) -> bool {
    let Ok(base) = agent.get(endpoint).request_url() else {
        return false;
    };
    let url = base.as_url();
    url.query().is_none()
        && url.fragment().is_none()
        && url.username().is_empty()
        && url.password().is_none()
        && (base.scheme() == "https" || (base.scheme() == "http" && base.host() == "127.0.0.1"))
}

fn compiler_digest() -> Option<String> {
    let mut hash = Sha256::new();
    let mut file = File::open(env::current_exe().ok()?).ok()?;
    io::copy(&mut file, &mut hash).ok()?;
    Some(fetch::hex(&hash.finalize()))
}

#[cfg(test)]
mod tests {
    use super::{agent, plain_endpoint};

    #[test]
    fn only_a_plain_https_or_local_http_endpoint_is_asked() {
        let agent = agent();
        for endpoint in ["https://cache.example.com/flick", "http://127.0.0.1:8080/"] {
            assert!(plain_endpoint(&agent, endpoint), "{endpoint}");
        }
        for endpoint in [
            "not a url",
            "http://cache.example.com/",
            "http://localhost:8080/",
            "ftp://cache.example.com/",
            "https://user:secret@cache.example.com/",
            "https://cache.example.com/?key=1",
            "https://cache.example.com/#part",
        ] {
            assert!(!plain_endpoint(&agent, endpoint), "{endpoint}");
        }
    }
}
