//! Verified user-wide pages, addressed by the selected backend and locked library.
use std::collections::BTreeMap;
use std::path::PathBuf;

use ciborium::Value;
use flick_backend_support::specialize::templates::MAX_TEMPLATE_BYTES;
use flick_core::project::store;

use super::verified;
use crate::timings;

const KIND: &str = "go-specialization-page-v1";

fn path(action: &str) -> Option<PathBuf> {
    if action.len() != 64 || !action.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    Some(store::cache_dir()?.join(KIND).join(action))
}

pub(crate) fn load(action: &str) -> Option<Vec<u8>> {
    verified::read(&path(action)?, KIND, action, MAX_TEMPLATE_BYTES)
}

pub(crate) fn publish(module: &str, action: &str, packet: &[u8]) {
    type Counts = BTreeMap<(String, String), (usize, usize)>;
    if packet.len() > MAX_TEMPLATE_BYTES + 65_536 {
        return;
    }
    let Ok((Value::Bytes(page), counts)) = ciborium::from_reader::<(Value, Counts), _>(packet)
    else {
        return;
    };
    if page.len() > MAX_TEMPLATE_BYTES {
        return;
    }
    let page_len = page.len();
    if counts.values().any(|&(_, built)| built != 0)
        && let Some(path) = path(action)
    {
        let _ = verified::write(&path, KIND, action, page);
    }
    if timings::enabled() {
        timings::bytes(&format!("Go templates for {module}"), page_len as u64);
        for ((def, key), (hits, builds)) in counts {
            timings::specialization(format!("{module}.{def}"), key, hits, builds);
        }
    }
}
