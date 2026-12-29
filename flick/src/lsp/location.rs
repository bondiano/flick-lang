//! Where a declaration is, in LSP terms. A built-in module has no file of
//! its own: an editor gets a read-only copy to open.

use std::collections::hash_map::DefaultHasher;
use std::fs;
use std::hash::{Hash, Hasher};
use std::io;
use std::path::{Path, PathBuf};
use std::process;

use flick_core::ide::{Location, Target};
use flick_core::types::builtin_sources;
use serde_json::json;

use super::requests::{REQUEST_FAILED, Reply};
use super::{BUILTIN_DIR, Snapshot, protocol};

/// An LSP location of a declaration; `writes` the copy of a built-in module
/// it is in.
pub(super) fn location(snapshot: &Snapshot, l: &Location, writes: bool) -> Reply {
    let path;
    let text;
    let (path, text) = match &l.target {
        Target::File(f) => {
            let source = snapshot.sources.get(*f);
            (Path::new(&source.path), source.text.as_str())
        }
        Target::Builtin(module) => {
            let text = builtin_sources()
                .iter()
                .find(|(n, _)| n == module)
                .map(|(_, text)| *text)
                .ok_or((REQUEST_FAILED, format!("no built-in module `{module}`")))?;
            path = builtin_path(module, text);
            if writes {
                write_builtin(&path, text).map_err(|e| {
                    (
                        REQUEST_FAILED,
                        format!("cannot open built-in `{module}`: {e}"),
                    )
                })?;
            }
            (path.as_path(), text)
        }
        Target::Path(p) => {
            text = fs::read_to_string(p).map_err(|e| (REQUEST_FAILED, e.to_string()))?;
            (p.as_path(), text.as_str())
        }
    };
    Ok(json!({ "uri": protocol::uri_of(path), "range": protocol::range(text, l.start, l.end) }))
}

/// Content-addressed sources stay valid across server/compiler restarts.
fn builtin_path(module: &str, text: &str) -> PathBuf {
    let mut hash = DefaultHasher::new();
    text.hash(&mut hash);
    BUILTIN_DIR
        .join(format!("{:016x}", hash.finish()))
        .join(module.replace('.', "/"))
        .with_extension("fl")
}

fn write_builtin(path: &Path, text: &str) -> io::Result<()> {
    if fs::read_to_string(path).is_ok_and(|old| old == text) {
        return Ok(());
    }
    fs::create_dir_all(path.parent().expect("source directory"))?;
    let pending = path.with_extension(format!("{}.tmp", process::id()));
    fs::write(&pending, text)?;
    let mut permissions = fs::metadata(&pending)?.permissions();
    permissions.set_readonly(true);
    fs::set_permissions(&pending, permissions)?;
    fs::rename(&pending, path)
}
