//! What a Go executable says about how it was built.

/// The build information starts here, on a boundary of 16 bytes.
const MAGIC: &[u8] = b"\xff Go buildinf:";
const HEADER: usize = 32;
/// The flag of the format since Go 1.18: the texts follow the header.
const INLINE: u8 = 2;

/// `go1.27.5 -trimpath=true CGO_ENABLED=0 …`: the version of Go and the
/// settings that decide its code.
pub(super) fn toolchain(bytes: &[u8]) -> Option<String> {
    let info = (bytes.chunks(16).enumerate())
        .find(|(_, chunk)| chunk.starts_with(MAGIC))
        .and_then(|(at, _)| bytes.get(at * 16..))?;
    if info.get(MAGIC.len() + 1)? & INLINE == 0 {
        return None;
    }
    let mut rest = info.get(HEADER..)?;
    let version = text(&mut rest)?;
    let module = text(&mut rest)?;
    // a marker of 16 bytes stands on either side of the text
    let module = module.get(16..module.len().checked_sub(16)?)?;
    let settings = (str::from_utf8(module).ok()?.lines())
        .filter_map(|line| line.strip_prefix("build\t"))
        // what a program finds at run time, and the same for every build of a version
        .filter(|setting| !setting.starts_with("DefaultGODEBUG="));
    let mut said = str::from_utf8(version).ok()?.to_owned();
    for setting in settings {
        said.push(' ');
        said.push_str(setting);
    }
    Some(said)
}

/// A text after its length.
fn text<'a>(bytes: &mut &'a [u8]) -> Option<&'a [u8]> {
    let length = usize::try_from(super::wasm::number(bytes)?).ok()?;
    let (text, rest) = bytes.split_at_checked(length)?;
    *bytes = rest;
    Some(text)
}
