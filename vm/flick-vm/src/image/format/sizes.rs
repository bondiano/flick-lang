//! How the bytes of an image file are divided between its sections.

use super::{
    TAG_GLOBALS, TAG_HEAP, TAG_INTERFACES, TAG_MANIFEST, TAG_MEMORY_IR, TAG_MEMORY_IR_DIGEST,
    TAG_REPL_META, TAG_REQUIREMENTS, TAG_VM_PLUGINS, parse_header, parse_section_directory,
};
use crate::image::{ImageError, PreparedImage, prepared};

const NAMES: [(&str, u32); TAG_VM_PLUGINS as usize] = [
    ("manifest", TAG_MANIFEST),
    ("interfaces", TAG_INTERFACES),
    ("code", TAG_MEMORY_IR),
    ("code digest", TAG_MEMORY_IR_DIGEST),
    ("globals", TAG_GLOBALS),
    ("initial heap", TAG_HEAP),
    ("session", TAG_REPL_META),
    ("requirements", TAG_REQUIREMENTS),
    ("plugins", TAG_VM_PLUGINS),
];

/// The parts of a file by name, with their sizes in bytes.
pub type Parts = Vec<(&'static str, u64)>;

/// The parts of the image file `bytes` with their sizes, whose sum is the size
/// of the file. Sections that the image does not have are left out.
pub fn image_parts(bytes: &[u8]) -> Result<Parts, ImageError> {
    if PreparedImage::is_one(bytes) {
        return prepared::parts(bytes);
    }
    let (_, _, count) = parse_header(bytes)?;
    let sections = parse_section_directory(bytes, count)?;
    let sizes = NAMES.iter().filter_map(|&(name, tag)| {
        let section = sections[tag as usize]?;
        Some((name, section.len() as u64))
    });
    let mut parts: Parts = sizes.collect();
    let sections: u64 = parts.iter().map(|(_, bytes)| bytes).sum();
    parts.insert(0, ("header", bytes.len() as u64 - sections));
    Ok(parts)
}
