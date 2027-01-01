use std::collections::HashSet;
use std::iter::successors;

#[cfg(feature = "portable-unicode-paths")]
use caseless::Caseless;
#[cfg(feature = "portable-unicode-paths")]
use unicode_normalization::UnicodeNormalization;

use super::{Limits, string};

/// Validate a portable relative path and return its canonical collision key.
#[cfg(feature = "portable-unicode-paths")]
fn canonical_key(path: &str, limits: Limits) -> Result<String, String> {
    string(path, limits)?;
    if path.is_empty()
        || path
            .chars()
            .any(|c| c.is_control() || matches!(c, '\\' | ':' | '<' | '>' | '"' | '|' | '?' | '*'))
        || !path.is_ascii() && !path.nfc().eq(path.chars())
    {
        return Err(format!("invalid backend output path `{path}`"));
    }
    for part in path.split('/') {
        // ext4 permits 255 bytes; HFS+ stores up to 255 decomposed UTF-16 units.
        // https://kernel.org/doc/html/latest/filesystems/ext4/directory.html
        // https://developer.apple.com/library/archive/technotes/tn/tn1150.html
        if part.len() > 255
            || !part.is_ascii() && part.nfd().map(char::len_utf16).sum::<usize>() > 255
        {
            return Err(format!(
                "backend output path component exceeds its portable length: `{path}`"
            ));
        }
        let base = part
            .split('.')
            .next()
            .unwrap_or_default()
            .trim_end_matches(' ')
            .to_ascii_uppercase();
        // Windows also reserves the ISO-8859-1 superscript device digits:
        // https://learn.microsoft.com/windows/win32/fileio/naming-a-file
        let device_digit = base
            .strip_prefix("COM")
            .or_else(|| base.strip_prefix("LPT"));
        let reserved = matches!(
            base.as_str(),
            "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$"
        ) || device_digit.is_some_and(|digit| {
            matches!(
                digit,
                "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" | "¹" | "²" | "³"
            )
        });
        if part.is_empty()
            || matches!(part, "." | "..")
            || part.ends_with(['.', ' '])
            || reserved
            || dos_short_name(part)
        {
            return Err(format!("invalid backend output path `{path}`"));
        }
    }
    if path.is_ascii() {
        return Ok(path.to_ascii_lowercase());
    }
    // Conservatively combine Unicode caseless matching with Windows'
    // uppercase aliases (including dotless i). Normalize after folding too.
    // https://www.unicode.org/faq/casemap_charprop.html
    let key: String = path
        .nfd()
        .flat_map(char::to_uppercase)
        .default_case_fold()
        .nfd()
        .filter(|c| !hfs_ignorable(*c))
        .collect();
    for part in key.split('/') {
        if part.is_empty() || matches!(part, "." | "..") {
            return Err(format!("invalid backend output path `{path}`"));
        }
    }
    Ok(key)
}

/// Validate an ASCII-only portable relative path and return its canonical
/// lowercase collision key when `portable-unicode-paths` is disabled.
#[cfg(not(feature = "portable-unicode-paths"))]
fn canonical_key(path: &str, limits: Limits) -> Result<String, String> {
    string(path, limits)?;
    if path.is_empty()
        || !path.is_ascii()
        || path.bytes().any(|b| {
            b.is_ascii_control()
                || matches!(b, b'\\' | b':' | b'<' | b'>' | b'"' | b'|' | b'?' | b'*')
        })
    {
        return Err(format!("invalid backend output path `{path}`"));
    }
    for part in path.split('/') {
        if part.len() > 255 {
            return Err(format!(
                "backend output path component exceeds its portable length: `{path}`"
            ));
        }
        let base = part
            .split('.')
            .next()
            .unwrap_or_default()
            .trim_end_matches(' ')
            .to_ascii_uppercase();
        let device_digit = base
            .strip_prefix("COM")
            .or_else(|| base.strip_prefix("LPT"));
        let reserved = matches!(
            base.as_str(),
            "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$"
        ) || device_digit.is_some_and(|digit| {
            matches!(digit, "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9")
        });
        if part.is_empty()
            || matches!(part, "." | "..")
            || part.ends_with(['.', ' '])
            || reserved
            || dos_short_name(part)
        {
            return Err(format!("invalid backend output path `{path}`"));
        }
    }
    Ok(path.to_ascii_lowercase())
}

/// The output paths of a build, by their collision keys.
#[derive(Default)]
pub(crate) struct Paths {
    files: HashSet<String>,
    /// The directories that hold them.
    dirs: HashSet<String>,
}

/// The directories around `key`, from the inner ones.
fn dirs(key: &str) -> impl Iterator<Item = &str> {
    successors(Some(key), |path| path.rsplit_once('/').map(|(dir, _)| dir)).skip(1)
}

impl Paths {
    fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// Whether `key` lies under one of the files.
    fn under_file(&self, key: &str) -> bool {
        // a directory that is known is no file, nor is one around it
        (dirs(key).take_while(|dir| !self.dirs.contains(*dir))).any(|dir| self.files.contains(dir))
    }

    fn taken(&self, key: &str) -> bool {
        self.files.contains(key) || self.dirs.contains(key)
    }

    /// A portable relative path, with no aliases on Windows or normalization
    /// aliases on macOS. Directory/file collisions are rejected as well.
    pub(crate) fn insert(&mut self, path: &str, limits: Limits) -> Result<(), String> {
        let key = canonical_key(path, limits)?;
        if self.under_file(&key) {
            return Err(format!(
                "backend output path collides with a file: `{path}`"
            ));
        }
        if self.taken(&key) {
            return Err(format!(
                "duplicate or colliding backend output path `{path}`"
            ));
        }
        for dir in dirs(&key) {
            if self.dirs.contains(dir) {
                break;
            }
            self.dirs.insert(dir.to_owned());
        }
        self.files.insert(key);
        Ok(())
    }
}

/// Reject an output path that equals, aliases, or collides as a file/directory
/// prefix with an unowned module's declared layout path.
pub(crate) fn check_unowned(path: &str, unowned: &Paths, limits: Limits) -> Result<(), String> {
    if unowned.is_empty() {
        return Ok(());
    }
    let key = canonical_key(path, limits)?;
    if unowned.under_file(&key) || unowned.taken(&key) {
        return Err(format!(
            "backend output path `{path}` violates declared module layout ownership"
        ));
    }
    Ok(())
}

/// The 16 formatting characters ignored by TN1150's `FastUnicodeCompare`.
/// <https://developer.apple.com/library/archive/technotes/tn/tn1150.html>
#[cfg(feature = "portable-unicode-paths")]
fn hfs_ignorable(character: char) -> bool {
    matches!(character, '\u{200c}'..='\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{206a}'..='\u{206f}' | '\u{feff}')
}

/// NTFS may assign these 8.3 aliases to otherwise unrelated long names.
fn dos_short_name(part: &str) -> bool {
    let (stem, extension) = part.split_once('.').unwrap_or((part, ""));
    let Some((_, digits)) = stem.rsplit_once('~') else {
        return false;
    };
    stem.encode_utf16().count() <= 8
        && extension.encode_utf16().count() <= 3
        && !digits.is_empty()
        && digits.bytes().all(|byte| byte.is_ascii_digit())
}
