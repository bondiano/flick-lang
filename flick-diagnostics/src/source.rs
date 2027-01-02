//! Source files, UTF-8 byte spans and line index: diagnostics carry UTF-8 byte
//! ranges; editors convert them to their own position encoding.

use std::collections::HashMap;
use std::iter;
use std::sync::OnceLock;

pub use flick_ir::{FileId, Span};

use crate::diagnostics::{Diagnostic, codes};

#[derive(Debug)]
pub struct SourceFile {
    /// Display path; a string rather than `PathBuf` because the core also runs in wasm.
    pub path: String,
    pub text: String,
    /// Read off the text when someone asks for a line: most files of a run
    /// have nothing to show.
    line_starts: OnceLock<Vec<u32>>,
    digest: OnceLock<[u8; 16]>,
}

impl SourceFile {
    fn new(path: String, text: String) -> Self {
        SourceFile {
            path,
            text,
            line_starts: OnceLock::new(),
            digest: OnceLock::new(),
        }
    }

    /// The hash of the text, which `hash` gives the first time.
    pub fn digest(&self, hash: impl FnOnce(&str) -> [u8; 16]) -> [u8; 16] {
        *self.digest.get_or_init(|| hash(&self.text))
    }

    /// 0-based line and 0-based byte column of a byte offset.
    pub fn line_col(&self, pos: u32) -> (u32, u32) {
        let starts = self.line_starts();
        let line = starts.partition_point(|&s| s <= pos) - 1;
        (offset(line), pos - starts[line])
    }

    /// 0-based line and UTF-16 column of a byte offset, as an editor counts
    /// them: the line by the index, the column by reading only that line.
    pub fn utf16_position(&self, pos: u32) -> (u32, u32) {
        let mut byte = (pos as usize).min(self.text.len());
        while byte > 0 && !self.text.is_char_boundary(byte) {
            byte -= 1;
        }
        let pos = offset(byte);
        let (line, _) = self.line_col(pos);
        let start = self.line_starts()[line as usize] as usize;
        let units: usize = (self.text[start..byte].chars()).map(char::len_utf16).sum();
        (line, offset(units))
    }

    /// The offsets where the lines start, the first at 0.
    pub fn line_starts(&self) -> &[u32] {
        self.line_starts.get_or_init(|| {
            iter::once(0)
                .chain(self.text.match_indices('\n').map(|(i, _)| offset(i + 1)))
                .collect()
        })
    }

    /// Byte offset of the start of a 0-based line, if the line exists.
    pub fn line_start(&self, line: u32) -> Option<u32> {
        self.line_starts().get(line as usize).copied()
    }
}

#[derive(Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
    /// The file added last under each path.
    last: HashMap<String, FileId>,
}

impl SourceMap {
    pub fn add(&mut self, path: impl Into<String>, text: impl Into<String>) -> FileId {
        let (id, path) = (FileId::new(offset(self.files.len())), path.into());
        self.last.insert(path.clone(), id);
        self.files.push(SourceFile::new(path, text.into()));
        id
    }

    /// Adds raw file contents. Invalid UTF-8 is stored lossily so the snippet can
    /// still be shown, and reported as `FLICK-S001` at the first bad sequence.
    pub fn add_bytes(
        &mut self,
        path: impl Into<String>,
        bytes: Vec<u8>,
    ) -> (FileId, Option<Diagnostic>) {
        match String::from_utf8(bytes) {
            Ok(text) => (self.add(path, text), None),
            Err(err) => {
                let utf8 = err.utf8_error();
                let start = utf8.valid_up_to();
                let text = String::from_utf8_lossy(err.as_bytes()).into_owned();
                let file = self.add(path, text);
                // `from_utf8_lossy` replaces the first invalid byte sequence with one U+FFFD
                // starting at `start`, so the span must cover that replacement scalar in `text`.
                let end = start + char::REPLACEMENT_CHARACTER.len_utf8();
                let diagnostic = Diagnostic::error(
                    codes::S001,
                    "source file is not valid UTF-8",
                    Span::new(file, offset(start), offset(end)),
                );
                (file, Some(diagnostic))
            }
        }
    }

    /// [`SourceMap::add_bytes`], or the file added last under `path` when it
    /// holds exactly `bytes`: a map kept across runs gives an unchanged
    /// file the id it had, so what was checked under that id can be reused.
    pub fn intern_bytes(
        &mut self,
        path: impl Into<String>,
        bytes: Vec<u8>,
    ) -> (FileId, Option<Diagnostic>) {
        let path = path.into();
        let last = self.last.get(&path);
        let same = last.filter(|id| self.get(**id).text.as_bytes() == bytes.as_slice());
        match same {
            Some(id) => (*id, None),
            None => self.add_bytes(path, bytes),
        }
    }

    pub fn get(&self, id: FileId) -> &SourceFile {
        &self.files[id.index() as usize]
    }

    /// The files in the order they were added.
    pub fn files(&self) -> impl Iterator<Item = &SourceFile> {
        self.files.iter()
    }
}

fn offset(n: usize) -> u32 {
    u32::try_from(n).expect("source offsets fit in u32")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagnostics::render::render_human;

    fn file(text: &str) -> SourceFile {
        SourceFile::new("t.fl".into(), text.into())
    }

    #[test]
    fn an_editor_position_counts_utf16_units_of_the_line() {
        assert_eq!(file("").utf16_position(0), (0, 0));
        // `π` is one unit and `𝄞` two, of two and four bytes
        let f = file("a\nπ𝄞x\n");
        let x = offset(f.text.find('x').expect("x"));
        assert_eq!(f.utf16_position(x), (1, 3));
        assert_eq!(f.utf16_position(x + 2), (2, 0));
        assert_eq!(
            f.utf16_position(u32::MAX),
            (2, 0),
            "past the end is the end"
        );
    }

    #[test]
    fn line_col_handles_empty_crlf_tail_and_non_ascii() {
        assert_eq!(file("").line_col(0), (0, 0));
        let f = file("ab\r\nцd\nx");
        assert_eq!(f.line_col(1), (0, 1));
        assert_eq!(f.line_col(4), (1, 0));
        assert_eq!(f.line_col(6), (1, 2), "column counts bytes: 'ц' is two");
        assert_eq!(f.line_col(8), (2, 0));
        assert_eq!(
            f.line_col(9),
            (2, 1),
            "end of file without trailing newline"
        );
        assert_eq!(f.line_start(2), Some(8));
        assert_eq!(f.line_start(3), None);
    }

    #[test]
    fn invalid_utf8_reports_first_bad_sequence() {
        let mut map = SourceMap::default();
        let (id, diag) = map.add_bytes("bad.fl", b"ok\n\xffz\xfe".to_vec());
        let diag = diag.expect("invalid UTF-8 is diagnosed");
        assert_eq!(diag.code, codes::S001);
        let span = diag.span.expect("S001 has a span");
        assert_eq!(span, Span::new(id, 3, 6));
        let source = map.get(id);
        assert_eq!(source.text, "ok\n\u{fffd}z\u{fffd}");
        assert!(source.text.is_char_boundary(span.start as usize));
        assert!(source.text.is_char_boundary(span.end as usize));
        assert_eq!(source.utf16_position(span.start), (1, 0));
        assert_eq!(source.utf16_position(span.end), (1, 1));
        let rendered = render_human(&map, &[diag], false);
        assert!(rendered.contains("FLICK-S001"), "{rendered}");

        // 1-byte, 2-byte, and 3-byte invalid UTF-8 sequences all map to a valid U+FFFD span
        for bytes in [b"\xc3".as_slice(), b"\xe0\x80", b"\xf0\x90\x80"] {
            let (bad_id, bad_diag) = map.add_bytes("short.fl", bytes.to_vec());
            let bad_diag = bad_diag.expect("invalid UTF-8");
            let bad_span = bad_diag.span.expect("span");
            let bad_src = map.get(bad_id);
            assert!(bad_src.text.is_char_boundary(bad_span.start as usize));
            assert!(bad_src.text.is_char_boundary(bad_span.end as usize));
            let _ = bad_src.utf16_position(bad_span.end);
            let _ = render_human(&map, &[bad_diag], false);
        }

        let (_, diag) = map.add_bytes("ok.fl", b"fine".to_vec());
        assert!(diag.is_none());
    }

    #[test]
    fn an_unchanged_file_keeps_its_id_and_a_changed_one_gets_a_new_one() {
        let mut map = SourceMap::default();
        let (a, _) = map.intern_bytes("a.fl", b"one".to_vec());
        let (b, _) = map.intern_bytes("b.fl", b"two".to_vec());
        assert_eq!(map.intern_bytes("a.fl", b"one".to_vec()).0, a);
        let (edited, _) = map.intern_bytes("a.fl", b"one!".to_vec());
        assert_ne!(edited, a);
        assert_eq!(map.get(edited).text, "one!");
        // the newest file of a path is the one compared
        let (back, _) = map.intern_bytes("a.fl", b"one".to_vec());
        assert_ne!(back, a);
        assert_eq!(map.intern_bytes("b.fl", b"two".to_vec()).0, b);
        // invalid UTF-8 is stored lossily, so it is never the same file
        let (bad, diag) = map.intern_bytes("c.fl", b"\xff".to_vec());
        assert!(diag.is_some());
        let (again, diag) = map.intern_bytes("c.fl", b"\xff".to_vec());
        assert!(diag.is_some());
        assert_ne!(again, bad);
    }
}
