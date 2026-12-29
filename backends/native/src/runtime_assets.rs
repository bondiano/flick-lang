//! Modular C99 runtime slices embedded deterministically into the component.
//!
//! Pure scalar programs select zero slices; managed programs include only the
//! C99 units their lowered LLVM IR actually calls.

use flick_backend::sha256;

use crate::runtime_assets_files::{ALL_HEADERS, NATIVE_UNITS, PAR_STREAM_FILES, WASM32_UNITS};

const ARCHIVE_KIND: &str = "native-runtime-archive-v1";

/// Computes the deterministic archive digest matching host `RuntimeArchiveSpec::guest_key`.
#[must_use]
pub fn archive_guest_key(
    triple: &str,
    clang_opt: &str,
    lto: &str,
    debug_info: &str,
    is_wasm: bool,
) -> String {
    let mut buf = Vec::new();
    buf.extend_from_slice(ARCHIVE_KIND.as_bytes());
    for field in [
        triple,
        clang_opt,
        lto,
        debug_info,
        if is_wasm { "wasm32" } else { "native" },
    ] {
        buf.extend_from_slice(&(field.len() as u64).to_le_bytes());
        buf.extend_from_slice(field.as_bytes());
    }
    let units = if is_wasm { WASM32_UNITS } else { NATIVE_UNITS };
    for (path, body) in ALL_HEADERS.iter().chain(units) {
        buf.extend_from_slice(&(path.len() as u64).to_le_bytes());
        buf.extend_from_slice(path.as_bytes());
        buf.extend_from_slice(&(body.len() as u64).to_le_bytes());
        buf.extend_from_slice(body.as_bytes());
    }
    sha256(&buf)
}

/// Bitmask of embedded C99 runtime slices called by a lowered LLVM module.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RuntimeUsage(u32);

impl RuntimeUsage {
    const RC: u32 = 1 << 0;
    const UTF16: u32 = 1 << 1;
    const EFFECTS: u32 = 1 << 2;
    const ARENA: u32 = 1 << 3;
    const NUMERIC: u32 = 1 << 4;
    const POSIX: u32 = 1 << 5;
    const BOUNDARY: u32 = 1 << 6;
    const WASM_CABI: u32 = 1 << 7;
    const ARRAY: u32 = 1 << 8;
    const BYTES: u32 = 1 << 9;
    const COLLECTIONS: u32 = 1 << 10;
    const PAR_STREAM: u32 = 1 << 11;
    const STRING_OPS: u32 = 1 << 12;
    const BIGINT: u32 = 1 << 13;
    const DICT: u32 = 1 << 14;
    const JSON: u32 = 1 << 15;
    const HTTP: u32 = 1 << 16;
    const SEQ: u32 = 1 << 17;
    const TEST: u32 = 1 << 18;
    const DURATION: u32 = 1 << 19;

    #[must_use]
    pub const fn empty() -> Self {
        Self(0)
    }

    pub fn merge(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub fn mark_rc(&mut self) {
        self.0 |= Self::RC;
    }

    pub fn mark_utf16(&mut self) {
        self.0 |= Self::RC | Self::UTF16;
    }

    pub fn mark_effects(&mut self) {
        self.0 |= Self::RC | Self::EFFECTS;
    }

    pub fn mark_arena(&mut self) {
        self.0 |= Self::RC | Self::ARENA;
    }

    pub fn mark_posix(&mut self) {
        self.0 |= Self::POSIX;
    }

    pub fn mark_boundary(&mut self) {
        self.0 |= Self::RC | Self::BOUNDARY;
    }

    pub fn mark_wasm_cabi(&mut self) {
        self.0 |= Self::RC | Self::UTF16 | Self::WASM_CABI;
    }

    pub fn mark_array(&mut self) {
        self.0 |= Self::RC | Self::ARRAY;
    }

    pub fn mark_bytes(&mut self) {
        self.0 |= Self::RC | Self::UTF16 | Self::ARRAY | Self::BYTES;
    }

    pub fn mark_collections(&mut self) {
        self.0 |= Self::RC | Self::UTF16 | Self::COLLECTIONS;
    }

    pub fn mark_par_stream(&mut self) {
        self.0 |= Self::RC
            | Self::UTF16
            | Self::ARRAY
            | Self::BYTES
            | Self::POSIX
            | Self::DICT
            | Self::NUMERIC
            | Self::BIGINT
            | Self::DURATION
            | Self::SEQ
            | Self::PAR_STREAM;
    }

    pub fn mark_string_ops(&mut self) {
        self.0 |= Self::RC | Self::UTF16 | Self::ARRAY | Self::STRING_OPS;
    }

    pub fn mark_bigint(&mut self) {
        self.0 |= Self::RC | Self::UTF16 | Self::BIGINT;
    }

    pub fn mark_dict(&mut self) {
        self.0 |= Self::RC | Self::UTF16 | Self::DICT;
    }

    pub fn mark_numeric(&mut self) {
        self.0 |= Self::NUMERIC;
    }

    pub fn mark_json(&mut self) {
        self.0 |= Self::RC | Self::UTF16 | Self::ARRAY | Self::DICT | Self::BIGINT | Self::JSON;
    }

    pub fn mark_http(&mut self) {
        self.0 |= Self::RC | Self::UTF16 | Self::ARRAY | Self::JSON | Self::PAR_STREAM | Self::HTTP;
    }

    pub fn mark_seq(&mut self) {
        self.0 |= Self::RC | Self::ARRAY | Self::SEQ;
    }

    pub fn mark_test(&mut self) {
        self.mark_par_stream();
        self.mark_json();
        self.0 |= Self::TEST;
    }

    pub fn mark_duration(&mut self) {
        self.0 |= Self::RC | Self::UTF16 | Self::BIGINT | Self::DURATION;
    }

    #[must_use]
    pub const fn has_duration(self) -> bool {
        (self.0 & Self::DURATION) != 0
    }

    #[must_use]
    pub const fn has_test(self) -> bool {
        (self.0 & Self::TEST) != 0
    }

    #[must_use]
    pub const fn has_seq(self) -> bool {
        (self.0 & Self::SEQ) != 0
    }

    #[must_use]
    pub const fn has_http(self) -> bool {
        (self.0 & Self::HTTP) != 0
    }

    #[must_use]
    pub const fn has_json(self) -> bool {
        (self.0 & Self::JSON) != 0
    }

    #[must_use]
    pub const fn has_dict(self) -> bool {
        (self.0 & Self::DICT) != 0
    }

    #[must_use]
    pub const fn has_bigint(self) -> bool {
        (self.0 & Self::BIGINT) != 0
    }

    #[must_use]
    pub const fn has_string_ops(self) -> bool {
        (self.0 & Self::STRING_OPS) != 0
    }

    #[must_use]
    pub const fn has_par_stream(self) -> bool {
        (self.0 & Self::PAR_STREAM) != 0
    }

    #[must_use]
    pub const fn has_collections(self) -> bool {
        (self.0 & Self::COLLECTIONS) != 0
    }

    #[must_use]
    pub const fn has_array(self) -> bool {
        (self.0 & Self::ARRAY) != 0
    }

    #[must_use]
    pub const fn has_bytes(self) -> bool {
        (self.0 & Self::BYTES) != 0
    }

    #[must_use]
    pub const fn has_wasm_cabi(self) -> bool {
        (self.0 & Self::WASM_CABI) != 0
    }

    #[must_use]
    pub const fn has_rc(self) -> bool {
        (self.0 & Self::RC) != 0
    }

    #[must_use]
    pub const fn has_utf16(self) -> bool {
        (self.0 & Self::UTF16) != 0
    }

    #[must_use]
    pub const fn has_effects(self) -> bool {
        (self.0 & Self::EFFECTS) != 0
    }

    #[must_use]
    pub const fn has_arena(self) -> bool {
        (self.0 & Self::ARENA) != 0
    }

    #[must_use]
    pub const fn has_numeric(self) -> bool {
        (self.0 & Self::NUMERIC) != 0
    }

    #[must_use]
    pub const fn has_posix(self) -> bool {
        (self.0 & Self::POSIX) != 0
    }

    #[must_use]
    pub const fn has_boundary(self) -> bool {
        (self.0 & Self::BOUNDARY) != 0
    }

    /// True when the emitted LLVM module needs zero C99 runtime files.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Whether the emitted IR requires the `%flick_header` struct definition.
    #[must_use]
    pub const fn needs_header_type(self) -> bool {
        self.has_rc() || self.has_utf16() || self.has_effects() || self.has_arena()
    }

    /// Embedded headers and C99 source files needed to compile and link this usage.
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "deterministic runtime slice file manifest"
    )]
    pub fn selected_files(self) -> Vec<(&'static str, &'static str)> {
        if self.is_empty() {
            return Vec::new();
        }
        let mut files = vec![
            (
                "runtime/include/flick_native.h",
                include_str!("../runtime/include/flick_native.h"),
            ),
            (
                "runtime/include/flick_native_ext.h",
                include_str!("../runtime/include/flick_native_ext.h"),
            ),
            (
                "runtime/include/flick_native_bigint.h",
                include_str!("../runtime/include/flick_native_bigint.h"),
            ),
            (
                "runtime/include/flick_native_duration.h",
                include_str!("../runtime/include/flick_native_duration.h"),
            ),
            (
                "runtime/include/bigint_internal.h",
                include_str!("../runtime/include/bigint_internal.h"),
            ),
            (
                "runtime/include/flick_native_dict.h",
                include_str!("../runtime/include/flick_native_dict.h"),
            ),
            (
                "runtime/include/flick_native_json.h",
                include_str!("../runtime/include/flick_native_json.h"),
            ),
            (
                "runtime/include/flick_native_schema.h",
                include_str!("../runtime/include/flick_native_schema.h"),
            ),
            (
                "runtime/include/flick_native_arena.h",
                include_str!("../runtime/include/flick_native_arena.h"),
            ),
            (
                "runtime/include/flick_native_cps.h",
                include_str!("../runtime/include/flick_native_cps.h"),
            ),
            (
                "runtime/include/flick_native_boundary.h",
                include_str!("../runtime/include/flick_native_boundary.h"),
            ),
            (
                "runtime/include/flick_native_collections.h",
                include_str!("../runtime/include/flick_native_collections.h"),
            ),
            (
                "runtime/include/collections_hamt_internal.h",
                include_str!("../runtime/include/collections_hamt_internal.h"),
            ),
            (
                "runtime/include/collections_trie_internal.h",
                include_str!("../runtime/include/collections_trie_internal.h"),
            ),
            (
                "runtime/include/collections_hashring_internal.h",
                include_str!("../runtime/include/collections_hashring_internal.h"),
            ),
            (
                "runtime/include/flick_native_par.h",
                include_str!("../runtime/include/flick_native_par.h"),
            ),
            (
                "runtime/include/flick_native_effect.h",
                include_str!("../runtime/include/flick_native_effect.h"),
            ),
        ];
        if self.has_boundary() {
            files.push((
                "runtime/src/boundary.c",
                include_str!("../runtime/src/boundary.c"),
            ));
        }
        if self.has_wasm_cabi() {
            files.push((
                "runtime/include/flick_wasm_cabi.h",
                include_str!("../runtime/include/flick_wasm_cabi.h"),
            ));
            files.push((
                "runtime/src/wasm_cabi.c",
                include_str!("../runtime/src/wasm_cabi.c"),
            ));
        }
        if self.has_posix() {
            files.push((
                "runtime/include/flick_native_posix.h",
                include_str!("../runtime/include/flick_native_posix.h"),
            ));
        }
        if self.has_numeric() {
            files.push((
                "runtime/src/numeric.c",
                include_str!("../runtime/src/numeric.c"),
            ));
        }
        if self.needs_header_type() {
            files.push(("runtime/src/rc.c", include_str!("../runtime/src/rc.c")));
        }
        if self.has_utf16() {
            files.push((
                "runtime/src/string_utf16.c",
                include_str!("../runtime/src/string_utf16.c"),
            ));
        }
        if self.has_string_ops() {
            files.push((
                "runtime/src/string_ops.c",
                include_str!("../runtime/src/string_ops.c"),
            ));
        }
        if self.has_bigint() {
            files.push((
                "runtime/src/bigint.c",
                include_str!("../runtime/src/bigint.c"),
            ));
            files.push((
                "runtime/src/bigint_ops.c",
                include_str!("../runtime/src/bigint_ops.c"),
            ));
        }
        if self.has_duration() {
            files.push((
                "runtime/src/duration.c",
                include_str!("../runtime/src/duration.c"),
            ));
        }
        if self.has_dict() {
            files.push(("runtime/src/dict.c", include_str!("../runtime/src/dict.c")));
            files.push((
                "runtime/src/dict_row.c",
                include_str!("../runtime/src/dict_row.c"),
            ));
        }
        if self.has_json() {
            files.push((
                "runtime/src/json_buf.c",
                include_str!("../runtime/src/json_buf.c"),
            ));
            files.push((
                "runtime/src/json_parse.c",
                include_str!("../runtime/src/json_parse.c"),
            ));
            files.push((
                "runtime/src/json_v8_err.c",
                include_str!("../runtime/src/json_v8_err.c"),
            ));
            files.push((
                "runtime/src/json_patch.c",
                include_str!("../runtime/src/json_patch.c"),
            ));
            files.push((
                "runtime/src/schema_rt.c",
                include_str!("../runtime/src/schema_rt.c"),
            ));
            files.push((
                "runtime/src/schema_val_exp.c",
                include_str!("../runtime/src/schema_val_exp.c"),
            ));
            files.push((
                "runtime/src/schema_codec_ctor.c",
                include_str!("../runtime/src/schema_codec_ctor.c"),
            ));
            files.push((
                "runtime/src/schema_codec_enc.c",
                include_str!("../runtime/src/schema_codec_enc.c"),
            ));
            files.push((
                "runtime/src/schema_codec_dec.c",
                include_str!("../runtime/src/schema_codec_dec.c"),
            ));
            files.push((
                "runtime/src/schema_fln_enc.c",
                include_str!("../runtime/src/schema_fln_enc.c"),
            ));
            files.push((
                "runtime/src/schema_fln_dec.c",
                include_str!("../runtime/src/schema_fln_dec.c"),
            ));
            files.push((
                "runtime/src/fln_parse.c",
                include_str!("../runtime/src/fln_parse.c"),
            ));
        }
        if self.has_array() {
            files.push((
                "runtime/src/array.c",
                include_str!("../runtime/src/array.c"),
            ));
            files.push((
                "runtime/src/list_ops.c",
                include_str!("../runtime/src/list_ops.c"),
            ));
        }
        if self.has_bytes() {
            files.push((
                "runtime/src/bytes.c",
                include_str!("../runtime/src/bytes.c"),
            ));
        }
        if self.has_collections() {
            files.push((
                "runtime/src/collections_common.c",
                include_str!("../runtime/src/collections_common.c"),
            ));
            files.push((
                "runtime/src/collections.c",
                include_str!("../runtime/src/collections.c"),
            ));
            files.push((
                "runtime/src/collections_hamt_remove.c",
                include_str!("../runtime/src/collections_hamt_remove.c"),
            ));
            files.push((
                "runtime/src/collections_hamt_ext.c",
                include_str!("../runtime/src/collections_hamt_ext.c"),
            ));
            files.push((
                "runtime/src/collections_trie.c",
                include_str!("../runtime/src/collections_trie.c"),
            ));
            files.push((
                "runtime/src/collections_trie_ext.c",
                include_str!("../runtime/src/collections_trie_ext.c"),
            ));
            files.push((
                "runtime/src/collections_hashring.c",
                include_str!("../runtime/src/collections_hashring.c"),
            ));
            files.push((
                "runtime/src/collections_hashring_ext.c",
                include_str!("../runtime/src/collections_hashring_ext.c"),
            ));
        }
        if self.has_effects() {
            files.push((
                "runtime/src/cps_frame.c",
                include_str!("../runtime/src/cps_frame.c"),
            ));
        }
        if self.has_arena() {
            files.push((
                "runtime/src/bump_arena.c",
                include_str!("../runtime/src/bump_arena.c"),
            ));
        }
        if self.has_posix() {
            files.push((
                "runtime/src/host_posix.c",
                include_str!("../runtime/src/host_posix.c"),
            ));
        }
        if self.has_par_stream() {
            files.extend_from_slice(PAR_STREAM_FILES);
        }
        if self.has_seq() {
            files.push((
                "runtime/include/flick_native_seq.h",
                include_str!("../runtime/include/flick_native_seq.h"),
            ));
            files.push(("runtime/src/seq.c", include_str!("../runtime/src/seq.c")));
            files.push((
                "runtime/src/seq_push.c",
                include_str!("../runtime/src/seq_push.c"),
            ));
            files.push((
                "runtime/src/seq_cur.c",
                include_str!("../runtime/src/seq_cur.c"),
            ));
        }
        if self.has_http() {
            files.push((
                "runtime/include/flick_native_http.h",
                include_str!("../runtime/include/flick_native_http.h"),
            ));
            files.push((
                "runtime/include/flick_http_internal.h",
                include_str!("../runtime/include/flick_http_internal.h"),
            ));
            files.push((
                "runtime/src/host_http_router.c",
                include_str!("../runtime/src/host_http_router.c"),
            ));
            files.push((
                "runtime/src/host_http.c",
                include_str!("../runtime/src/host_http.c"),
            ));
        }
        if self.has_test() {
            files.push((
                "runtime/include/flick_native_test.h",
                include_str!("../runtime/include/flick_native_test.h"),
            ));
            files.push((
                "runtime/include/flick_test_internal.h",
                include_str!("../runtime/include/flick_test_internal.h"),
            ));
            files.push((
                "runtime/src/par_test_gen.c",
                include_str!("../runtime/src/par_test_gen.c"),
            ));
            files.push((
                "runtime/src/par_test_clock.c",
                include_str!("../runtime/src/par_test_clock.c"),
            ));
            files.push((
                "runtime/src/par_test_nodes.c",
                include_str!("../runtime/src/par_test_nodes.c"),
            ));
            files.push((
                "runtime/src/par_test_run.c",
                include_str!("../runtime/src/par_test_run.c"),
            ));
            files.push((
                "runtime/src/schema_arb_rt.c",
                include_str!("../runtime/src/schema_arb_rt.c"),
            ));
        }
        files
    }
}
