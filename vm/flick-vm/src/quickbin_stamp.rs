//! Compile-time SHA-256 compatibility stamp embedded in the `flick-vm` binary.
//!
//! Allows `flick build --target vm --exe` to verify in memory that a prebuilt
//! `flick-vm` runtime binary matches the exact `compiler_hash` and
//! `memory_ir_hash` of the current toolchain without spawning a subprocess.

use crate::runtime::{HOST_ABI, Runtime};
use flick_core::iface::IFACE_VERSION;
use std::env::consts::{ARCH, OS};

use crate::image::{IMAGE_FORMAT_VERSION, ImageError, ImageHash, compiler_hash, memory_ir_hash};

/// Total byte length of an embedded `flick-vm` runtime compatibility stamp.
pub const RUNTIME_STAMP_BYTES: usize = 124;

const STAMP_PREFIX_A: &[u8; 8] = b"FLKVM_RT";
const STAMP_PREFIX_B: &[u8; 8] = b"_STMP_V3";
const STAMP_SUFFIX_A: &[u8; 4] = b"END_";
const STAMP_SUFFIX_B: &[u8; 4] = b"FLKV";

const SHA256_K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

const fn sha256_compress(mut state: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    let mut w = [0u32; 64];
    let mut i = 0;
    while i < 16 {
        let b = i * 4;
        w[i] = u32::from_be_bytes([block[b], block[b + 1], block[b + 2], block[b + 3]]);
        i += 1;
    }
    while i < 64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
        i += 1;
    }
    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];
    let mut r = 0;
    while r < 64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let temp1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[r])
            .wrapping_add(w[r]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let temp2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(temp1);
        d = c;
        c = b;
        b = a;
        a = temp1.wrapping_add(temp2);
        r += 1;
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
    state
}

const fn const_sha256(parts: &[&[u8]]) -> ImageHash {
    let mut state: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let mut buf = [0u8; 64];
    let mut buf_len = 0usize;
    let mut total_bytes = 0u64;
    let mut p = 0;
    while p < parts.len() {
        let slice = parts[p];
        let mut j = 0;
        while j < slice.len() {
            buf[buf_len] = slice[j];
            buf_len += 1;
            total_bytes += 1;
            if buf_len == 64 {
                state = sha256_compress(state, &buf);
                buf = [0u8; 64];
                buf_len = 0;
            }
            j += 1;
        }
        p += 1;
    }
    buf[buf_len] = 0x80;
    buf_len += 1;
    if buf_len > 56 {
        state = sha256_compress(state, &buf);
        buf = [0u8; 64];
    }
    let bit_len = (total_bytes * 8).to_be_bytes();
    let mut k = 0;
    while k < 8 {
        buf[56 + k] = bit_len[k];
        k += 1;
    }
    state = sha256_compress(state, &buf);
    let mut out = [0u8; 32];
    let mut w_idx = 0;
    while w_idx < 8 {
        let word = state[w_idx].to_be_bytes();
        out[w_idx * 4] = word[0];
        out[w_idx * 4 + 1] = word[1];
        out[w_idx * 4 + 2] = word[2];
        out[w_idx * 4 + 3] = word[3];
        w_idx += 1;
    }
    out
}

/// Compile-time equivalent of [`compiler_hash`].
#[must_use]
pub const fn const_compiler_hash() -> ImageHash {
    let iface_bytes = IFACE_VERSION.to_le_bytes();
    let fmt_bytes = IMAGE_FORMAT_VERSION.to_le_bytes();
    let rev_bytes: &[u8] = match option_env!("FLICK_COMPILER_REV") {
        Some(rev) => rev.as_bytes(),
        None => b"",
    };
    const_sha256(&[
        b"flick-vm-compiler-v1\0",
        flick_core::VERSION.as_bytes(),
        b"\0",
        &iface_bytes,
        &fmt_bytes,
        rev_bytes,
    ])
}

/// Compile-time equivalent of [`memory_ir_hash`].
#[must_use]
pub const fn const_memory_ir_hash() -> ImageHash {
    let iface_bytes = IFACE_VERSION.to_le_bytes();
    const_sha256(&[
        b"flick-vm-memory-ir-v1\0",
        b"memory-ir:Program(functions,globals,op_spans,op_evidence,c_structs,sole_tags,no_alloc:v1)\0",
        b"ops:Literal,Construct,ConstructWithDicts,Project,Record,Field,Match,Update,Closure,Task,Await,Apply,Call,Within,ReadOwnerEvidence,WithOwnerEvidence,Global,Binary,Not,Neg,Intrinsic,DropReuse,Reuse,ReuseWithDicts,ReuseRecord,BoxAggregate,UnboxBorrow,UnboxConsume,Handle,Perform,ServiceTag,Dictionary,Method,Structure,RecoveryResult,VarMake,VarGet,VarSet,Loop,LoopExit,FunctionBoundary,UnwrapOption,GenerateStrict,GenerateLazy,Yield,SeqOpen,SeqNext,Label,ForeignCall,FieldSlot\0",
        b"memory-ir-digest:v1\0",
        b"heap-snap:v1\0",
        b"host-http:v1\0",
        b"native-c-ffi:v1\0",
        b"hamt:v1\0",
        b"local-array:v1\0",
        b"list-sort-by:v1\0",
        b"list-callback:v1\0",
        b"host-graphics:v4\0",
        &iface_bytes,
    ])
}

/// Builds the compatibility stamp embedded in the `flick-vm` binary.
#[must_use]
pub const fn build_runtime_stamp() -> [u8; RUNTIME_STAMP_BYTES] {
    build_runtime_stamp_with_hashes(const_compiler_hash(), const_memory_ir_hash())
}

/// Builds a runtime compatibility stamp with explicit hashes.
#[must_use]
pub const fn build_runtime_stamp_with_hashes(
    compiler: ImageHash,
    memory_ir: ImageHash,
) -> [u8; RUNTIME_STAMP_BYTES] {
    let mut out = [0u8; RUNTIME_STAMP_BYTES];
    let mut i = 0;
    while i < 8 {
        out[i] = STAMP_PREFIX_A[i];
        out[8 + i] = STAMP_PREFIX_B[i];
        i += 1;
    }
    let mut j = 0;
    while j < 32 {
        out[16 + j] = compiler[j];
        out[48 + j] = memory_ir[j];
        j += 1;
    }
    // A runtime stamp is a compatibility check, not an authenticity proof.
    // Bind the distribution and service flags to the platform/host ABI.
    let identity = Runtime::compiled().stamp();
    let digest = platform_digest(identity);
    let mut k = 0;
    while k < 32 {
        out[80 + k] = digest[k];
        k += 1;
    }
    k = 0;
    while k < 4 {
        out[112 + k] = identity[k];
        out[116 + k] = STAMP_SUFFIX_A[k];
        out[120 + k] = STAMP_SUFFIX_B[k];
        k += 1;
    }
    out
}

const fn platform_digest(identity: [u8; 4]) -> ImageHash {
    const_sha256(&[
        OS.as_bytes(),
        b"\0",
        ARCH.as_bytes(),
        b"\0",
        HOST_ABI.as_bytes(),
        &identity,
    ])
}

/// Verifies the embedded platform, runtime identity and compiler ABI.
pub fn verify_runtime_binary_stamp(runtime_bytes: &[u8]) -> Result<(), ImageError> {
    runtime_from_binary(runtime_bytes).map(|_| ())
}

/// Reads the inventory from the same binary snapshot that will be packed,
/// without launching a binary supplied through the environment.
pub fn runtime_from_binary(runtime_bytes: &[u8]) -> Result<Runtime, ImageError> {
    if runtime_bytes.len() < RUNTIME_STAMP_BYTES {
        return Err(ImageError::Corrupt(
            "runtime binary is too small to contain a flick-vm revision stamp".into(),
        ));
    }
    let mut prefix = [0u8; 16];
    prefix[..8].copy_from_slice(STAMP_PREFIX_A);
    prefix[8..].copy_from_slice(STAMP_PREFIX_B);
    let mut suffix = [0u8; 8];
    suffix[..4].copy_from_slice(STAMP_SUFFIX_A);
    suffix[4..].copy_from_slice(STAMP_SUFFIX_B);

    let mut runtime = None;
    let mut remaining = runtime_bytes;
    while let Some(at) = remaining.iter().position(|&b| b == prefix[0]) {
        let Some(stamp) = remaining[at..].first_chunk::<RUNTIME_STAMP_BYTES>() else {
            break;
        };
        remaining = &remaining[at + 1..];
        if !stamp.starts_with(&prefix) || !stamp.ends_with(&suffix) {
            continue;
        }
        let found = parse_stamp(stamp)?;
        if runtime.is_some_and(|previous| previous != found) {
            return Err(ImageError::Corrupt(
                "conflicting flick-vm runtime stamps".into(),
            ));
        }
        runtime = Some(found);
    }

    runtime.ok_or_else(|| {
        ImageError::Corrupt("runtime binary does not contain a flick-vm revision stamp".into())
    })
}

fn parse_stamp(stamp: &[u8; RUNTIME_STAMP_BYTES]) -> Result<Runtime, ImageError> {
    let compiler = compiler_hash();
    let ir = memory_ir_hash();
    if stamp[16..48] != compiler {
        return Err(ImageError::CompilerHashMismatch {
            expected: compiler,
            found: stamp[16..48].try_into().expect("compiler hash"),
        });
    }
    if stamp[48..80] != ir {
        return Err(ImageError::MemoryIrHashMismatch {
            expected: ir,
            found: stamp[48..80].try_into().expect("memory IR hash"),
        });
    }
    let identity = stamp[112..116].try_into().expect("runtime identity");
    if stamp[80..112] != platform_digest(identity) {
        return Err(ImageError::Corrupt(format!(
            "incompatible flick-vm platform, host ABI or runtime identity (expected {ARCH}-{OS}, {HOST_ABI})"
        )));
    }
    Runtime::from_stamp(identity)
        .ok_or_else(|| ImageError::Corrupt("invalid flick-vm runtime identity".into()))
}
