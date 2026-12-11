//! Pure-Rust SHA-256 component pin verification and `SemVer` range checks.

use std::error::Error;
use std::fmt::{self, Write as _};

use semver::Version;
use sha2::{Digest, Sha256};

/// Digest mismatch returned by [`verify_sha256_pin`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PinDigestMismatch {
    /// Actual lowercase hexadecimal SHA-256 digest of the inspected bytes.
    pub actual: String,
    /// Expected hexadecimal SHA-256 digest declared by the pin.
    pub expected: String,
}

impl fmt::Display for PinDigestMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "its sha256 is {}, the pin says {}",
            self.actual, self.expected
        )
    }
}

impl Error for PinDigestMismatch {}

/// Computes the lowercase 64-character hexadecimal SHA-256 digest of `bytes`.
pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for byte in digest {
        write!(out, "{byte:02x}").expect("writing to a String cannot fail");
    }
    out
}

/// Checks that `bytes` match `expected_sha256`, returning the verified digest.
pub fn verify_sha256_pin(bytes: &[u8], expected_sha256: &str) -> Result<String, PinDigestMismatch> {
    let actual = sha256_hex(bytes);
    if actual == expected_sha256 {
        Ok(actual)
    } else {
        Err(PinDigestMismatch {
            actual,
            expected: expected_sha256.to_owned(),
        })
    }
}

/// Returns `true` when `version` is a non-prerelease `SemVer` inside
/// `[minimum, maximum_exclusive)`.
pub fn version_in_range(minimum: &str, maximum_exclusive: &str, version: &str) -> bool {
    let (Ok(min), Ok(max), Ok(version)) = (
        Version::parse(minimum),
        Version::parse(maximum_exclusive),
        Version::parse(version),
    ) else {
        return false;
    };
    version.pre.is_empty() && min <= version && version < max
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_hex_matches_known_vector() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn verify_sha256_pin_reports_match_and_mismatch() {
        let digest = sha256_hex(b"component-bytes");
        assert_eq!(
            verify_sha256_pin(b"component-bytes", &digest),
            Ok(digest.clone())
        );

        let err = verify_sha256_pin(b"tampered", &digest).expect_err("digest must differ");
        assert_eq!(err.expected, digest);
        assert_eq!(err.actual, sha256_hex(b"tampered"));
        assert!(err.to_string().contains(&err.actual));
        assert!(err.to_string().contains(&err.expected));
    }

    #[test]
    fn version_in_range_checks_bounds_prereleases_and_malformed_inputs() {
        assert!(version_in_range("0.1.0", "0.2.0", "0.1.0"));
        assert!(version_in_range("0.1.0", "0.2.0", "0.1.9"));
        assert!(!version_in_range("0.1.0", "0.2.0", "0.2.0"));
        assert!(!version_in_range("0.1.0", "0.2.0", "0.0.9"));
        assert!(!version_in_range("0.1.0", "0.2.0", "0.1.0-dev"));
        assert!(!version_in_range("bad", "0.2.0", "0.1.0"));
        assert!(!version_in_range("0.1.0", "bad", "0.1.0"));
        assert!(!version_in_range("0.1.0", "0.2.0", "0.1"));
    }
}
