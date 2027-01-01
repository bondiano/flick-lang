use std::collections::BTreeMap;
use std::fmt;
#[cfg(feature = "host")]
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use sha2::{Digest, Sha256};

#[cfg(not(target_arch = "wasm32"))]
use crate::driver::Reader;
use crate::spans::Spans;
#[cfg(not(target_arch = "wasm32"))]
use crate::units::offer_of;
use crate::{BuildRequest, Input, InputError};

pub fn sha256(bytes: &[u8]) -> String {
    let bytes = Sha256::digest(bytes);
    bytes.iter().fold(String::with_capacity(64), |mut out, b| {
        use std::fmt::Write;
        write!(out, "{b:02x}").expect("writing to a string");
        out
    })
}

/// The only side-input operation available to a backend.
pub trait Inputs: Send {
    fn read(&mut self, id: &str) -> Result<Vec<u8>, InputError>;

    /// Borrow a pre-verified snapshot directly when this `Inputs` is a
    /// [`DeclaredInputs`]. Custom `Inputs` implementations leave the default
    /// (`None`), so callers read and verify inputs through [`Self::read`].
    fn declared(&self) -> Option<&DeclaredInputs> {
        None
    }

    /// Where to say what the backend works on. Nobody listens by default.
    fn spans(&self) -> &'static dyn Spans {
        &()
    }
}

struct VerifiedEntry {
    bytes: Vec<u8>,
    #[cfg(feature = "host")]
    size: u64,
}

#[cfg(feature = "host")]
#[derive(Clone, Copy)]
struct VerifiedRequestSize {
    request_addr: usize,
    bytes: usize,
}

struct Snapshot {
    #[cfg(feature = "host")]
    manifest: Vec<Input>,
    entries: BTreeMap<String, VerifiedEntry>,
    total_bytes: u64,
    digests: usize,
    copies: AtomicUsize,
    #[cfg(feature = "host")]
    request_size: Option<VerifiedRequestSize>,
}

/// A manifest checked against the actual content, equally usable by native
/// backends and by the component host. Every declared input must be available;
/// otherwise availability could change the output without changing its key.
/// Host paths never reach the guest.
#[derive(Clone)]
pub struct DeclaredInputs {
    snapshot: Arc<Snapshot>,
    /// Whether a host that runs the call is to time its phases.
    pub(crate) timed: bool,
    /// What other modules offer the emission of one.
    #[cfg(not(target_arch = "wasm32"))]
    offers: Option<Reader>,
}

impl fmt::Debug for DeclaredInputs {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeclaredInputs")
            .field("entries", &self.snapshot.entries.len())
            .field("total_bytes", &self.snapshot.total_bytes)
            .field("digests", &self.snapshot.digests)
            .field("copies", &self.copies())
            .field("timed", &self.timed)
            .finish_non_exhaustive()
    }
}

impl DeclaredInputs {
    pub fn new(
        manifest: &[Input],
        read: impl FnMut(&str) -> Option<Vec<u8>>,
    ) -> Result<Self, String> {
        Self::build(
            manifest,
            #[cfg(feature = "host")]
            None,
            read,
        )
    }

    pub(crate) fn new_for_request(
        request: &BuildRequest,
        request_bytes: Option<usize>,
        read: impl FnMut(&str) -> Option<Vec<u8>>,
    ) -> Result<Self, String> {
        #[cfg(not(feature = "host"))]
        let _ = request_bytes;
        Self::build(
            &request.inputs,
            #[cfg(feature = "host")]
            request_bytes.map(|bytes| VerifiedRequestSize {
                request_addr: ptr::from_ref(request) as usize,
                bytes,
            }),
            read,
        )
    }

    /// Record the verified CBOR size of `request` once its encoded `program`
    /// has been attached, while the snapshot is exclusively owned by the driver.
    #[cfg_attr(not(feature = "host"), allow(clippy::unused_self))]
    pub(crate) fn set_verified_request_size(&mut self, request: &BuildRequest, bytes: usize) {
        #[cfg(feature = "host")]
        if let Some(snapshot) = Arc::get_mut(&mut self.snapshot) {
            snapshot.request_size = Some(VerifiedRequestSize {
                request_addr: ptr::from_ref(request) as usize,
                bytes,
            });
        }
        #[cfg(not(feature = "host"))]
        let _ = (request, bytes);
    }

    #[cfg(feature = "host")]
    pub(crate) fn empty() -> Self {
        Self {
            snapshot: Arc::new(Snapshot {
                manifest: Vec::new(),
                entries: BTreeMap::new(),
                total_bytes: 0,
                digests: 0,
                copies: AtomicUsize::new(0),
                request_size: None,
            }),
            timed: false,
            #[cfg(not(target_arch = "wasm32"))]
            offers: None,
        }
    }

    fn build(
        manifest: &[Input],
        #[cfg(feature = "host")] request_size: Option<VerifiedRequestSize>,
        mut read: impl FnMut(&str) -> Option<Vec<u8>>,
    ) -> Result<Self, String> {
        let mut entries = BTreeMap::new();
        let mut total_bytes = 0_u64;
        for input in manifest {
            if input.id.is_empty() || entries.contains_key(&input.id) {
                return Err(format!("invalid or duplicate input id `{}`", input.id));
            }
            let bytes = read(&input.id)
                .ok_or_else(|| format!("declared input `{}` is unavailable", input.id))?;
            if u64::try_from(bytes.len()).ok() != Some(input.size) || sha256(&bytes) != input.sha256
            {
                return Err(format!("input digest or size mismatch for `{}`", input.id));
            }
            total_bytes = total_bytes
                .checked_add(input.size)
                .ok_or_else(|| "side input size overflow".to_owned())?;
            entries.insert(
                input.id.clone(),
                VerifiedEntry {
                    bytes,
                    #[cfg(feature = "host")]
                    size: input.size,
                },
            );
        }
        Ok(Self {
            snapshot: Arc::new(Snapshot {
                #[cfg(feature = "host")]
                manifest: manifest.to_vec(),
                entries,
                total_bytes,
                digests: manifest.len(),
                copies: AtomicUsize::new(0),
                #[cfg(feature = "host")]
                request_size,
            }),
            timed: false,
            #[cfg(not(target_arch = "wasm32"))]
            offers: None,
        })
    }

    /// The same inputs with the offers `offers` reads.
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn offering(self, offers: Reader) -> Self {
        Self {
            offers: Some(offers),
            ..self
        }
    }

    /// The offer `id` names, or that there is none; `None` for another input.
    #[cfg(not(target_arch = "wasm32"))]
    fn offer(&self, id: &str) -> Option<Result<&[u8], InputError>> {
        let (module, name) = offer_of(id)?;
        let offer = self.offers.as_ref()?.read(module, name);
        Some(offer.ok_or(InputError::Unavailable))
    }

    /// Number of declared inputs verified with SHA-256 when constructing this snapshot.
    #[must_use]
    pub fn digests(&self) -> usize {
        self.snapshot.digests
    }

    /// Number of reads that copied bytes out of this snapshot via [`Inputs::read`].
    #[must_use]
    pub fn copies(&self) -> usize {
        self.snapshot.copies.load(Ordering::Relaxed)
    }

    pub(crate) fn slice(&self, id: &str) -> Option<&[u8]> {
        self.snapshot.entries.get(id).map(|e| e.bytes.as_slice())
    }

    #[cfg(feature = "host")]
    pub(crate) fn matches_manifest(&self, manifest: &[Input]) -> bool {
        self.snapshot.manifest == manifest
    }

    #[cfg(feature = "host")]
    pub(crate) fn total_bytes(&self) -> u64 {
        self.snapshot.total_bytes
    }

    #[cfg(feature = "host")]
    pub(crate) fn size_of(&self, id: &str) -> Option<u64> {
        if let Some(offer) = self.offer(id) {
            return Some(offer.map_or(0, <[u8]>::len) as u64);
        }
        self.snapshot.entries.get(id).map(|e| e.size)
    }

    #[cfg(feature = "host")]
    pub(crate) fn verified_request_bytes(&self, request: &BuildRequest) -> Option<usize> {
        let verified = self.snapshot.request_size?;
        (verified.request_addr == ptr::from_ref(request) as usize).then_some(verified.bytes)
    }
}

impl Inputs for DeclaredInputs {
    fn read(&mut self, id: &str) -> Result<Vec<u8>, InputError> {
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(offer) = self.offer(id) {
            return offer.map(<[u8]>::to_vec);
        }
        match self.snapshot.entries.get(id) {
            Some(entry) => {
                self.snapshot.copies.fetch_add(1, Ordering::Relaxed);
                Ok(entry.bytes.clone())
            }
            None => Err(InputError::Undeclared),
        }
    }

    fn declared(&self) -> Option<&DeclaredInputs> {
        Some(self)
    }
}
