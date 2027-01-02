//! Canonical bytes and the typed digests of them, which every layer above may
//! write: for a body, an interface or a proof. `ir::identity` says what each of
//! them is the digest of, and gives these names out.

pub(crate) mod address;
pub(crate) mod cbor;
