//! The action cache: which complete result a computation produced.
//!
//! An [`ActionKey`] names a computation, not content, so it has no
//! [`ContentId`] and nothing of it is kept among the objects. A host keeps
//! one record per key through [`ActionHost`]: the key and the address of
//! the action's result manifest, an [`ActionResult`]. That manifest is an
//! ordinary object under a [`ManifestHash`] naming each output by its
//! address, so two actions that produce the same outputs share the manifest
//! and every output and keep a record each.
//!
//! [`ContentStore::publish_action`] keeps the outputs and then the manifest,
//! and writes the record last, so a record only ever names objects that were
//! kept. [`ContentStore::resolve_action`] answers the whole result or a miss:
//! a record whose manifest or any output is missing, corrupt or of another
//! shape is a miss, never part of a result. The caller runs the action again,
//! and publishing its result repairs the store.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::error::Error;
use std::{fmt, io};

use super::address::{ActionKey, ManifestHash, SemanticRef};
use super::cbor::{DecodeLimits, decode_frame};
use super::manifest::ManifestError;
use super::store::{ContentId, ContentStore, MemoryHost, StoreError, StoreHost, VerifiedObject};

pub(super) mod codec;

/// The domain of a result manifest's frame, inside its [`ManifestHash`].
pub const ACTION_RESULT_DOMAIN: &str = "flick:action-result:v1";
pub const ACTION_RESULT_SCHEMA: u8 = 1;
/// The domain of an action record's frame. A record is no object: it has no
/// address and is kept under its action's key.
pub const ACTION_RECORD_DOMAIN: &str = "flick:action-record:v1";
pub const ACTION_RECORD_SCHEMA: u8 = 1;

/// Where a host keeps the record of each action. Its answers are untrusted:
/// the store decodes every record and checks the action it names.
pub trait ActionHost {
    /// The record kept for `action`, or `None`.
    fn read_action(&self, action: ActionKey) -> io::Result<Option<Vec<u8>>>;
    /// Keeps `record` for `action` in place of any record kept for it.
    fn write_action(&self, action: ActionKey, record: &[u8]) -> io::Result<()>;
}

/// The result manifest of an action: every output by name.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ActionResult {
    pub outputs: BTreeMap<String, ContentId>,
}

impl ActionResult {
    /// The canonical bytes, `["flick:action-result:v1", 1, [[name, output]...]]`.
    ///
    /// # Errors
    ///
    /// An output without a name.
    pub fn encode(&self) -> Result<Vec<u8>, ManifestError> {
        codec::encode_result(&self.outputs)
    }

    /// The result manifest `bytes` hold.
    ///
    /// # Errors
    ///
    /// Bytes the encoder never writes.
    pub fn decode(bytes: &[u8], limits: DecodeLimits) -> Result<Self, ManifestError> {
        let outputs = codec::decode_result(bytes, limits)?;
        Ok(Self { outputs })
    }

    /// The address of the manifest.
    ///
    /// # Errors
    ///
    /// As [`encode`](Self::encode).
    pub fn hash(&self) -> Result<ManifestHash, ManifestError> {
        Ok(ManifestHash::from_payload(&self.encode()?))
    }

    /// The manifest as an object of the verified store.
    ///
    /// # Errors
    ///
    /// As [`encode`](Self::encode).
    pub fn object(&self) -> Result<VerifiedObject, ManifestError> {
        let bytes = self.encode()?;
        let id = ContentId::from(ManifestHash::from_payload(&bytes));
        Ok(VerifiedObject::from_payload(id, &bytes)?)
    }

    /// The result manifest a verified store object holds; a module or
    /// package manifest is an error.
    ///
    /// # Errors
    ///
    /// An object of another domain or frame.
    pub fn from_object(
        object: &VerifiedObject,
        limits: DecodeLimits,
    ) -> Result<Self, ManifestError> {
        ManifestHash::try_from(SemanticRef::from(object.id()))?;
        let frame = decode_frame(
            object.bytes(),
            ManifestHash::DOMAIN,
            ManifestHash::SCHEMA,
            limits,
        )?;
        let bytes = frame
            .payload
            .as_bytes()
            .ok_or(ManifestError::InvalidStructure(
                "a manifest object holds a byte string",
            ))?;
        Self::decode(bytes, limits)
    }
}

/// A complete result: the manifest and every output it names, verified.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ActionHit {
    pub manifest: ManifestHash,
    pub outputs: BTreeMap<String, VerifiedObject>,
}

/// The part of an action's result a miss or a failure is about.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ActionPart {
    Record,
    Manifest,
    Output(String),
}

impl fmt::Display for ActionPart {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Record => f.write_str("record"),
            Self::Manifest => f.write_str("result manifest"),
            Self::Output(name) => write!(f, "output `{name}`"),
        }
    }
}

/// Why an action has no complete result. Each is a miss: the caller runs
/// the action again.
#[derive(Debug)]
pub enum ActionError {
    /// The host keeps no record for the action.
    Unrecorded,
    /// The record or the result manifest has another shape, version or action.
    Invalid(ActionPart, ManifestError),
    /// The store has no object the record names.
    Missing(ActionPart),
    /// The host failed, or held other bytes than the object named.
    Store(ActionPart, StoreError),
}

impl fmt::Display for ActionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unrecorded => f.write_str("the action has no record"),
            Self::Invalid(part, error) => write!(f, "{part}: {error}"),
            Self::Missing(part) => write!(f, "{part}: missing from the store"),
            Self::Store(part, error) => write!(f, "{part}: {error}"),
        }
    }
}

impl Error for ActionError {}

impl<H: StoreHost + ActionHost> ContentStore<H> {
    /// Records `outputs` as the result of `action` and returns the address
    /// of its manifest. The outputs and the manifest are kept before the
    /// record, so an interrupted publication leaves the earlier record, if
    /// any, or none. A record kept for the action is replaced: the last
    /// complete publication answers.
    ///
    /// # Errors
    ///
    /// An output without a name, or the first object or record the host
    /// failed to keep; the record is then unchanged.
    pub fn publish_action(
        &self,
        action: ActionKey,
        outputs: &BTreeMap<String, VerifiedObject>,
    ) -> Result<ManifestHash, ActionError> {
        let result = ActionResult {
            outputs: (outputs.iter())
                .map(|(name, object)| (name.clone(), object.id()))
                .collect(),
        };
        let manifest = result
            .object()
            .map_err(|error| ActionError::Invalid(ActionPart::Manifest, error))?;
        for (name, object) in outputs {
            self.put(object)
                .map_err(|error| ActionError::Store(ActionPart::Output(name.clone()), error))?;
        }
        self.put(&manifest)
            .map_err(|error| ActionError::Store(ActionPart::Manifest, error))?;
        let address = ManifestHash::try_from(SemanticRef::from(manifest.id()))
            .expect("a manifest object has a manifest address");
        self.host()
            .write_action(action, &codec::encode_record(action, address))
            .map_err(|error| ActionError::Store(ActionPart::Record, error.into()))?;
        Ok(address)
    }

    /// The complete result recorded for `action`: its manifest and every
    /// output, each verified.
    ///
    /// # Errors
    ///
    /// Every error is a miss and names the part that missed. The store is
    /// left as it is: a later publication replaces the record and keeps
    /// what is missing.
    pub fn resolve_action(&self, action: ActionKey) -> Result<ActionHit, ActionError> {
        let (manifest, result) = self.recorded(action)?;
        let mut outputs = BTreeMap::new();
        for (name, id) in result.outputs {
            let object = self.part(ActionPart::Output(name.clone()), id)?;
            outputs.insert(name, object);
        }
        Ok(ActionHit { manifest, outputs })
    }

    /// The result manifest recorded for `action` and its address, without
    /// the outputs it names.
    pub(super) fn recorded(
        &self,
        action: ActionKey,
    ) -> Result<(ManifestHash, ActionResult), ActionError> {
        let record = (self.host().read_action(action))
            .map_err(|error| ActionError::Store(ActionPart::Record, error.into()))?
            .ok_or(ActionError::Unrecorded)?;
        let manifest = codec::decode_record(&record, action)
            .map_err(|error| ActionError::Invalid(ActionPart::Record, error))?;
        let object = self.part(ActionPart::Manifest, manifest.into())?;
        let result = ActionResult::from_object(&object, DecodeLimits::DEFAULT)
            .map_err(|error| ActionError::Invalid(ActionPart::Manifest, error))?;
        Ok((manifest, result))
    }

    fn part(&self, part: ActionPart, id: ContentId) -> Result<VerifiedObject, ActionError> {
        match self.get(id) {
            Ok(Some(object)) => Ok(object),
            Ok(None) => Err(ActionError::Missing(part)),
            Err(error) => Err(ActionError::Store(part, error)),
        }
    }
}

impl ActionHost for MemoryHost {
    fn read_action(&self, action: ActionKey) -> io::Result<Option<Vec<u8>>> {
        Ok(self
            .actions
            .borrow()
            .get(&action)
            .map(|record| record.to_vec()))
    }

    fn write_action(&self, action: ActionKey, record: &[u8]) -> io::Result<()> {
        self.actions.borrow_mut().insert(action, record.into());
        Ok(())
    }
}

/// The records of a [`MemoryHost`], beside its objects.
pub(super) type MemoryActions = RefCell<BTreeMap<ActionKey, Box<[u8]>>>;
