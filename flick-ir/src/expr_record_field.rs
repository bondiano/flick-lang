use std::ops::Deref;

/// A record projection and its logical slot when selected by native specialization.
/// Portable typed IR stores the label. Consumers choose their own representation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct RecordField {
    pub label: String,
    #[serde(skip)]
    pub slot: Option<usize>,
}

impl From<String> for RecordField {
    fn from(label: String) -> Self {
        Self { label, slot: None }
    }
}

impl From<&str> for RecordField {
    fn from(label: &str) -> Self {
        label.to_owned().into()
    }
}

impl Deref for RecordField {
    type Target = str;

    fn deref(&self) -> &str {
        &self.label
    }
}
