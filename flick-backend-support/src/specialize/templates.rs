//! Reusable, closed generic leaf specializations. A template carries concrete
//! types and code. Its source positions are rebound in the receiving program.
mod leaf;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::io;

use flick_ir::{Expr, FileId, IrType, Lang, LangItem, Namespace, Span, TypeRef};
use sha2::{Digest, Sha256};

use super::{DefKey, SpecExpr};

/// Capability negotiated by the official Go component and host.
pub const CAPABILITY: &str = "go-specialization-templates";
/// A request resource holds a page for exactly one module and compatibility namespace.
pub const INPUT_PREFIX: &str = "go/specialization-templates/";
/// A metadata result carries a page built during successful generation.
pub const ARTIFACT_PREFIX: &str = "go:specialization-templates/";
/// Upper bound per module, also used by the host before loading a page.
pub const MAX_TEMPLATE_BYTES: usize = 1024 * 1024;
const MAX_REQUESTS: usize = 256;

#[derive(Default)]
struct Page {
    namespace: String,
    records: BTreeMap<String, Expr>,
    used: BTreeMap<(String, String), (usize, usize)>,
}

/// One module's bounded template table and per-(definition, request digest) (hit, build) counts.
pub struct TemplatePage {
    pub module: String,
    pub bytes: Vec<u8>,
    pub uses: BTreeMap<(String, String), (usize, usize)>,
}

/// A specialization session using compatible module pages supplied by the
/// host. Missing, incompatible and unsupported requests take the cold path.
pub struct Templates {
    pages: RefCell<BTreeMap<String, Page>>,
    scalars: BTreeSet<DefKey>,
}

impl Templates {
    /// Resolves scalar type identities from the active program's language table.
    pub fn new(lang: &[LangItem]) -> Self {
        let scalars = lang
            .iter()
            .filter(|item| {
                matches!(
                    Lang::from_name(&item.lang),
                    Some(
                        Lang::Bool
                            | Lang::Int
                            | Lang::String
                            | Lang::Float
                            | Lang::Unit
                            | Lang::BigInt
                            | Lang::Int8
                            | Lang::Int16
                            | Lang::Int64
                            | Lang::UInt8
                            | Lang::UInt16
                            | Lang::UInt32
                            | Lang::UInt64
                            | Lang::Float32
                    )
                ) && item.namespace == Namespace::Type
            })
            .map(|item| (item.module.clone(), item.name.clone()))
            .collect();
        Self {
            pages: RefCell::default(),
            scalars,
        }
    }

    /// Enables one module under the host's locked package and backend profile.
    /// Empty bytes start a cold page.
    pub fn open(&mut self, module: String, namespace: String, bytes: &[u8]) {
        let records = (bytes.len() <= MAX_TEMPLATE_BYTES && !bytes.is_empty())
            .then(|| ciborium::from_reader::<BTreeMap<String, Expr>, _>(bytes).ok())
            .flatten()
            .filter(|records| records.len() <= MAX_REQUESTS)
            .unwrap_or_default();
        self.pages.get_mut().insert(
            module,
            Page {
                namespace,
                records,
                used: BTreeMap::new(),
            },
        );
    }

    /// Returns only pages used during this build.
    pub fn pages(&self) -> Vec<TemplatePage> {
        self.pages
            .borrow()
            .iter()
            .filter_map(|(module, page)| {
                if page.used.is_empty() {
                    return None;
                }
                let mut bytes = Vec::new();
                ciborium::into_writer(&page.records, &mut bytes).ok()?;
                (bytes.len() <= MAX_TEMPLATE_BYTES).then(|| TemplatePage {
                    module: module.clone(),
                    bytes,
                    uses: page.used.clone(),
                })
            })
            .collect()
    }

    fn scalar(&self, ty: &TypeRef) -> bool {
        match &**ty {
            IrType::Named { module, name, args } if args.is_empty() => {
                self.scalars.contains(&(module.clone(), name.clone()))
            }
            IrType::Tuple(fields) => fields.iter().all(|t| self.scalar(t)),
            _ => false,
        }
    }

    pub(super) fn key(
        &self,
        def: &DefKey,
        params: &[String],
        args: &[TypeRef],
        ty: Option<&TypeRef>,
        body: &Expr,
    ) -> Option<String> {
        let pages = self.pages.borrow();
        let page = pages.get(&def.0)?;
        if args.is_empty()
            || params.len() != args.len()
            || !args.iter().all(|a| self.scalar(a))
            || !leaf::eligible(body, 0, &mut 0)
        {
            return None;
        }
        let mut shape = body.clone();
        shape.each_span_mut(&mut |span| *span = Span::new(FileId::default(), 0, 0));
        let mut hasher = Sha256::new();
        ciborium::into_writer(
            &(
                "flick:go-leaf-template:v1",
                &page.namespace,
                flick_ir::VERSION,
                def,
                params,
                args,
                ty,
                shape,
            ),
            HashWriter(&mut hasher),
        )
        .ok()?;
        Some(format!("{:x}", hasher.finalize()))
    }

    pub(super) fn get(&self, def: &DefKey, key: &str, body: &Expr) -> Option<SpecExpr> {
        let mut pages = self.pages.borrow_mut();
        let page = pages.get_mut(&def.0)?;
        let result = leaf::materialize(page.records.get(key)?, body)?;
        page.used
            .entry((def.1.clone(), key.to_owned()))
            .or_default()
            .0 += 1;
        Some(result)
    }

    pub(super) fn save(&self, def: &DefKey, key: String, lowered: &SpecExpr) {
        let Some(template) = leaf::capture(lowered) else {
            return;
        };
        let mut pages = self.pages.borrow_mut();
        if let Some(page) = pages.get_mut(&def.0) {
            page.used.entry((def.1.clone(), key.clone())).or_default().1 += 1;
            if page.records.len() < MAX_REQUESTS || page.records.contains_key(&key) {
                page.records.insert(key, template);
            }
        }
    }
}

struct HashWriter<'a>(&'a mut Sha256);
impl io::Write for HashWriter<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.update(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
