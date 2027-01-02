//! The syntax tree of a loaded module. That of a module an earlier process
//! outlined is parsed only when something looks into it, and most questions
//! about it have an answer without: it has no node of the kind asked for.

use std::ops::Deref;
use std::sync::{Arc, OnceLock};

use tracing::debug;

use crate::clock::{micros, timed};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::{self, HeadCatalog, Parse};

/// The kinds of nodes that a run asks every module for.
const ASKED: [K; 10] = [
    K::PluginExpr,
    K::PluginDecl,
    K::DerivingDecl,
    K::DerivingClause,
    K::ProofDecl,
    K::LawDecl,
    K::Contract,
    K::NativeOverride,
    K::InlineModuleDecl,
    K::Attribute,
];

/// Which of [`ASKED`] a tree has, a bit for each.
pub(super) type Kinds = u16;

pub(crate) struct Tree {
    parse: OnceLock<Arc<Parse>>,
    unparsed: Option<Unparsed>,
    /// Counted once for all runs that keep the tree.
    kinds: OnceLock<Kinds>,
}

/// A module that parsed without a diagnostic when it was outlined.
struct Unparsed {
    text: String,
    file: FileId,
    catalog: Arc<HeadCatalog>,
}

impl Tree {
    /// The tree of an outlined module.
    #[cfg(feature = "native-project")]
    pub(super) fn of_outlined(
        kinds: Kinds,
        text: &str,
        file: FileId,
        catalog: &Arc<HeadCatalog>,
    ) -> Self {
        Self {
            parse: OnceLock::new(),
            unparsed: Some(Unparsed {
                text: text.to_owned(),
                file,
                catalog: Arc::clone(catalog),
            }),
            kinds: OnceLock::from(kinds),
        }
    }

    pub(super) fn parse(&self) -> &Arc<Parse> {
        self.parse.get_or_init(|| {
            let unparsed = self.unparsed.as_ref().expect("a parse or its text");
            Arc::new(parse(&unparsed.text, unparsed.file, &unparsed.catalog))
        })
    }

    /// Which of [`ASKED`] the tree has.
    pub(super) fn kinds(&self) -> Kinds {
        *self.kinds.get_or_init(|| kinds(&self.parse().tree))
    }

    /// Whether the tree has a node of `kind`, as far as is known without a
    /// parse: `false` is certain.
    pub(super) fn may_have(&self, kind: K) -> bool {
        (ASKED.iter().position(|asked| *asked == kind))
            .is_none_or(|bit| self.kinds() & (1 << bit) != 0)
    }

    /// Whether the tree is parsed by now.
    #[cfg(all(test, feature = "native-project"))]
    pub(super) fn is_parsed(&self) -> bool {
        self.parse.get().is_some()
    }
}

impl From<Parse> for Tree {
    fn from(parse: Parse) -> Self {
        Self {
            parse: OnceLock::from(Arc::new(parse)),
            unparsed: None,
            kinds: OnceLock::new(),
        }
    }
}

impl Deref for Tree {
    type Target = Parse;

    fn deref(&self) -> &Parse {
        self.parse()
    }
}

/// The parse of a module of the run.
pub(super) fn parse(text: &str, file: FileId, catalog: &HeadCatalog) -> Parse {
    let (parse, elapsed) = timed(|| syntax::parse_with_catalog(text, file, catalog).into_module());
    debug!(micros = micros(elapsed), "frontend parse");
    parse
}

/// The kinds of [`ASKED`] under `node`.
fn kinds(node: &Node) -> Kinds {
    let own = (ASKED.iter().position(|asked| *asked == node.kind)).map_or(0, |bit| 1 << bit);
    node.nodes().fold(own, |all, child| all | kinds(child))
}

#[cfg(all(test, feature = "native-project"))]
mod tests {
    use std::sync::Arc;

    use super::super::outlines::Outlines;
    use super::{K, Tree, parse};
    use crate::query::Fingerprint;
    use crate::resolve::module_syntax;
    use crate::source::FileId;
    use crate::syntax::HeadCatalog;

    /// What a process outlines of `text`, as the next one loads it in
    /// another file; `None` when that one parses it.
    fn outlined(text: &str) -> Option<(Tree, String, String)> {
        let catalog = Arc::new(HeadCatalog::EMPTY);
        let (first, next) = (FileId::new(3), FileId::new(7));
        let read = |file| {
            let tree = Tree::from(parse(text, file, &catalog));
            let syntax = module_syntax(&tree.tree, text, file);
            (tree, syntax)
        };
        let (tree, syntax) = read(first);
        let mut outlines = Outlines::default();
        let of = Fingerprint::of(text.as_bytes());
        outlines.add(of, &tree, &syntax);
        let mut saved = Outlines::restore(&outlines.save()?);
        assert!(saved.save().is_none(), "nothing new to save");
        let (tree, syntax) = saved.take(of, text, next, &catalog)?;
        assert!(!tree.is_parsed());
        Some((tree, format!("{syntax:?}"), format!("{:?}", read(next).1)))
    }

    #[test]
    fn an_outline_says_what_a_parse_says() {
        let text = "@when \"js\"\nmodule A.B exposing (T(..), f, module C.D)\n\n\
                    import C.D as D exposing (g, plugin sql)\nimport E\n\n\
                    type T = T Int\n  deriving Eq\n\nf : Int -> Int\nlet f x = x\n";
        let (tree, saved, read) = outlined(text).expect("an outline");
        assert_eq!(saved, read);
        assert!(tree.may_have(K::DerivingClause) && tree.may_have(K::Attribute));
        assert!(!tree.may_have(K::ProofDecl) && !tree.may_have(K::PluginDecl));
        assert!(tree.may_have(K::LetDecl), "nobody asks every module for it");
        assert!(!tree.is_parsed(), "no question needed the tree");
        assert!(tree.tree.nodes().any(|node| node.kind == K::LetDecl));
        assert!(tree.is_parsed());
    }

    #[test]
    fn a_module_that_needs_its_tree_has_no_outline() {
        assert!(
            outlined("module A exposing (f)\n\nlet f = \n").is_none(),
            "a syntax error"
        );
        let parameterized = "module A (M : { type t }) exposing (f)\n\nlet f x = x\n";
        assert!(outlined(parameterized).is_none());
    }
}
