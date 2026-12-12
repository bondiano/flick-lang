//! A use of `HttpApi.Derive.wire_codec`, as the codec the checker chose
//! for it: the value named after the type, or `Codec.json` of its schema.

use super::Lower;
use crate::ir::{Expr, ExprKind, Stage};
use crate::source::Span;
use crate::types::lang::{self, Lang};
use crate::types::wire::WireCodec;
use crate::types::{Range, companion_name};

impl Lower<'_> {
    /// The codec of the use of `module.name`, the role `wire_codec`.
    pub(super) fn wire_codec(&self, key: Range, span: Span, module: &str, name: &str) -> ExprKind {
        let global = |module: &str, name: String| ExprKind::Global {
            module: module.to_owned(),
            name,
            type_args: Vec::new(),
        };
        // the checker takes a schema for a codec only where `std` declares
        // `Codec.json`, and reported any other use
        match self.typing.wire_codecs.get(&key) {
            Some(WireCodec::Value { module, name }) => global(module, name.clone()),
            Some(WireCodec::Schema { module, ty })
                if let Some(json) = lang::table().find(Lang::CodecJson) =>
            {
                ExprKind::App {
                    func: Box::new(Expr::new(global(&json.module, json.name.clone()), span)),
                    arg: Box::new(Expr::new(
                        global(module, companion_name(ty, "schema")),
                        span,
                    )),
                    stage: Stage::Pure,
                    arg_first: false,
                }
            }
            _ => global(module, name.to_owned()),
        }
    }
}
