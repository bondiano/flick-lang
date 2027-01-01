//! The inline foreign code of a program: each module's preambles and each
//! foreign item bound to inline code, as a build request carries them.

use flick_backend::{InlineForeign, Span};
use flick_ir::ProgramView;

pub(crate) fn collect_inline_foreign(program: &ProgramView<'_>) -> Vec<InlineForeign> {
    let mut out = Vec::new();
    for view in &program.modules {
        if !view.module.has_foreign() {
            continue;
        }
        let module = view.module.read();
        for preamble in &module.preambles {
            let mapped = view.files.map_span(preamble.span);
            out.push(InlineForeign {
                module: module.name.clone(),
                name: None,
                code: preamble.code.clone(),
                span: Span {
                    file: mapped.file.index(),
                    start: mapped.start,
                    end: mapped.end,
                },
            });
        }
        for item in &module.items {
            if let flick_ir::ItemKind::Foreign(foreign) = &item.kind
                && let flick_ir::Binding::Inline(inline) = &foreign.binding
            {
                let mapped = view.files.map_span(inline.span);
                out.push(InlineForeign {
                    module: module.name.clone(),
                    name: Some(foreign.name.clone()),
                    code: inline.code.clone(),
                    span: Span {
                        file: mapped.file.index(),
                        start: mapped.start,
                        end: mapped.end,
                    },
                });
            }
        }
    }
    out
}
