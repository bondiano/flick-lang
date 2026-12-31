//! Plugin blocks. A block whose plugin lays it out (`format`) is printed
//! as its plugin says, the user's code in its holes laid out as any other;
//! another stays as written, the lines after its first moving with its head.

use std::sync::Arc;
use std::{mem, slice};

use flick_plugin::{HoleKind, Piece};
use flick_pretty::docvec;

use super::printer::{Calls, Doc, INDENT, Printer, statements};
use super::program::{Lines, program};
use crate::diagnostics::{Diagnostic, codes};
use crate::plugin::source::BlockSource;
use crate::plugin::{Expander, blocks_under, first_party, head_token};
use crate::resolve;
use crate::source::{FileId, Span};
use crate::syntax::HeadCatalog;
use crate::syntax::ast::Ast;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::implicit_package_of;

/// The plugin a file's head stands for, when the caller knows it; the
/// plugin of `std` is known without.
pub type PluginOf<'p> = &'p dyn Fn(&str) -> Option<Arc<dyn Expander>>;

/// The layout of a block its plugin gives, and the user's code of each of
/// its holes, in order.
pub(super) struct Layout {
    pieces: Vec<Piece>,
    holes: Vec<Node>,
    /// The layout starts in the body, after a `{` the compiler writes.
    opens: bool,
    /// The block ends with a `}` the compiler writes.
    closes: bool,
    /// The layout is the user's body alone between the braces, a hole of
    /// this kind: the compiler lays it out as a block of its own, comments
    /// and all.
    braced: Option<HoleKind>,
}

/// The layout of each block of a file, by its range: a file has few blocks,
/// and a list costs the browser's compiler less than another map.
pub(super) type Layouts = Vec<((u32, u32), Layout)>;

/// The heads of plugin blocks the imports of `tree` expose.
pub(super) fn heads(tree: &Node, text: &str, file: FileId) -> Arc<[String]> {
    resolve::module_syntax(tree, text, file).heads()
}

/// The layouts the plugins of the blocks of `tree` give, those of blocks
/// inside the holes of others too, the heads of the blocks whose body is
/// lines, and `P036` on each block whose plugin failed to lay it out.
pub(super) fn layouts<'t>(
    tree: &Node,
    text: &'t str,
    file: FileId,
    plugin_of: PluginOf,
    catalog: Option<&Arc<HeadCatalog>>,
) -> (Layouts, Vec<&'t str>, Vec<Diagnostic>) {
    let syntax = resolve::module_syntax(tree, text, file);
    // the module of a head: std's own, else the last import exposing it
    let module = |head: &str| {
        first_party::head_catalog().module_of(head).or_else(|| {
            (syntax.imports.iter().rev())
                .find(|i| i.plugins.iter().any(|p| p.name == head))
                .map(|i| i.module.as_str())
        })
    };
    let plugin = |head: &str| {
        plugin_of(head).or_else(|| implicit_package_of(module(head)?).and_then(first_party::plugin))
    };
    let shared: Arc<str> = Arc::from(text);
    let heads = syntax.heads();
    let mut out = Layouts::new();
    let mut lines = Vec::new();
    let mut failed = Vec::new();
    let mut blocks = Vec::new();
    blocks_under(tree, &mut blocks);
    let mut pending: Vec<Node> = blocks.into_iter().cloned().collect();
    while let Some(node) = pending.pop() {
        let head = head_token(&node);
        let Some(plugin) = head.and_then(|h| plugin(h.text(text))) else {
            continue;
        };
        let Some(mut source) =
            BlockSource::new(Arc::clone(&shared), file, &node, Arc::clone(&heads))
        else {
            continue;
        };
        if let Some(cat) = catalog {
            source = source.with_catalog(Arc::clone(cat));
        }
        let laid_out = layout(plugin.as_ref(), source, &node).unwrap_or_else(|why| {
            let (start, end) = node.range();
            let message = format!(
                "plugin `{}` failed to lay out this block: {why}",
                plugin.id()
            );
            failed.push(Diagnostic::error(
                codes::P036,
                message,
                Span::new(file, start, end),
            ));
            None
        });
        if let Some(layout) = laid_out {
            if let Some(head) = head.filter(|_| layout.braced == Some(HoleKind::Lines))
                && !lines.contains(&head.text(text))
            {
                lines.push(head.text(text));
            }
            for hole in &layout.holes {
                if matches!(hole.kind, K::PluginExpr | K::PluginDecl) {
                    pending.push(hole.clone());
                } else {
                    let mut inner = Vec::new();
                    blocks_under(hole, &mut inner);
                    pending.extend(inner.into_iter().cloned());
                }
            }
            out.push((node.range(), layout));
        }
    }
    (out, lines, failed)
}

/// The layout `plugin` gives the block `node`, read as `source`; a block
/// with comments of its own but `///` lines keeps its text, which has them.
/// An error says the plugin failed.
fn layout(
    plugin: &dyn Expander,
    mut source: BlockSource,
    node: &Node,
) -> Result<Option<Layout>, String> {
    let commented = (node.tokens().iter()).any(|t| t.kind.is_comment() && t.kind != K::DocComment);
    if !source.closed() {
        return Ok(None);
    }
    let block = source.block();
    let state = plugin.collect(slice::from_ref(&block), &mut BlockSource::default())?;
    let Some(pieces) = plugin.format(&block, &state, &mut source)? else {
        return Ok(None);
    };
    let holes = (pieces.iter())
        .filter_map(|p| match p {
            Piece::Hole(h) => Some(source.hole_tree(*h)),
            _ => None,
        })
        .collect::<Option<Vec<Node>>>();
    let Some(holes) = holes else {
        return Ok(None);
    };
    let open = node.child_tokens().find(|t| t.kind == K::LBrace);
    let opens = open.is_some_and(|o| o.end == source.start());
    let closes = node.has_token(K::RBrace);
    let braced = match pieces[..] {
        [Piece::Hole(body)] if opens && closes => Some(body.kind),
        _ => None,
    };
    // a comment outside the user's code would be the plugin's to place
    if commented && braced.is_none() {
        return Ok(None);
    }
    Ok(Some(Layout {
        pieces,
        holes,
        opens,
        closes,
        braced,
    }))
}

/// Whether code of the user follows other such code on a line of a layout:
/// once the first goes on below, the second may end too early for the plugin.
pub(super) fn may_tear(layouts: &Layouts) -> bool {
    layouts.iter().any(|(_, layout)| {
        (layout.pieces.split(|p| *p == Piece::Line))
            .any(|line| line.iter().filter(|p| matches!(p, Piece::Hole(_))).count() > 1)
    })
}

/// The blocks of a file that their plugins read otherwise once they are laid
/// out. The parser does not see it: the body of a block is tokens to it.
// shortcut: such a block stays as written, its long clauses too; upgrade by
// indenting the code after a clause's broken piece deeper than that piece
pub(super) fn torn(
    before: (&Node, &str, &Layouts),
    after: (&Node, &str, &Layouts),
    lines: &Lines,
) -> Vec<(u32, u32)> {
    let blocks = |tree| {
        let mut out = Vec::new();
        blocks_under(tree, &mut out);
        out
    };
    blocks(before.0)
        .into_iter()
        .zip(blocks(after.0))
        .filter(|(old, new)| {
            says(old, before.1, before.2, lines) != says(new, after.1, after.2, lines)
        })
        .map(|(old, _)| old.range())
        .collect()
}

/// What `block` and the blocks in it say to their plugins: the words between
/// the holes, and the program of each hole.
fn says(block: &Node, text: &str, layouts: &Layouts, lines: &Lines) -> Vec<Said> {
    let (start, end) = block.range();
    let mut out = Vec::new();
    for (_, layout) in (layouts.iter()).filter(|((s, e), _)| start <= *s && *e <= end) {
        let mut holes = layout.holes.iter();
        for piece in &layout.pieces {
            match piece {
                Piece::Hole(_) => {
                    out.extend(holes.next().map(|h| Said::Code(program(h, text, lines))));
                }
                Piece::Text(words) => {
                    out.extend(words.split_whitespace().map(|w| Said::Word(w.to_owned())));
                }
                Piece::Line | Piece::Indent | Piece::Dedent => {}
            }
        }
    }
    out
}

#[derive(PartialEq)]
enum Said {
    Word(String),
    Code(Ast),
}

impl<'a> Printer<'a> {
    /// A plugin block: as its plugin lays it out, else as written.
    pub fn plugin_block(&mut self, n: &'a Node) -> Doc<'a> {
        let range = n.range();
        match self.layouts.iter().find(|(r, _)| *r == range) {
            Some((_, layout)) => self.laid_out(n, layout),
            None => self.shifted(n),
        }
    }

    /// `head`, then the pieces of `layout`, its holes laid out here.
    fn laid_out(&mut self, n: &'a Node, layout: &'a Layout) -> Doc<'a> {
        let a = self.a;
        let braces = (
            n.child_tokens().find(|t| t.kind == K::LBrace),
            n.child_tokens().filter(|t| t.kind == K::RBrace).last(),
        );
        if let (true, [body], (Some(open), Some(close))) =
            (layout.braced.is_some(), &layout.holes[..], braces)
        {
            let head = head_token(n).map_or("", |t| t.text(self.text));
            let statements = if body.kind == K::Block {
                statements(body)
            } else {
                vec![body]
            };
            // the lines under a call of such a body are its children
            let lines = layout.braced == Some(HoleKind::Lines);
            let calls = if lines { Calls::Lines } else { self.calls };
            let outer = mem::replace(&mut self.calls, calls);
            let block = self.braces_of((open, close), &statements, (false, false), &[]);
            self.calls = outer;
            return docvec![a, self.str(head), " ", block];
        }
        // what comments the block has are the plugin's words or are dropped,
        // which the check of the declaration then refuses
        self.comments.skip(n.range().1);
        let head = head_token(n).map_or("", |t| t.text(self.text));
        // a modifier of the head follows it: `test.skip "name" { … }`
        let modifier = matches!(layout.pieces.first(), Some(Piece::Text(t)) if t.starts_with('.'));
        let space = if modifier { "" } else { " " };
        let mut levels: Vec<Vec<Doc<'a>>> = vec![vec![self.str(head), a.text(space)]];
        if layout.opens {
            levels[0].push(a.text("{"));
        }
        let mut holes = layout.holes.iter();
        for (i, piece) in layout.pieces.iter().enumerate() {
            let starts_line = i > 0 && layout.pieces[i - 1] == Piece::Line;
            match piece {
                Piece::Text(t) => {
                    let doc = self.str(t);
                    levels.last_mut().expect("a level").push(doc);
                }
                Piece::Line => levels.last_mut().expect("a level").push(a.line()),
                Piece::Indent => levels.push(Vec::new()),
                Piece::Dedent if levels.len() > 1 => {
                    let inner = levels.pop().expect("a level");
                    let doc = a.concat(inner).nest(a, INDENT);
                    levels.last_mut().expect("a level").push(doc);
                }
                Piece::Dedent => {}
                Piece::Hole(_) => {
                    let Some(tree) = holes.next() else {
                        continue;
                    };
                    let mut doc = self.node(tree).group(a);
                    // an `else` or an arm at the indent of the line that the
                    // code starts on is no part of it
                    if !starts_line && matches!(tree.kind, K::IfExpr | K::MatchExpr) {
                        doc = doc.nest(a, INDENT);
                    }
                    levels.last_mut().expect("a level").push(doc);
                }
            }
        }
        while levels.len() > 1 {
            let inner = levels.pop().expect("a level");
            let doc = a.concat(inner).nest(a, INDENT);
            levels.last_mut().expect("a level").push(doc);
        }
        let mut docs = levels.pop().expect("a level");
        if layout.closes {
            docs.push(a.text("}"));
        }
        let doc = a.concat(docs);
        if layout.pieces.contains(&Piece::Line) {
            doc.force_break(a)
        } else {
            doc
        }
    }

    /// The block as written, without whitespace at line ends: each line
    /// after the first keeps its indent from the head's line, wherever that
    /// moves.
    fn shifted(&mut self, n: &'a Node) -> Doc<'a> {
        let a = self.a;
        let (start, end) = n.range();
        self.comments.skip(end);
        let line = self.text[..start as usize].rfind('\n').map_or(0, |i| i + 1);
        let line_indent = self.text[line..start as usize].len()
            - self.text[line..start as usize].trim_start().len();
        let mut lines = self.text[start as usize..end as usize].lines();
        let first_line = lines.next().unwrap_or_default().trim_end();
        let first = self.str(first_line);
        let rest: Vec<&str> = lines.collect();
        let opens_on_first = first_line.bytes().fold(0i32, |depth, byte| match byte {
            b'{' => depth + 1,
            b'}' => depth - 1,
            _ => depth,
        }) > 0;
        let base = if opens_on_first {
            rest.last()
                .filter(|last| last.trim_start().starts_with('}'))
                .map_or(line_indent, |last| last.len() - last.trim_start().len())
        } else {
            line_indent
        };
        let mut docs = vec![first];
        for l in rest {
            let indent = l.len() - l.trim_start().len();
            let cut = indent.min(base);
            docs.push(a.line());
            docs.push(self.str(l[cut..].trim_end()));
        }
        a.concat(docs)
    }
}
