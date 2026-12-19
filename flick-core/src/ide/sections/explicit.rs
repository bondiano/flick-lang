//! Conversion between sections/holes and explicit `fun` expressions, plus
//! parameter use analysis shared with editor hover and code actions.

use std::cmp::Reverse;

use crate::sort::sort_dyn;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{app_hole, section_arity, section_holes};

/// Each parameter's uses in a `fun` body, by byte range.
pub(in crate::ide) type ParamUses = Vec<Vec<(u32, u32)>>;

/// Plain parameter uses in the single-expression body of a `FunExpr`,
/// returning `None` if any parameter is a pattern, is rebound or assigned, or
/// the block does not hold one expression.
pub(in crate::ide) fn fun_body_uses<'n>(
    fun: &'n Node,
    text: &str,
) -> Option<(&'n Node, ParamUses)> {
    fn collect(
        node: &Node,
        text: &str,
        names: &[&str],
        uses: &mut [Vec<(u32, u32)>],
        rebound: &mut bool,
    ) {
        match node.kind {
            K::VarPat
                if names
                    .contains(&text[node.range().0 as usize..node.range().1 as usize].trim()) =>
            {
                *rebound = true;
            }
            K::AssignStmt
                if node.nodes().next().is_some_and(|target| {
                    names.contains(
                        &text[target.range().0 as usize..target.range().1 as usize].trim(),
                    )
                }) =>
            {
                *rebound = true;
            }
            K::NameExpr => {
                let name = text[node.range().0 as usize..node.range().1 as usize].trim();
                if let Some(i) = names.iter().position(|&x| x == name) {
                    uses[i].push(node.range());
                }
            }
            _ => {}
        }
        for child in node.nodes() {
            collect(child, text, names, uses, rebound);
        }
    }
    let params: Vec<&Node> = fun.nodes().filter(|n| n.kind != K::Block).collect();
    let block = fun.nodes().find(|n| n.kind == K::Block)?;
    let mut exprs = block.nodes();
    let (Some(body), None) = (exprs.next(), exprs.next()) else {
        return None;
    };
    let names: Vec<&str> = params
        .iter()
        .map(|p| {
            (p.kind == K::VarPat).then(|| text[p.range().0 as usize..p.range().1 as usize].trim())
        })
        .collect::<Option<_>>()?;
    let mut uses = vec![Vec::new(); names.len()];
    let mut rebound = false;
    collect(body, text, &names, &mut uses, &mut rebound);
    (!rebound).then_some((body, uses))
}

/// The parameters and body of the `fun` that `node`, a section, an operator
/// section or an application with a hole, stands for: parameters `taken`
/// holds none of, `x` for one, else `a`, `b`, … in order.
pub(in crate::ide) fn explicit(
    node: &Node,
    text: &str,
    taken: &[String],
) -> Option<(Vec<String>, String)> {
    let written = node.text(text);
    let start = node.range().0;
    // `written` with each hole in `holes` replaced by its parameter's name
    let substituted = |mut holes: Vec<((u32, u32), u32)>, names: &[String]| {
        let mut body = written.clone();
        sort_dyn(&mut holes, &mut |&(r1, _), &(r2, _)| {
            Reverse(r1).cmp(&Reverse(r2))
        });
        for ((from, to), index) in holes {
            let name = names.get(index as usize - 1)?;
            body.replace_range((from - start) as usize..(to - start) as usize, name);
        }
        Some(body)
    };
    match node.kind {
        K::SectionExpr => {
            let holes = section_holes(node, text);
            let names = fresh(taken, section_arity(&holes));
            let mut body = substituted(holes, &names)?;
            // a tuple section returns its tuple, parentheses and all
            if !node.has_token(K::Comma) {
                let inner = body.strip_prefix('(').and_then(|b| b.strip_suffix(')'));
                body = inner.unwrap_or(&body).trim().to_owned();
            }
            Some((names, body))
        }
        K::OperatorSection => {
            let op = node.child_tokens().find(|t| t.kind.is_section_op())?;
            let (at, op) = (op.start, op.text(text));
            Some(match node.nodes().next() {
                None => {
                    let names = fresh(taken, 2);
                    let body = format!("{} {op} {}", names[0], names[1]);
                    (names, body)
                }
                Some(operand) => {
                    let names = fresh(taken, 1);
                    let value = grouped(operand, text);
                    let body = if operand.range().0 < at {
                        format!("{value} {op} {}", names[0])
                    } else {
                        format!("{} {op} {value}", names[0])
                    };
                    (names, body)
                }
            })
        }
        _ => {
            let hole = app_hole(node)?;
            let names = fresh(taken, 1);
            let body = substituted(vec![(hole.range(), 1)], &names)?;
            Some((names, body))
        }
    }
}

/// The owners of holes directly inside `node`: sections, operator sections
/// and applications with a hole, not those inside them.
pub(in crate::ide) fn inner_owners<'n>(node: &'n Node, out: &mut Vec<&'n Node>) {
    for child in node.nodes() {
        if matches!(child.kind, K::SectionExpr | K::OperatorSection) || app_hole(child).is_some() {
            out.push(child);
        } else {
            inner_owners(child, out);
        }
    }
}

/// The section `node` written as its `fun`, `fun a b -> …`, with each
/// section inside it written as its own: parameter names neither `taken`
/// nor an outer function's.
pub(in crate::ide) fn nested_function(
    node: &Node,
    text: &str,
    taken: &mut Vec<String>,
) -> Option<String> {
    let (params, flat) = explicit(node, text, taken)?;
    if node.kind != K::SectionExpr {
        return Some(format!("fun {} -> {flat}", params.join(" ")));
    }
    taken.extend(params.iter().cloned());
    let start = node.range().0;
    let mut edits: Vec<((u32, u32), String)> = (section_holes(node, text).into_iter())
        .filter_map(|(range, index)| Some((range, params.get(index as usize - 1)?.clone())))
        .collect();
    let mut inner = Vec::new();
    inner_owners(node, &mut inner);
    for owner in inner {
        let written = nested_function(owner, text, taken)?;
        // a section keeps its parentheses; an application gets some unless
        // it has them
        let (from, to) = owner.range();
        let grouped = owner.kind == K::AppExpr
            && text[..from as usize].ends_with('(')
            && text[to as usize..].starts_with(')');
        let with = if grouped {
            written
        } else {
            format!("({written})")
        };
        edits.push((owner.range(), with));
    }
    sort_dyn(&mut edits, &mut |&(r1, _), &(r2, _)| {
        Reverse(r1).cmp(&Reverse(r2))
    });
    let mut body = node.text(text);
    for ((from, to), with) in edits {
        body.replace_range((from - start) as usize..(to - start) as usize, &with);
    }
    if !node.has_token(K::Comma) {
        let inner = body.strip_prefix('(').and_then(|b| b.strip_suffix(')'));
        body = inner.unwrap_or(&body).trim().to_owned();
    }
    Some(format!("fun {} -> {body}", params.join(" ")))
}

/// `count` parameter names `taken` does not hold: `x` for one, else `a`,
/// `b`, … in order, each with a number after it once the letters are used.
pub(in crate::ide) fn fresh(taken: &[String], count: usize) -> Vec<String> {
    let letters: Vec<char> = if count == 1 {
        vec!['x']
    } else {
        ('a'..='z').collect()
    };
    (0..)
        .flat_map(|n| {
            letters.iter().map(move |c| {
                if n == 0 {
                    c.to_string()
                } else {
                    format!("{c}{n}")
                }
            })
        })
        .filter(|name| !taken.contains(name))
        .take(count)
        .collect()
}

/// `operand`'s text, in parentheses when it is itself an operation, so the
/// operator of the section still takes all of it.
fn grouped(operand: &Node, text: &str) -> String {
    let value = operand.text(text);
    if operand.kind == K::BinExpr {
        format!("({value})")
    } else {
        value
    }
}
