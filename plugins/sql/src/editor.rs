//! The editor in a table: its layout, a column a line; what the table, its
//! names, SQL types and attributes mean; and what may come next in a
//! column, a SQL type or an attribute. After `as` the types in scope are
//! offered, after `via` the codecs between the column's SQL value and its
//! type.

use flick_plugin::{
    Block, Compiler, Completion, Hole, HoleKind, Hover, Namespace, Piece, Span, Token,
};

use crate::dialect::{ATTRIBUTES, Dialect};
use crate::table::{self, Column, Table};

/// One column a line, one level in; none for a table with a wrong column,
/// which stays as written.
pub fn format(block: &Block, dialect: Dialect, compiler: &mut dyn Compiler) -> Option<Vec<Piece>> {
    let (table, wrong) = table::read(block, dialect, Some(compiler));
    let table = table.filter(|_| wrong.is_empty())?;
    let args = block.arguments();
    let text = |t: &str| Piece::Text(t.to_owned());
    let hole = |kind: HoleKind, span: Span| Piece::Hole(Hole { kind, span });
    let sql = block.text_of(args.last()?.span);
    let mut out = vec![
        text(&format!("table {} {sql} {{", table.name)),
        Piece::Indent,
    ];
    for c in &table.columns {
        let attributes = c.attributes.iter().map(|(i, _)| ATTRIBUTES[*i].0);
        let words: Vec<&str> = [c.sql.words].into_iter().chain(attributes).collect();
        out.extend([
            Piece::Line,
            text(&format!("{} : {} as ", c.name, words.join(" "))),
            hole(HoleKind::Ty, c.ty),
        ]);
        if let Some(via) = c.via {
            out.extend([text(" via "), hole(HoleKind::Expr, via)]);
        }
    }
    for k in &table.constraints {
        let cols: Vec<&str> = k.columns.iter().map(|(c, _)| c.as_str()).collect();
        out.extend([
            Piece::Line,
            text(&format!("{} ({})", k.kind.words(), cols.join(", "))),
        ]);
    }
    out.extend([Piece::Dedent, Piece::Line]);
    Some(out)
}

fn md(code: &str, lang: &str, note: &str) -> String {
    format!("```{lang}\n{code}\n```\n\n{note}")
}

/// The type of a column's values, in `Option` when it may be `NULL`.
fn value_type(block: &Block, c: &Column) -> String {
    let ty = block.text_of(c.ty).trim();
    if c.nullable {
        format!("Option {ty}")
    } else {
        ty.to_owned()
    }
}

/// The row record and the companion's type, in the order of the columns.
fn declarations(block: &Block, table: &Table) -> (String, String) {
    let fields: Vec<String> = (table.columns.iter())
        .map(|c| format!("{} : {}", c.name, value_type(block, c)))
        .collect();
    let columns: Vec<String> = (table.columns.iter())
        .map(|c| {
            let null = if c.nullable { "Nullable" } else { "NonNull" };
            let ty = block.text_of(c.ty).trim();
            format!("{} : Sql.Column {ty} Sql.{null} Sql.{}", c.name, c.write)
        })
        .collect();
    let row = format!("type alias {} = {{ {} }}", table.name, fields.join("; "));
    let companion = format!(
        "{}.table : Sql.Table \"{}\" {{ {} }}",
        table.name,
        table.sql,
        columns.join("; ")
    );
    (row, companion)
}

fn covers(span: Span, offset: u32) -> bool {
    span.start <= offset && offset < span.end
}

pub fn hover(block: &Block, dialect: Dialect, offset: u32) -> Option<Hover> {
    let (table, _) = table::read(block, dialect, None);
    let table = table?;
    let title = dialect.title();
    let args = block.arguments();
    let (row, companion) = declarations(block, &table);
    let at = |span: Span, markdown: String| Some(Hover { markdown, span });
    if let [word, name, sql] = args {
        if covers(word.span, offset) {
            let doc = format!(
                "Declares the row type `{0}` and the table `{0}.table`, which queries name `{0}`: \
                 `from row in {0}`. Dialect: {title}.",
                table.name
            );
            return at(word.span, md(&format!("{row}\n{companion}"), "flick", &doc));
        }
        if covers(name.span, offset) {
            let doc = format!(
                "A row of the {title} table `{}`; in a query `{}` names the table.",
                table.sql, table.name
            );
            return at(name.span, md(&row, "flick", &doc));
        }
        if covers(sql.span, offset) {
            let doc = format!(
                "The table's name in the database: queries over `{}` read and write `{}`.",
                table.name, table.sql
            );
            return at(sql.span, md(&table.sql, "sql", &doc));
        }
    }
    if let Some(k) = table.constraints.iter().find(|k| covers(k.line, offset)) {
        if let Some((col_name, span)) = k.columns.iter().find(|(_, s)| covers(*s, offset))
            && let Some(c) = table.columns.iter().find(|c| c.name == *col_name)
        {
            let code = format!("{} : {}", c.name, value_type(block, c));
            return at(*span, md(&code, "flick", "A key column of the table."));
        }
        let cols: Vec<&str> = k.columns.iter().map(|(c, _)| c.as_str()).collect();
        let doc = match k.kind {
            table::KeyKind::PrimaryKey => "Composite primary key of the table.",
            table::KeyKind::Unique => "Unique constraint usable as an `on_conflict` target.",
        };
        return at(
            k.line,
            md(
                &format!("{} ({})", k.kind.words(), cols.join(", ")),
                "sql",
                doc,
            ),
        );
    }
    let c = table.columns.iter().find(|c| covers(c.line, offset))?;
    if covers(c.sql_at, offset) {
        let doc = format!(
            "{title} `{}`: Flick value `{}` (before a `via` codec).",
            c.sql.words, c.sql.flick
        );
        return at(c.sql_at, md(c.sql.words, "sql", &doc));
    }
    if let Some((i, span)) = c.attributes.iter().find(|(_, s)| covers(*s, offset)) {
        let (words, doc, _) = ATTRIBUTES[*i];
        return at(*span, md(words, "sql", doc));
    }
    if covers(c.at, offset) {
        let code = format!("{} : {}", c.name, value_type(block, c));
        return at(c.at, md(&code, "flick", "A column of the table."));
    }
    let shown = block.text_of(c.ty).trim();
    let word = (block.cursor().rest().iter())
        .find(|t| covers(t.span, offset) && covers(c.line, t.span.start))?;
    let doc = match block.text_of(word.span) {
        "as" => format!(
            "The Flick type `{shown}` of the column's values; without `via` it is the type the \
             SQL type gives."
        ),
        "via" => format!(
            "A `PureCodec {} {shown}` between the SQL value and `{shown}`.",
            c.sql.flick
        ),
        _ => return None,
    };
    at(word.span, md(block.text_of(word.span), "flick", &doc))
}

pub fn complete(
    block: &Block,
    dialect: Dialect,
    offset: u32,
    compiler: &mut dyn Compiler,
) -> Vec<Completion> {
    let line: Vec<Token> = (block.body().rest().iter())
        .copied()
        .filter(|t| t.span.end <= offset)
        .rev()
        .take_while(|t| {
            let after = &block.text[t.span.end as usize..offset as usize];
            !after.contains('\n') || block.text_of(t.span) == ";"
        })
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();
    let words: Vec<&str> = line.iter().map(|t| block.text_of(t.span)).collect();
    let at = |word: &str| words.iter().position(|w| *w == word);
    let Some(colon) = at(":") else {
        return Vec::new();
    };
    if let Some(via) = at("via") {
        let sql = dialect.column_type(&words[colon + 1..]);
        let ty = at("as")
            .and_then(|a| words.get(a + 1..via))
            .filter(|t| !t.is_empty());
        let (Some(sql), Some(ty)) = (sql, ty) else {
            return Vec::new();
        };
        let codec = format!("Prelude.PureCodec {} ({})", sql.exact, ty.join(" "));
        return compiler.in_scope(Namespace::Value, Some(&codec));
    }
    if at("as").is_some() {
        return compiler.in_scope(Namespace::Type, None);
    }
    let item = |label: &str, detail: &str| Completion {
        label: label.to_owned(),
        detail: Some(detail.to_owned()),
        documentation: None,
        snippet: None,
    };
    let written = &words[colon + 1..];
    let Some(sql) = dialect.column_type(written) else {
        return (dialect.types().iter())
            .map(|t| item(t.words, t.flick))
            .collect();
    };
    let mut rest = &written[sql.words.split(' ').count()..];
    // the attributes in order; a word that starts none is skipped
    let mut present: Vec<&str> = Vec::new();
    while !rest.is_empty() {
        let found = ATTRIBUTES.iter().find(|(w, ..)| {
            let n = w.split(' ').count();
            rest.len() >= n && rest[..n].join(" ") == *w
        });
        match found {
            Some((w, ..)) => {
                present.push(w);
                rest = &rest[w.split(' ').count()..];
            }
            None => rest = &rest[1..],
        }
    }
    let mut out: Vec<Completion> = (ATTRIBUTES.iter())
        .filter(|(w, _, conflicts)| {
            dialect.has_attribute(w)
                && !present.contains(w)
                && !conflicts.iter().any(|c| present.contains(c))
        })
        .map(|(w, doc, _)| item(w, doc))
        .collect();
    out.push(item("as", "The Flick type of the column"));
    out
}
