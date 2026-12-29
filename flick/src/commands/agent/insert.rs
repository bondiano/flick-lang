//! Puts one value into the text of a JSON file and leaves every other byte
//! of it alone.

use std::collections::BTreeMap;
use std::ops::Range;

use serde::Serialize;
use serde_json::ser::PrettyFormatter;
use serde_json::value::RawValue;
use serde_json::{Serializer, Value};

/// A value of a JSON text and where it stands there.
#[derive(Clone)]
pub struct Part<'a> {
    text: &'a str,
    range: Range<usize>,
}

impl<'a> Part<'a> {
    /// The one value of `text`, when that is JSON.
    pub fn whole(text: &'a str) -> serde_json::Result<Self> {
        let raw: &RawValue = serde_json::from_str(text)?;
        Ok(Self::of(text, raw))
    }

    fn of(text: &'a str, raw: &RawValue) -> Self {
        // a raw value is borrowed from the text it was read from
        let start = raw.get().as_ptr() as usize - text.as_ptr() as usize;
        let range = start..start + raw.get().len();
        Self { text, range }
    }

    fn written(&self) -> &'a str {
        &self.text[self.range.clone()]
    }

    pub fn value(&self) -> Value {
        serde_json::from_str(self.written()).expect("a part of JSON is JSON")
    }

    /// The members of an object; `None` for another value.
    pub fn members(&self) -> Option<BTreeMap<String, Self>> {
        let raw: BTreeMap<String, &RawValue> = serde_json::from_str(self.written()).ok()?;
        let part = |(name, raw)| (name, Self::of(self.text, raw));
        Some(raw.into_iter().map(part).collect())
    }

    /// The items of an array; `None` for another value.
    pub fn items(&self) -> Option<Vec<Self>> {
        let raw: Vec<&RawValue> = serde_json::from_str(self.written()).ok()?;
        Some(
            raw.into_iter()
                .map(|raw| Self::of(self.text, raw))
                .collect(),
        )
    }

    /// The text with `value` after the last member of this object, as `name`,
    /// or after the last item of this array. It is laid out as its neighbours.
    pub fn with(&self, name: Option<&str>, value: &impl Serialize) -> String {
        let (open, close) = (self.range.start + 1, self.range.end - 1);
        let inside = &self.text[open..close];
        let eol = if self.text.contains("\r\n") {
            "\r\n"
        } else {
            "\n"
        };
        let indent = |line: &'a str| &line[..line.len() - line.trim_start().len()];
        let unit = (self.text.lines().map(indent).find(|i| !i.is_empty())).unwrap_or("  ");
        let line = self.text[..open].rfind('\n').map_or(0, |at| at + 1);
        let own = indent(&self.text[line..]);
        let end = open + inside.trim_end().len();
        let first = inside.trim_start();
        let lead = &inside[..inside.len() - first.len()];
        let (before, at, after) = if first.is_empty() {
            let at = format!("{own}{unit}");
            (format!("{eol}{at}"), Some(at), format!("{eol}{own}"))
        } else if let Some((_, at)) = lead.rsplit_once('\n') {
            (format!(",{eol}{at}"), Some(at.to_owned()), String::new())
        } else {
            (", ".to_owned(), None, String::new())
        };
        let name = name.map_or_else(String::new, |name| format!("\"{name}\": "));
        let value = match at {
            Some(at) => pretty(value, unit).replace('\n', &format!("{eol}{at}")),
            None => serde_json::to_string(value).expect("a setting serializes"),
        };
        // an empty object may hold blanks, which the new lines replace
        let rest = if first.is_empty() { close } else { end };
        [
            &self.text[..if first.is_empty() { open } else { end }],
            &before,
            &name,
            &value,
            &after,
            &self.text[rest..],
        ]
        .concat()
    }
}

/// `value` over several lines, each level indented by `unit`.
pub fn pretty(value: &impl Serialize, unit: &str) -> String {
    let mut out = Vec::new();
    let format = PrettyFormatter::with_indent(unit.as_bytes());
    (value.serialize(&mut Serializer::with_formatter(&mut out, format)))
        .expect("a setting serializes");
    String::from_utf8(out).expect("JSON is UTF-8")
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::Part;

    fn with(text: &str, path: &[&str], name: Option<&str>) -> String {
        let mut part = Part::whole(text).expect("JSON");
        for name in path {
            part = part.members().expect("an object")[*name].clone();
        }
        part.with(name, &json!({ "a": [1] }))
    }

    #[test]
    fn a_member_is_laid_out_as_its_neighbours() {
        for (text, path, name, after) in [
            (
                "{}\n",
                &[][..],
                Some("x"),
                "{\n  \"x\": {\n    \"a\": [\n      1\n    ]\n  }\n}\n",
            ),
            (
                "{\n\t\"o\" : { },\n\t\"z\": \"}{\\\"\"\n}",
                &["o"],
                Some("x"),
                "{\n\t\"o\" : {\n\t\t\"x\": {\n\t\t\t\"a\": [\n\t\t\t\t1\n\t\t\t]\n\t\t}\n\t},\n\t\"z\": \"}{\\\"\"\n}",
            ),
            (
                "{\r\n    \"o\": 1\r\n}\r\n",
                &[],
                Some("x"),
                "{\r\n    \"o\": 1,\r\n    \"x\": {\r\n        \"a\": [\r\n            1\r\n        ]\r\n    }\r\n}\r\n",
            ),
            (
                "{\"o\":{\"p\":1 }}",
                &["o"],
                Some("x"),
                "{\"o\":{\"p\":1, \"x\": {\"a\":[1]} }}",
            ),
            (
                "{\"o\": [\"é\"]}",
                &["o"],
                None,
                "{\"o\": [\"é\", {\"a\":[1]}]}",
            ),
        ] {
            assert_eq!(with(text, path, name), after, "{text}");
        }
    }
}
