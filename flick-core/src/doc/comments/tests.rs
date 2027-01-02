use super::*;
#[cfg(feature = "native-project")]
use crate::markdown;

const REC_GROUP_DOCS: &str = r"module Example exposing (..)

let wrapper =
  /// A local binding.
  even : Int -> Bool
  let even _ = false
  even

rec/* recursive pair */{
  /// True for an even input.
  even : Int -> Bool
  let even n = if n == 0 then true else odd (n - 1)

  /// True for an odd input.
  odd : Int -> Bool
  let odd n = if n == 0 then false else even (n - 1)
}
";

#[test]
fn comments_include_top_level_rec_members_and_exclude_locals() {
    let docs = comments(REC_GROUP_DOCS);
    assert_eq!(docs.len(), 2);
    assert_eq!(docs["even"], "True for an even input.");
    assert_eq!(docs["odd"], "True for an odd input.");
}

#[cfg(feature = "native-project")]
#[test]
fn located_rec_member_comments_point_to_the_original_text() {
    let docs = located_comments(REC_GROUP_DOCS);
    assert_eq!(docs.len(), 2);
    assert_eq!(docs["even"].text, "True for an even input.");
    let odd = &docs["odd"];
    assert_eq!(odd.text, "True for an odd input.");
    let (start, end) = odd.source_span(0, 4).expect("mapped source span");
    assert_eq!(&REC_GROUP_DOCS[start as usize..end as usize], "True");
}

#[test]
fn comments_belong_to_the_declaration_below() {
    let docs = comments(
        "/// Adds.\n/// Twice.\nadd : Float -> Float\n\n/// A user.\ntype alias User = {}\n/// lost\n\nlet x = 1\n",
    );
    assert_eq!(docs.get("add").map(String::as_str), Some("Adds.\nTwice."));
    assert_eq!(docs.get("User").map(String::as_str), Some("A user."));
    assert!(!docs.contains_key("x"));
    let docs = comments("/// Made.\nlet rec made = 1\n");
    assert_eq!(docs.get("made").map(String::as_str), Some("Made."));
    let docs = comments("/// Contract.\ntype module HashKey =\n  type Key\n");
    assert_eq!(docs.get("HashKey").map(String::as_str), Some("Contract."));
}

#[cfg(feature = "native-project")]
#[test]
fn located_comments_map_markdown_and_hidden_lines_back_to_source() {
    let source = "\
/// Module doc.
///
/// ```flick
/// # let hidden = 1
/// let bad : String = hidden
/// ```
module Lib.Api exposing (answer)

/// Example with CRLF.\r\n/// ```flick\r\n/// let x : String = 1\r\n/// ```\r\nanswer : Int\r\nlet answer = 42\r\n";

    let mod_doc = located_module_comment(source).expect("module doc");
    let blocks = markdown::blocks(&mod_doc.text);
    assert_eq!(blocks.len(), 1);
    let block = &blocks[0];
    // "hidden" on line 2 of block.text ("let hidden = 1\nlet bad : String = hidden\n")
    let needle = "hidden";
    let at = block.text.rfind(needle).expect("needle");
    let page_start = u32::try_from(block.page_offset(at)).expect("u32 offset");
    let page_end = u32::try_from(block.page_offset(at + needle.len())).expect("u32 offset");
    let (src_start, src_end) = mod_doc
        .source_span(page_start, page_end)
        .expect("source span");
    assert_eq!(&source[src_start as usize..src_end as usize], "hidden");
    // Verify it points at the second occurrence (on `let bad : String = hidden`), not `# let hidden`
    assert!(
        source[..src_start as usize].ends_with("/// let bad : String = "),
        "{:?}",
        &source[..src_start as usize]
    );

    let decl_docs = located_comments(source);
    let ans_doc = decl_docs.get("answer").expect("answer doc");
    let ans_blocks = markdown::blocks(&ans_doc.text);
    assert_eq!(ans_blocks.len(), 1);
    let ans_block = &ans_blocks[0];
    let one = ans_block.text.find('1').expect("1");
    let p_start = u32::try_from(ans_block.page_offset(one)).expect("u32 offset");
    let p_end = u32::try_from(ans_block.page_offset(one + 1)).expect("u32 offset");
    let (s_start, s_end) = ans_doc.source_span(p_start, p_end).expect("crlf span");
    assert_eq!(&source[s_start as usize..s_end as usize], "1");

    // Block range end at closing fence stays on the last code line, not the closing ```
    let range = ans_block.range();
    let (b_start, b_end) = ans_doc
        .source_span(
            u32::try_from(range.start).expect("u32 start"),
            u32::try_from(range.end).expect("u32 end"),
        )
        .expect("block range");
    assert_eq!(
        &source[b_start as usize..b_end as usize],
        "let x : String = 1"
    );
    assert_eq!(
        module_comment(source).as_deref(),
        Some(mod_doc.text.as_str())
    );
    let plain = comments(source);
    assert_eq!(plain.len(), decl_docs.len());
    for (name, doc) in &decl_docs {
        assert_eq!(plain.get(name), Some(&doc.text), "{name}");
    }
}

#[test]
fn declared_handles_superclasses_ownership_and_effects() {
    let source = "\
/// Total ordering.
class Eq a => Ord a =
  compare : a -> a -> Ordering

/// Multi-superclass.
class (Functor f, Applicative f) => Monad f =
  flat_map : (a -> f b) -> f a -> f b

/// Affine handle.
affine type Owned a = Owned a

/// Linear lease.
linear type Lease = Lease Int

/// Async effect.
effect Async

/// Fail effect.
effect Fail e =
  abort raise : e -> a
";
    let docs = comments(source);
    assert_eq!(docs.get("Ord").map(String::as_str), Some("Total ordering."));
    assert_eq!(
        docs.get("Monad").map(String::as_str),
        Some("Multi-superclass.")
    );
    assert_eq!(
        docs.get("Owned").map(String::as_str),
        Some("Affine handle.")
    );
    assert_eq!(docs.get("Lease").map(String::as_str), Some("Linear lease."));
    assert_eq!(docs.get("Async").map(String::as_str), Some("Async effect."));
    assert_eq!(docs.get("Fail").map(String::as_str), Some("Fail effect."));
}

#[test]
fn member_docs_extracts_methods_operations_variants_and_record_fields() {
    let source = "\
module Demo exposing (..)

/// A color.
type Color =
  /// Red channel.
  | Red
  /// Custom RGB.
  | Rgb Int Int Int

/// Config record.
type alias Config = {
  /// Target host.
  host : String;
  /// Target port.
  port : Int
}

/// Printable values.
class Show a =
  /// Formats a value.
  show : a -> String

/// Logger service.
service Log =
  /// Writes a line.
  write : String -> Unit
  /// Flushes output.
  flush : Unit -> Unit
";
    let members = member_docs(source);
    assert_eq!(
        members
            .get(&("Color".to_owned(), "Red".to_owned()))
            .map(String::as_str),
        Some("Red channel.")
    );
    assert_eq!(
        members
            .get(&("Color".to_owned(), "Rgb".to_owned()))
            .map(String::as_str),
        Some("Custom RGB.")
    );
    assert_eq!(
        members
            .get(&("Config".to_owned(), "host".to_owned()))
            .map(String::as_str),
        Some("Target host.")
    );
    assert_eq!(
        members
            .get(&("Config".to_owned(), "port".to_owned()))
            .map(String::as_str),
        Some("Target port.")
    );
    assert_eq!(
        members
            .get(&("Show".to_owned(), "show".to_owned()))
            .map(String::as_str),
        Some("Formats a value.")
    );
    assert_eq!(
        members
            .get(&("Log".to_owned(), "write".to_owned()))
            .map(String::as_str),
        Some("Writes a line.")
    );
    assert_eq!(
        members
            .get(&("Log".to_owned(), "flush".to_owned()))
            .map(String::as_str),
        Some("Flushes output.")
    );
}

#[test]
fn directives_and_display_formatting_strip_hidden_lines_and_meta() {
    let raw = "\
@doc hidden
Internal helper.

```flick keep title=\"Demo.fl\"
# import List
#
List.map (fun x -> x + 1) [1, 2]
// => [2, 3]
```

```flick fail T001
let bad : Int = \"nope\"
```";
    let parsed = parse_directives(raw);
    assert!(parsed.hidden);
    assert!(!parsed.body.contains("@doc hidden"));
    let shown = format_for_display(raw);
    assert!(!shown.contains("@doc hidden"), "{shown}");
    assert!(!shown.contains("# import List"), "{shown}");
    assert!(shown.contains("```flick title=\"Demo.fl\""), "{shown}");
    assert!(
        shown.contains("```flick\nlet bad : Int = \"nope\""),
        "{shown}"
    );
    assert!(shown.contains("// => [2, 3]"), "{shown}");
}
