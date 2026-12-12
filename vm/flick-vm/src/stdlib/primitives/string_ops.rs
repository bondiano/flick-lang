//! Counted `String` primitive implementations (`packages/std/src/String.fl`).

use flick_core::ir::memory::StringIntrinsic;

use super::{Data, Error, Fuel, Heap, Value, charge, string_case};
use crate::reference::AsciiState;

mod search;
mod slice_and_index;
mod transform;

pub(super) use search::{includes, starts_with};

pub(super) fn js_trim(s: &str) -> &str {
    s.trim_matches(super::bigint_conversion::js_space)
}

pub(super) fn is_js_space_u16(u: u16) -> bool {
    char::from_u32(u32::from(u)).is_some_and(super::bigint_conversion::js_space)
}

pub(super) fn run(
    heap: &mut Heap,
    op: StringIntrinsic,
    args: &[Value],
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    charge(fuel, 1)?;
    match op {
        StringIntrinsic::Trim
        | StringIntrinsic::TrimStart
        | StringIntrinsic::TrimEnd
        | StringIntrinsic::ToUpper
        | StringIntrinsic::ToLower
        | StringIntrinsic::Capitalize
        | StringIntrinsic::Uncapitalize
        | StringIntrinsic::Lines
        | StringIntrinsic::LinesWithSeparators
        | StringIntrinsic::StripMargin
        | StringIntrinsic::SnakeToCamel
        | StringIntrinsic::SnakeToPascal
        | StringIntrinsic::SnakeToKebab
        | StringIntrinsic::CamelToSnake
        | StringIntrinsic::PascalToSnake
        | StringIntrinsic::KebabToSnake
        | StringIntrinsic::NoCase
        | StringIntrinsic::PascalCase
        | StringIntrinsic::CamelCase
        | StringIntrinsic::ConstantCase
        | StringIntrinsic::ConfigCase
        | StringIntrinsic::KebabCase
        | StringIntrinsic::SnakeCase
        | StringIntrinsic::Chars => run_unary(heap, op, &args[0], fuel),
        StringIntrinsic::Split
        | StringIntrinsic::EndsWith
        | StringIntrinsic::IndexOf
        | StringIntrinsic::LastIndexOf
        | StringIntrinsic::ToLocaleUpper
        | StringIntrinsic::ToLocaleLower
        | StringIntrinsic::TakeLeft
        | StringIntrinsic::TakeRight
        | StringIntrinsic::At
        | StringIntrinsic::CharAt
        | StringIntrinsic::CharCodeAt
        | StringIntrinsic::CodePointAt
        | StringIntrinsic::Normalize
        | StringIntrinsic::Repeat
        | StringIntrinsic::StripMarginWith => run_binary(heap, op, &args[0], &args[1], fuel),
        StringIntrinsic::Slice
        | StringIntrinsic::Substring
        | StringIntrinsic::PadStart
        | StringIntrinsic::PadEnd
        | StringIntrinsic::ReplaceAll => run_ternary(heap, op, &args[0], &args[1], &args[2], fuel),
    }
}

fn run_unary(
    heap: &mut Heap,
    op: StringIntrinsic,
    arg: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    match op {
        StringIntrinsic::Chars => return search::chars(heap, arg, fuel),
        StringIntrinsic::Lines => return search::lines(heap, arg, false, fuel),
        StringIntrinsic::LinesWithSeparators => return search::lines(heap, arg, true, fuel),
        StringIntrinsic::Capitalize | StringIntrinsic::Uncapitalize => {
            return transform::capitalize(heap, arg, op == StringIntrinsic::Capitalize, fuel);
        }
        StringIntrinsic::Trim | StringIntrinsic::TrimStart | StringIntrinsic::TrimEnd => {
            return slice_and_index::trim(heap, op, arg, fuel);
        }
        _ => {}
    }
    let text = heap.string_lossy(arg)?;
    charge(fuel, text.len())?;
    let out = match op {
        StringIntrinsic::ToUpper => text.to_uppercase(),
        StringIntrinsic::ToLower => text.to_lowercase(),
        StringIntrinsic::StripMargin => transform::strip_margin(&text, "|"),
        StringIntrinsic::SnakeToCamel => string_case::snake_to(&text, false),
        StringIntrinsic::SnakeToPascal => string_case::snake_to(&text, true),
        StringIntrinsic::SnakeToKebab => text.replace('_', "-"),
        StringIntrinsic::CamelToSnake => string_case::camel_to_snake(&text),
        StringIntrinsic::PascalToSnake => string_case::pascal_to_snake(&text),
        StringIntrinsic::KebabToSnake => text.replace('-', "_"),
        StringIntrinsic::NoCase => string_case::no_case(&text),
        StringIntrinsic::PascalCase => string_case::pascal_case(&text),
        StringIntrinsic::CamelCase => string_case::camel_case(&text),
        StringIntrinsic::ConstantCase => string_case::constant_case(&text),
        StringIntrinsic::ConfigCase => string_case::config_case(&text),
        StringIntrinsic::KebabCase => string_case::kebab_case(&text),
        StringIntrinsic::SnakeCase => string_case::snake_case(&text),
        _ => unreachable!("non-unary string op"),
    };
    heap.try_alloc_string(out, AsciiState::Unknown)
}

fn run_binary(
    heap: &mut Heap,
    op: StringIntrinsic,
    first: &Value,
    second: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    match op {
        StringIntrinsic::At => slice_and_index::char_at(heap, first, second, true),
        StringIntrinsic::CharAt => slice_and_index::char_at(heap, first, second, false),
        StringIntrinsic::CharCodeAt => slice_and_index::char_code_at(heap, first, second),
        StringIntrinsic::CodePointAt => slice_and_index::code_point_at(heap, first, second),
        StringIntrinsic::TakeLeft => slice_and_index::take_left(heap, first, second, fuel),
        StringIntrinsic::TakeRight => slice_and_index::take_right(heap, first, second, fuel),
        StringIntrinsic::Repeat => slice_and_index::repeat(heap, first, second, fuel),
        StringIntrinsic::Split => search::split(heap, first, second, fuel),
        StringIntrinsic::EndsWith => search::ends_with(heap, first, second, fuel),
        StringIntrinsic::IndexOf => search::index_of(heap, first, second, false, fuel),
        StringIntrinsic::LastIndexOf => search::index_of(heap, first, second, true, fuel),
        StringIntrinsic::Normalize => transform::normalize(heap, first, second, fuel),
        StringIntrinsic::ToLocaleUpper => {
            let locale = heap.string(first)?;
            let subject = heap.string_lossy(second)?;
            charge(fuel, subject.len().saturating_add(locale.len()))?;
            let out = string_case::to_locale_upper(locale, &subject)?;
            heap.try_alloc_string(out, AsciiState::Unknown)
        }
        StringIntrinsic::ToLocaleLower => {
            let locale = heap.string(first)?;
            let subject = heap.string_lossy(second)?;
            charge(fuel, subject.len().saturating_add(locale.len()))?;
            let out = string_case::to_locale_lower(locale, &subject)?;
            heap.try_alloc_string(out, AsciiState::Unknown)
        }
        StringIntrinsic::StripMarginWith => {
            let margin = heap.string(first)?;
            let subject = heap.string_lossy(second)?;
            charge(fuel, subject.len().saturating_add(margin.len()))?;
            let out = transform::strip_margin(&subject, margin);
            heap.try_alloc_string(out, AsciiState::Unknown)
        }
        _ => unreachable!("non-binary string op"),
    }
}

fn run_ternary(
    heap: &mut Heap,
    op: StringIntrinsic,
    a: &Value,
    b: &Value,
    c: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    match op {
        StringIntrinsic::Slice => slice_and_index::slice(heap, a, b, c, fuel),
        StringIntrinsic::Substring => slice_and_index::substring(heap, a, b, c, fuel),
        StringIntrinsic::PadStart => slice_and_index::pad(heap, a, b, c, true, fuel),
        StringIntrinsic::PadEnd => slice_and_index::pad(heap, a, b, c, false, fuel),
        StringIntrinsic::ReplaceAll => search::replace_all(heap, a, b, c, fuel),
        _ => unreachable!("non-ternary string op"),
    }
}

pub(super) fn expect_int(value: &Value) -> Result<i32, Error> {
    match *value {
        Value::Int(i) => Ok(i),
        _ => Err(Error::ExpectedInt),
    }
}

pub(super) fn option_int(heap: &mut Heap, value: Option<i32>) -> Result<Value, Error> {
    match value {
        Some(i) => heap.construct("Prelude.Option.Some", vec![Value::Int(i)]),
        None => heap.construct("Prelude.Option.None", vec![]),
    }
}

pub(super) fn string_list_with_ascii(
    heap: &mut Heap,
    parts: Vec<String>,
    known_ascii: bool,
) -> Result<Value, Error> {
    let mut values = Vec::with_capacity(parts.len());
    for part in parts {
        let state = if known_ascii || part.is_empty() {
            AsciiState::Ascii
        } else {
            AsciiState::Unknown
        };
        match heap.try_alloc_string(part, state) {
            Ok(val) => values.push(val),
            Err(err) => {
                heap.drop_values(values)?;
                return Err(err);
            }
        }
    }
    heap.construct("$list", values)
}

pub(super) fn data_list(heap: &mut Heap, parts: Vec<(Data, AsciiState)>) -> Result<Value, Error> {
    let mut values = Vec::with_capacity(parts.len());
    for (data, state) in parts {
        match heap.try_allocate_with_ascii_state(data, state) {
            Ok(val) => values.push(val),
            Err(err) => {
                heap.drop_values(values)?;
                return Err(err);
            }
        }
    }
    heap.construct("$list", values)
}
