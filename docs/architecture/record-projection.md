# Selecting several fields with one accessor

Status: implemented
Class: syntax

## Use

Both expressions build a list of records containing only `id` and `email`.

```text
List.map .{ id; email } users
List.map (\u -> { id = u.id; email = u.email }) users
```

`.id` returns the value of one field. `.{ id }` returns a record containing
that field. Braces always construct a record, even for one label.
[Record.project](../../packages/core/src/Record.fl) selects fields
when the caller supplies the result type. Here the labels in the expression
determine that type, including when there is no expected type.

## Meaning

A projection is a unary function with an implicit parameter. Each label
reads from that same parameter. For ordinary immutable fields the type of
`.{ id; email }` is
`{ id : a; email : b | r } -> { id : a; email : b }`.
Additional input fields are absent from the result.

The argument is evaluated once. The existing rules for field reads and
record literals apply, including optional fields, privacy, effects and
captures. For example, reading `email? : String` yields a value of type
`Option String` in the new record's required `email` field. An outer binding
called `email` cannot supply the value. Reads follow source order. The
resulting record has the usual canonical label order.

## Syntax boundary

A projection is an expression atom. It can be applied directly
(`.{ id; email } user`), piped into (`user |> .{ id; email }`) or passed as
an argument (`List.map .{ id; email } users`). The dot and opening brace
must touch. They stay separate tokens so [grouped imports](../../flick-syntax/src/syntax/parser/decl_modules.rs)
such as `import Prefix.{A, B}` retain their grammar.

The braces enclose one or more distinct field labels. The separators are
the same as in a record literal, with a semicolon or a line break between
labels and an optional trailing semicolon. Each label selects a field of
the original argument. The steps in `.a.b` read successive fields. Use an
explicit lambda for renames, spreads or nested reads.

## Editor action

The code action shortens an explicit lambda when each field of its result
reads the identically named field of the same parameter. It preserves the
order of reads. The reverse action expands the projection into a lambda
with a fresh parameter. Both actions are opt-in and skip edits that would
discard comments.
