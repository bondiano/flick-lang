//! `Content-Length` message framing shared by LSP, editor sessions, and VM attach.

use std::io::{self, BufRead, Read, Write};
use std::str;

use serde::Serialize;
use serde::de::DeserializeOwned;

/// Maximum accepted frame payload size (64 MiB).
pub const MAX_FRAME_BYTES: usize = 64 * 1024 * 1024;

/// Maximum number of header lines permitted before the blank header separator.
const MAX_HEADER_LINES: usize = 64;

/// Maximum length in bytes of a single framing header line.
const MAX_HEADER_LINE_BYTES: usize = 4 * 1024;

/// Reads one `Content-Length`-framed payload from `input`, returning `Ok(None)` on clean EOF
/// before any header bytes arrive.
///
/// # Errors
///
/// Returns [`io::Error`] if the stream ends mid-frame, omits `Content-Length`, exceeds header or
/// frame size bounds, or encounters an underlying read failure.
pub fn read_frame_bytes(input: &mut impl BufRead) -> io::Result<Option<Vec<u8>>> {
    let mut length: Option<usize> = None;
    let mut saw_any = false;
    for _ in 0..MAX_HEADER_LINES {
        let Some(line_bytes) = read_bounded_line(input, MAX_HEADER_LINE_BYTES)? else {
            if saw_any {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "unexpected EOF in frame header",
                ));
            }
            return Ok(None);
        };
        saw_any = true;
        let line = str::from_utf8(&line_bytes)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non-UTF-8 frame header"))?;
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            let Some(len) = length else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "a message without Content-Length",
                ));
            };
            if len > MAX_FRAME_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("frame length {len} exceeds maximum {MAX_FRAME_BYTES}"),
                ));
            }
            let mut body = vec![0_u8; len];
            input.read_exact(&mut body)?;
            return Ok(Some(body));
        }
        if let Some((name, value)) = trimmed.split_once(':')
            && name.trim().eq_ignore_ascii_case("Content-Length")
        {
            let parsed = value.trim().parse::<usize>().map_err(|_| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid Content-Length header value",
                )
            })?;
            length = Some(parsed);
        }
    }
    Err(io::Error::new(
        io::ErrorKind::InvalidData,
        "too many header lines before frame body",
    ))
}

/// Writes one `Content-Length`-framed payload to `output` and flushes it.
///
/// # Errors
///
/// Returns [`io::Error`] if `body` exceeds [`MAX_FRAME_BYTES`] or writing fails.
pub fn write_frame_bytes(output: &mut impl Write, body: &[u8]) -> io::Result<()> {
    if body.len() > MAX_FRAME_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "frame length {} exceeds maximum {MAX_FRAME_BYTES}",
                body.len()
            ),
        ));
    }
    write!(output, "Content-Length: {}\r\n\r\n", body.len())?;
    output.write_all(body)?;
    output.flush()
}

/// Reads and deserializes one JSON message from a `Content-Length`-framed stream.
///
/// # Errors
///
/// Returns [`io::Error`] on framing, UTF-8, JSON decoding, or I/O errors.
pub fn read_json_frame<T: DeserializeOwned>(input: &mut impl BufRead) -> io::Result<Option<T>> {
    let Some(bytes) = read_frame_bytes(input)? else {
        return Ok(None);
    };
    serde_json::from_slice(&bytes)
        .map(Some)
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))
}

/// Serializes `message` as JSON and writes it as a `Content-Length`-framed message.
///
/// # Errors
///
/// Returns [`io::Error`] if JSON serialization fails, the payload exceeds [`MAX_FRAME_BYTES`], or
/// writing fails.
pub fn write_json_frame<T: Serialize>(output: &mut impl Write, message: &T) -> io::Result<()> {
    let bytes = serde_json::to_vec(message)
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))?;
    write_frame_bytes(output, &bytes)
}

fn read_bounded_line(input: &mut impl BufRead, max_bytes: usize) -> io::Result<Option<Vec<u8>>> {
    let mut buf = Vec::new();
    let limit = u64::try_from(max_bytes)
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    let n = input.take(limit).read_until(b'\n', &mut buf)?;
    if n == 0 {
        return Ok(None);
    }
    if buf.len() > max_bytes && !buf.ends_with(b"\n") {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "frame header line exceeds maximum length",
        ));
    }
    Ok(Some(buf))
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;

    use serde_json::{Value, json};

    use super::*;

    #[test]
    fn roundtrips_json_frames_and_detects_clean_eof() {
        let mut wire = Vec::new();
        write_json_frame(&mut wire, &json!({"id": 1, "method": "ping"})).expect("write 1");
        write_json_frame(&mut wire, &json!({"id": 2, "result": "pong"})).expect("write 2");

        let mut reader = Cursor::new(wire);
        let first: Value = read_json_frame(&mut reader)
            .expect("read 1")
            .expect("present 1");
        let second: Value = read_json_frame(&mut reader)
            .expect("read 2")
            .expect("present 2");
        let eof: Option<Value> = read_json_frame(&mut reader).expect("clean eof");

        assert_eq!(first, json!({"id": 1, "method": "ping"}));
        assert_eq!(second, json!({"id": 2, "result": "pong"}));
        assert_eq!(eof, None);
    }

    #[test]
    fn rejects_oversized_content_length_without_allocating() {
        let raw = format!("Content-Length: {}\r\n\r\n{{}}", MAX_FRAME_BYTES + 1);
        let mut reader = Cursor::new(raw.into_bytes());
        let err = read_frame_bytes(&mut reader).expect_err("oversized frame must fail");
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    }

    #[test]
    fn rejects_missing_content_length() {
        let mut reader = Cursor::new(b"Content-Type: application/json\r\n\r\n{}".to_vec());
        let err = read_frame_bytes(&mut reader).expect_err("missing Content-Length");
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    }
}
