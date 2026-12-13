//! Safe HTTP/1.1 request parser and response wire formatter for `flick-vm`.

use std::str;

/// Maximum HTTP request header block size (64 KiB).
const MAX_HEADER_BYTES: usize = 64 * 1024;

/// Maximum buffered HTTP request body size (16 MiB).
const MAX_BODY_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone)]
pub(crate) struct ParsedHttpRequest {
    pub(crate) method: String,
    pub(crate) url: String,
    pub(crate) headers: Vec<(String, String)>,
    pub(crate) body: Vec<u8>,
    pub(crate) keep_alive: bool,
}

struct ParsedHeaders {
    headers: Vec<(String, String)>,
    content_length: Option<usize>,
    chunked: bool,
    conn_close: bool,
    conn_keep_alive: bool,
}

fn parse_header_lines<'a>(
    lines: impl Iterator<Item = &'a str>,
) -> Result<ParsedHeaders, &'static str> {
    let mut headers: Vec<(String, String)> = Vec::new();
    let mut content_length: Option<usize> = None;
    let mut chunked = false;
    let mut conn_close = false;
    let mut conn_keep_alive = false;

    for line in lines {
        if line.is_empty() {
            continue;
        }
        let Some((raw_name, raw_val)) = line.split_once(':') else {
            return Err("malformed HTTP header line");
        };
        let name = raw_name.trim().to_ascii_lowercase();
        if name.is_empty() {
            return Err("empty HTTP header name");
        }
        let val = raw_val.trim().to_owned();
        if name == "content-length" {
            let parsed = val.parse::<usize>().map_err(|_| "invalid Content-Length")?;
            if parsed > MAX_BODY_BYTES {
                return Err("request body exceeds maximum size");
            }
            if let Some(prev) = content_length
                && prev != parsed
            {
                return Err("conflicting Content-Length headers");
            }
            content_length = Some(parsed);
        } else if name == "transfer-encoding" {
            if val
                .split(',')
                .any(|tok| tok.trim().eq_ignore_ascii_case("chunked"))
            {
                chunked = true;
            }
        } else if name == "connection" {
            for tok in val.split(',') {
                let t = tok.trim();
                if t.eq_ignore_ascii_case("close") {
                    conn_close = true;
                } else if t.eq_ignore_ascii_case("keep-alive") {
                    conn_keep_alive = true;
                }
            }
        }

        if let Some((_, existing)) = headers.iter_mut().find(|(k, _)| k == &name) {
            let sep = if name == "cookie" { "; " } else { ", " };
            existing.push_str(sep);
            existing.push_str(&val);
        } else {
            headers.push((name, val));
        }
    }

    Ok(ParsedHeaders {
        headers,
        content_length,
        chunked,
        conn_close,
        conn_keep_alive,
    })
}

/// Attempts to parse one complete HTTP/1.x request from `buf`, draining the
/// consumed bytes when complete. Returns `Ok(None)` when more bytes are needed.
pub(super) fn try_parse_http_request(
    buf: &mut Vec<u8>,
) -> Result<Option<ParsedHttpRequest>, &'static str> {
    let Some(header_end) = find_subslice(buf, b"\r\n\r\n") else {
        if buf.len() > MAX_HEADER_BYTES {
            return Err("request header block exceeds 64 KiB");
        }
        return Ok(None);
    };
    if header_end > MAX_HEADER_BYTES {
        return Err("request header block exceeds 64 KiB");
    }

    let head_str = str::from_utf8(&buf[..header_end]).map_err(|_| "non-ASCII HTTP headers")?;
    let mut lines = head_str.split("\r\n");
    let req_line = lines.next().ok_or("empty request line")?;
    let mut parts = req_line.split_whitespace();
    let method = parts.next().ok_or("missing HTTP method")?.to_owned();
    let url = parts.next().ok_or("missing request target")?.to_owned();
    let version = parts.next().ok_or("missing HTTP version")?;
    if parts.next().is_some() {
        return Err("malformed HTTP request line");
    }
    if !matches!(
        method.as_str(),
        "GET" | "POST" | "PUT" | "DELETE" | "PATCH" | "HEAD" | "OPTIONS" | "TRACE" | "QUERY"
    ) {
        return Err("unsupported HTTP method");
    }
    if !matches!(version, "HTTP/1.1" | "HTTP/1.0") {
        return Err("unsupported HTTP version");
    }
    let is_http11 = version == "HTTP/1.1";
    let hdr = parse_header_lines(lines)?;

    let body_start = header_end + 4;
    let (body, total_consumed) = if hdr.chunked {
        let Some((decoded, consumed_body)) = try_decode_chunked(&buf[body_start..])? else {
            if buf.len().saturating_sub(body_start) > MAX_BODY_BYTES {
                return Err("chunked body exceeds maximum size");
            }
            return Ok(None);
        };
        (decoded, body_start + consumed_body)
    } else {
        let len = hdr.content_length.unwrap_or(0);
        let needed = body_start
            .checked_add(len)
            .ok_or("request length overflow")?;
        if buf.len() < needed {
            return Ok(None);
        }
        (buf[body_start..needed].to_vec(), needed)
    };

    buf.drain(..total_consumed);
    let keep_alive = if hdr.conn_close {
        false
    } else if is_http11 {
        true
    } else {
        hdr.conn_keep_alive
    };

    Ok(Some(ParsedHttpRequest {
        method,
        url,
        headers: hdr.headers,
        body,
        keep_alive,
    }))
}

/// Whether `buf` holds the whole head of a request.
pub(super) fn head_complete(buf: &[u8]) -> bool {
    find_subslice(buf, b"\r\n\r\n").is_some()
}

fn try_decode_chunked(slice: &[u8]) -> Result<Option<(Vec<u8>, usize)>, &'static str> {
    let mut pos = 0usize;
    let mut out = Vec::new();
    loop {
        let Some(line_rel) = find_subslice(&slice[pos..], b"\r\n") else {
            return Ok(None);
        };
        let size_line =
            str::from_utf8(&slice[pos..pos + line_rel]).map_err(|_| "invalid chunk size")?;
        let hex_part = size_line.split(';').next().unwrap_or("").trim();
        let chunk_len = usize::from_str_radix(hex_part, 16).map_err(|_| "malformed chunk size")?;
        pos += line_rel + 2;
        if chunk_len == 0 {
            // Drain optional trailer headers terminated by an empty CRLF line.
            loop {
                let Some(tr_rel) = find_subslice(&slice[pos..], b"\r\n") else {
                    return Ok(None);
                };
                pos += tr_rel + 2;
                if tr_rel == 0 {
                    return Ok(Some((out, pos)));
                }
            }
        }
        if out.len().saturating_add(chunk_len) > MAX_BODY_BYTES {
            return Err("chunked request body exceeds maximum size");
        }
        let Some(end_chunk) = pos.checked_add(chunk_len).and_then(|n| n.checked_add(2)) else {
            return Err("chunked request overflow");
        };
        if slice.len() < end_chunk {
            return Ok(None);
        }
        if &slice[pos + chunk_len..end_chunk] != b"\r\n" {
            return Err("missing chunk CRLF terminator");
        }
        out.extend_from_slice(&slice[pos..pos + chunk_len]);
        pos = end_chunk;
    }
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn sanitize_header_text(raw: &str) -> String {
    raw.chars()
        .filter(|&c| c != '\r' && c != '\n' && c != '\0')
        .collect()
}

const fn default_reason_phrase(status: i32) -> &'static str {
    match status {
        201 => "Created",
        202 => "Accepted",
        204 => "No Content",
        205 => "Reset Content",
        301 => "Moved Permanently",
        302 => "Found",
        304 => "Not Modified",
        400 => "Bad Request",
        401 => "Unauthorized",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        413 => "Payload Too Large",
        499 => "Client Closed Request",
        500 => "Internal Server Error",
        502 => "Bad Gateway",
        503 => "Service Unavailable",
        _ => "OK",
    }
}

/// Formats an HTTP/1.1 response onto a byte buffer ready for socket transmission.
pub(super) fn format_http_response(
    status: i32,
    status_text: Option<&str>,
    headers: &[(String, String)],
    default_content_type: Option<&str>,
    body: &[u8],
    omit_body: bool,
    keep_alive: bool,
) -> Vec<u8> {
    let code = if (100..=999).contains(&status) {
        status
    } else {
        500
    };
    let statusless_body = (100..200).contains(&code) || matches!(code, 204 | 205 | 304);
    let suppress_body = omit_body || statusless_body;
    let reason = status_text
        .map(sanitize_header_text)
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| default_reason_phrase(code).to_owned());

    let mut out = Vec::with_capacity(192 + if suppress_body { 0 } else { body.len() });
    out.extend_from_slice(format!("HTTP/1.1 {code} {reason}\r\n").as_bytes());

    let mut has_content_type = false;
    let mut has_content_length = false;
    let mut has_connection = false;

    for (raw_k, raw_v) in headers {
        let k = sanitize_header_text(raw_k);
        if k.is_empty() {
            continue;
        }
        if k.eq_ignore_ascii_case("content-type") {
            has_content_type = true;
        } else if k.eq_ignore_ascii_case("content-length") {
            has_content_length = true;
        } else if k.eq_ignore_ascii_case("connection") {
            has_connection = true;
        }
        let v = sanitize_header_text(raw_v);
        out.extend_from_slice(k.as_bytes());
        out.extend_from_slice(b": ");
        out.extend_from_slice(v.as_bytes());
        out.extend_from_slice(b"\r\n");
    }

    if !has_content_type
        && !statusless_body
        && let Some(ct) = default_content_type
        && !ct.is_empty()
    {
        out.extend_from_slice(b"content-type: ");
        out.extend_from_slice(sanitize_header_text(ct).as_bytes());
        out.extend_from_slice(b"\r\n");
    }

    if !has_content_length && !statusless_body {
        out.extend_from_slice(format!("content-length: {}\r\n", body.len()).as_bytes());
    }

    if !has_connection {
        if keep_alive {
            out.extend_from_slice(b"connection: keep-alive\r\n");
        } else {
            out.extend_from_slice(b"connection: close\r\n");
        }
    }

    out.extend_from_slice(b"\r\n");
    if !suppress_body {
        out.extend_from_slice(body);
    }
    out
}
