//! The request records and response parts the native HTTP server moves
//! between sockets and VM heaps, for the owner VM and the worker VMs alike.

use flick_core::ir::Lit;

use crate::reference::{Error, Heap, Value};

use super::error_map::{
    bytes_from_int_list, decode_utf8_bom, expect_int, int_list_from_bytes, list_slice, option_some,
    record_field,
};
use super::http_parse::{ParsedHttpRequest, format_http_response};

/// A response a callback returned, read off its VM heap.
#[derive(Debug)]
pub(crate) struct ResponseParts {
    status: i32,
    status_text: Option<String>,
    headers: Vec<(String, String)>,
    content_type: Option<String>,
    body: Vec<u8>,
    omit_body: bool,
}

impl ResponseParts {
    /// Reads a `ServerResponse` record.
    pub(crate) fn read(heap: &Heap, resp: &Value) -> Result<Self, Error> {
        let status = expect_int(record_field(heap, resp, "status")?)?;
        let status_text = match option_some(heap, record_field(heap, resp, "statusText")?)? {
            Some(v) => Some(heap.string_lossy(v)?),
            None => None,
        };
        let content_type = match option_some(heap, record_field(heap, resp, "contentType")?)? {
            Some(v) => Some(heap.string_lossy(v)?),
            None => None,
        };
        let omit_body = matches!(record_field(heap, resp, "omitBody"), Ok(Value::Bool(true)));
        let items = list_slice(heap, record_field(heap, resp, "headers")?)?;
        let mut headers = Vec::with_capacity(items.len());
        for pair in items {
            let k = heap.string_lossy(heap.field(pair, 0)?)?;
            let v = heap.string_lossy(heap.field(pair, 1)?)?;
            headers.push((k, v));
        }
        let body = match expect_int(record_field(heap, resp, "bodyKind")?)? {
            1 => heap
                .string_lossy(record_field(heap, resp, "bodyText")?)?
                .into_bytes(),
            2 => bytes_from_int_list(heap, record_field(heap, resp, "bodyBytes")?)?,
            _ => Vec::new(),
        };
        Ok(Self {
            status,
            status_text,
            headers,
            content_type,
            body,
            omit_body,
        })
    }

    /// The response on the wire; `keep_alive` decides its `connection` header.
    pub(crate) fn wire(&self, keep_alive: bool) -> Vec<u8> {
        format_http_response(
            self.status,
            self.status_text.as_deref(),
            &self.headers,
            self.content_type.as_deref(),
            &self.body,
            self.omit_body,
            keep_alive,
        )
    }
}

/// The `ServerRequest` record of `parsed`, answered through `conn_id`.
pub(crate) fn request_record(
    heap: &mut Heap,
    conn_id: i64,
    remote_addr: &str,
    parsed: ParsedHttpRequest,
) -> Result<Value, Error> {
    let body_text = heap.literal(&Lit::String(decode_utf8_bom(&parsed.body)))?;
    let body_bytes = int_list_from_bytes(heap, &parsed.body)?;

    let mut hdr_pairs = Vec::with_capacity(parsed.headers.len());
    for (k, v) in parsed.headers {
        let kv = heap.literal(&Lit::String(k))?;
        let vv = heap.literal(&Lit::String(v))?;
        hdr_pairs.push(heap.construct("$tuple", vec![kv, vv])?);
    }
    let headers_val = heap.construct("$list", hdr_pairs)?;

    let method_val =
        heap.construct(&format!("Http.Method.Method.{}", parsed.method), Vec::new())?;
    let orig_url = heap.literal(&Lit::String(parsed.url.clone()))?;
    let url_val = heap.literal(&Lit::String(parsed.url))?;
    let remote_str = heap.literal(&Lit::String(remote_addr.to_owned()))?;
    let remote_opt = heap.construct("Prelude.Option.Some", vec![remote_str])?;

    // Canonical alphabetical field order for `Data::Record`.
    Ok(heap.allocate_record(vec![
        ("bodyBytes".into(), body_bytes),
        ("bodyText".into(), body_text),
        ("connId".into(), Value::Int64(conn_id)),
        ("headers".into(), headers_val),
        ("method".into(), method_val),
        ("originalUrl".into(), orig_url),
        ("remoteAddress".into(), remote_opt),
        ("url".into(), url_val),
    ]))
}
