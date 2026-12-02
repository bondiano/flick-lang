//! Native Rust nonblocking HTTP/1.1 TCP server host operations for `flick-vm`.

use std::io::{self, ErrorKind, Read as _, Write as _};
use std::mem;
use std::net::{Shutdown, TcpListener, TcpStream};
use std::thread;
use std::time::Duration;

use flick_core::ir::Lit;
use flick_core::ir::memory::HostServiceIntrinsic;

use crate::stdlib::hooks::VmHooks;
use crate::tier0::{ClosureParts, Error, Heap, Value};

use super::error_map::{
    bytes_from_int_list, decode_utf8_bom, expect_float, expect_int, int_list_from_bytes,
    list_slice, option_some, record_field,
};
use super::http_parse::{ParsedHttpRequest, format_http_response, try_parse_http_request};
use super::http_route::match_route;
use super::{HostMode, HostServices};

const MAX_ACCEPTS_PER_POLL: usize = 16;
const BAD_REQUEST_WIRE: &[u8] =
    b"HTTP/1.1 400 Bad Request\r\ncontent-length: 0\r\nconnection: close\r\n\r\n";

#[derive(Debug)]
pub(crate) struct HttpServerEntry {
    listener: TcpListener,
    conns: Vec<i64>,
    /// Held here rather than by the accept loop, so a hot swap of the
    /// handler's binding reaches the next request.
    handler: Value,
}

#[derive(Debug)]
pub(crate) struct HttpConnEntry {
    stream: TcpStream,
    remote_addr: String,
    read_buf: Vec<u8>,
    in_flight: bool,
    keep_alive: bool,
}

impl HttpConnEntry {
    pub(crate) fn shutdown(&self) {
        let _ = self.stream.shutdown(Shutdown::Both);
    }
}

pub(super) fn run(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    if op == H::HttpRouteMatch {
        return match_route(heap, args);
    }
    if hooks.host_mode() == HostMode::Deterministic {
        return Err(Error::UnsupportedOperation(
            "host HTTP server in deterministic mode",
        ));
    }
    match op {
        H::HttpBind => http_bind(heap, &args[0], &args[1], &args[2], hooks),
        H::HttpClose => http_close(heap, &args[0], hooks),
        H::HttpAccept => http_accept(heap, &args[0], hooks),
        H::HttpRespond => http_respond(heap, &args[0], &args[1], hooks),
        H::HttpHandler => http_handler(heap, &args[0], hooks),
        _ => Err(Error::UnsupportedPrimitive(
            "unexpected http host service op".into(),
        )),
    }
}

fn http_bind(
    heap: &mut Heap,
    host_val: &Value,
    port_val: &Value,
    handler: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let host = heap.string_lossy(host_val)?;
    let port_f = expect_float(port_val)?;
    if !port_f.is_finite() || !(0.0..=65535.0).contains(&port_f) || port_f.fract() != 0.0 {
        return serve_err(heap, &format!("invalid TCP port: {port_f}"));
    }
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "validated integer float in 0..=65535"
    )]
    let port_u16 = port_f as u16;
    let bind_host = if host.is_empty() {
        "0.0.0.0"
    } else {
        host.as_str()
    };
    let listener = match TcpListener::bind((bind_host, port_u16)) {
        Ok(l) => l,
        Err(io_err) => return serve_err(heap, &io_err.to_string()),
    };
    if let Err(io_err) = listener.set_nonblocking(true) {
        return serve_err(heap, &io_err.to_string());
    }
    let local_addr = match listener.local_addr() {
        Ok(a) => a,
        Err(io_err) => return serve_err(heap, &io_err.to_string()),
    };
    let bound_host = local_addr.ip().to_string();
    let bound_port = f64::from(local_addr.port());

    let Some(services) = hooks.host_services() else {
        return serve_err(heap, "host services unavailable");
    };
    let server_id = services.alloc_handle();
    services.http_servers.insert(
        server_id,
        HttpServerEntry {
            listener,
            conns: Vec::new(),
            handler: heap.dup(handler)?,
        },
    );

    let host_lit = heap.literal(&Lit::String(bound_host))?;
    let tup = heap.construct(
        "$tuple",
        vec![Value::Int64(server_id), host_lit, Value::Float(bound_port)],
    )?;
    heap.construct("Prelude.Result.Ok", vec![tup])
}

fn serve_err(heap: &mut Heap, msg: &str) -> Result<Value, Error> {
    let msg_v = heap.literal(&Lit::String(msg.to_owned()))?;
    let err_v = heap.construct("Http.ServerError.ServeError.ServeError", vec![msg_v])?;
    heap.construct("Prelude.Result.Err", vec![err_v])
}

fn http_close(
    heap: &mut Heap,
    server_val: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let Value::Int64(server_id) = server_val else {
        return Err(Error::UnsupportedPrimitive(
            "expected Int64 server handle".into(),
        ));
    };
    if let Some(services) = hooks.host_services()
        && let Some(entry) = services.http_servers.remove(server_id)
    {
        for conn_id in entry.conns {
            if let Some(conn) = services.http_conns.remove(&conn_id) {
                conn.shutdown();
            }
        }
        heap.drop_value(entry.handler)?;
    }
    Ok(Value::Unit)
}

fn http_handler(
    heap: &mut Heap,
    server_val: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let Value::Int64(server_id) = server_val else {
        return Err(Error::UnsupportedPrimitive(
            "expected Int64 server handle".into(),
        ));
    };
    let entry = hooks
        .host_services()
        .and_then(|services| services.http_servers.get(server_id))
        .ok_or_else(|| Error::UnsupportedPrimitive("unknown HTTP server handle".into()))?;
    heap.dup(&entry.handler)
}

impl super::HostServices {
    /// Hands each server whose handler is the old function of one of
    /// `relinks` its new value, so the next request runs the new code.
    pub(crate) fn relink_http_handlers(
        &mut self,
        heap: &mut Heap,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        for server in self.http_servers.values_mut() {
            let Some(held) = heap.closure_parts(&server.handler) else {
                continue;
            };
            if let Some((_, new)) = relinks.iter().find(|(old, _)| *old == held) {
                let old = mem::replace(&mut server.handler, heap.dup(new)?);
                heap.drop_value(old)?;
            }
        }
        Ok(())
    }

    /// Moves the handlers of servers still open into `roots`, for a cleanup
    /// that releases them with the other roots.
    pub(crate) fn take_http_handlers(&mut self, roots: &mut Vec<Value>) {
        for server in self.http_servers.values_mut() {
            roots.push(mem::replace(&mut server.handler, Value::Unit));
        }
    }
}

fn drain_new_tcp_conns(services: &mut HostServices, server_id: i64) {
    let mut accepted = Vec::new();
    if let Some(srv) = services.http_servers.get(&server_id) {
        for _ in 0..MAX_ACCEPTS_PER_POLL {
            match srv.listener.accept() {
                Ok((stream, peer)) => {
                    let _ = stream.set_nonblocking(true);
                    let _ = stream.set_nodelay(true);
                    accepted.push((stream, peer.ip().to_string()));
                }
                Err(err) if err.kind() == ErrorKind::WouldBlock => break,
                Err(_) => break,
            }
        }
    }
    for (stream, remote_addr) in accepted {
        let conn_id = services.alloc_handle();
        if let Some(srv) = services.http_servers.get_mut(&server_id) {
            srv.conns.push(conn_id);
        }
        services.http_conns.insert(
            conn_id,
            HttpConnEntry {
                stream,
                remote_addr,
                read_buf: Vec::with_capacity(2048),
                in_flight: false,
                keep_alive: true,
            },
        );
    }
}

fn http_accept(
    heap: &mut Heap,
    server_val: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let Value::Int64(server_id) = server_val else {
        return Err(Error::UnsupportedPrimitive(
            "expected Int64 server handle".into(),
        ));
    };
    let Some(services) = hooks.host_services() else {
        let none = heap.construct("Prelude.Option.None", Vec::new())?;
        return heap.construct("Prelude.Result.Ok", vec![none]);
    };
    if !services.http_servers.contains_key(server_id) {
        let none = heap.construct("Prelude.Option.None", Vec::new())?;
        return heap.construct("Prelude.Result.Ok", vec![none]);
    }

    drain_new_tcp_conns(services, *server_id);

    let conn_ids: Vec<i64> = services
        .http_servers
        .get(server_id)
        .map_or_else(Vec::new, |s| s.conns.clone());
    let mut closed_conns: Vec<i64> = Vec::new();
    let mut ready_req: Option<(i64, String, ParsedHttpRequest)> = None;

    for conn_id in conn_ids {
        let Some(conn) = services.http_conns.get_mut(&conn_id) else {
            closed_conns.push(conn_id);
            continue;
        };
        if conn.in_flight {
            continue;
        }
        let mut scratch = [0u8; 8192];
        let mut peer_eof = false;
        loop {
            match conn.stream.read(&mut scratch) {
                Ok(0) => {
                    peer_eof = true;
                    break;
                }
                Ok(n) => {
                    conn.read_buf.extend_from_slice(&scratch[..n]);
                    if conn.read_buf.len() > 17 * 1024 * 1024 {
                        break;
                    }
                }
                Err(err) if err.kind() == ErrorKind::WouldBlock => break,
                Err(err) if err.kind() == ErrorKind::Interrupted => {}
                Err(_) => {
                    peer_eof = true;
                    break;
                }
            }
        }
        match try_parse_http_request(&mut conn.read_buf) {
            Ok(Some(parsed)) => {
                conn.in_flight = true;
                conn.keep_alive = parsed.keep_alive && !peer_eof;
                ready_req = Some((conn_id, conn.remote_addr.clone(), parsed));
                break;
            }
            Ok(None) => {
                if peer_eof {
                    conn.shutdown();
                    closed_conns.push(conn_id);
                }
            }
            Err(_) => {
                let _ = write_all_nonblocking(&mut conn.stream, BAD_REQUEST_WIRE);
                conn.shutdown();
                closed_conns.push(conn_id);
            }
        }
    }

    if !closed_conns.is_empty() {
        for cid in &closed_conns {
            services.http_conns.remove(cid);
        }
        if let Some(srv) = services.http_servers.get_mut(server_id) {
            srv.conns.retain(|id| !closed_conns.contains(id));
        }
    }

    let Some((conn_id, remote_addr, parsed)) = ready_req else {
        let inner_none = heap.construct("Prelude.Option.None", Vec::new())?;
        let outer_some = heap.construct("Prelude.Option.Some", vec![inner_none])?;
        return heap.construct("Prelude.Result.Ok", vec![outer_some]);
    };

    let req_val = build_request_record(heap, conn_id, remote_addr, parsed)?;
    let inner_some = heap.construct("Prelude.Option.Some", vec![req_val])?;
    let outer_some = heap.construct("Prelude.Option.Some", vec![inner_some])?;
    heap.construct("Prelude.Result.Ok", vec![outer_some])
}

fn build_request_record(
    heap: &mut Heap,
    conn_id: i64,
    remote_addr: String,
    parsed: ParsedHttpRequest,
) -> Result<Value, Error> {
    let body_text_str = decode_utf8_bom(&parsed.body);
    let body_bytes = int_list_from_bytes(heap, &parsed.body)?;
    let body_text = heap.literal(&Lit::String(body_text_str))?;

    let mut hdr_pairs = Vec::with_capacity(parsed.headers.len());
    for (k, v) in parsed.headers {
        let kv = heap.literal(&Lit::String(k))?;
        let vv = heap.literal(&Lit::String(v))?;
        hdr_pairs.push(heap.construct("$tuple", vec![kv, vv])?);
    }
    let headers_val = heap.construct("$list", hdr_pairs)?;

    let method_tag = format!("Http.Method.Method.{}", parsed.method);
    let method_val = heap.construct(&method_tag, Vec::new())?;
    let orig_url = heap.literal(&Lit::String(parsed.url.clone()))?;
    let url_val = heap.literal(&Lit::String(parsed.url))?;
    let remote_str = heap.literal(&Lit::String(remote_addr))?;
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

fn http_respond(
    heap: &mut Heap,
    conn_val: &Value,
    resp_val: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let Value::Int64(conn_id) = conn_val else {
        return Err(Error::UnsupportedPrimitive(
            "expected Int64 conn handle".into(),
        ));
    };
    let status = expect_int(record_field(heap, resp_val, "status")?)?;
    let status_text = match option_some(heap, record_field(heap, resp_val, "statusText")?)? {
        Some(v) => Some(heap.string_lossy(v)?),
        None => None,
    };
    let default_ct = match option_some(heap, record_field(heap, resp_val, "contentType")?)? {
        Some(v) => Some(heap.string_lossy(v)?),
        None => None,
    };
    let omit_body = match record_field(heap, resp_val, "omitBody") {
        Ok(Value::Bool(b)) => *b,
        _ => false,
    };

    let hdr_items = list_slice(heap, record_field(heap, resp_val, "headers")?)?;
    let mut headers = Vec::with_capacity(hdr_items.len());
    for pair in hdr_items {
        let k = heap.string_lossy(heap.field(pair, 0)?)?;
        let v = heap.string_lossy(heap.field(pair, 1)?)?;
        headers.push((k, v));
    }

    let body_kind = expect_int(record_field(heap, resp_val, "bodyKind")?)?;
    let body_vec: Vec<u8> = match body_kind {
        1 => heap
            .string_lossy(record_field(heap, resp_val, "bodyText")?)?
            .into_bytes(),
        2 => bytes_from_int_list(heap, record_field(heap, resp_val, "bodyBytes")?)?,
        _ => Vec::new(),
    };

    if let Some(services) = hooks.host_services() {
        let mut close_conn = false;
        if let Some(conn) = services.http_conns.get_mut(conn_id) {
            let wire = format_http_response(
                status,
                status_text.as_deref(),
                &headers,
                default_ct.as_deref(),
                &body_vec,
                omit_body,
                conn.keep_alive,
            );
            if write_all_nonblocking(&mut conn.stream, &wire).is_err() || !conn.keep_alive {
                conn.shutdown();
                close_conn = true;
            } else {
                conn.in_flight = false;
            }
        }
        if close_conn {
            services.http_conns.remove(conn_id);
        }
    }
    heap.construct("Prelude.Result.Ok", vec![Value::Unit])
}

fn write_all_nonblocking(stream: &mut TcpStream, mut data: &[u8]) -> io::Result<()> {
    let mut retries = 0u32;
    while !data.is_empty() {
        match stream.write(data) {
            Ok(0) => return Err(io::Error::from(ErrorKind::WriteZero)),
            Ok(n) => {
                data = &data[n..];
                retries = 0;
            }
            Err(err) if err.kind() == ErrorKind::Interrupted => {}
            Err(err) if err.kind() == ErrorKind::WouldBlock => {
                retries += 1;
                if retries > 2_000 {
                    return Err(err);
                }
                thread::sleep(Duration::from_micros(250));
            }
            Err(err) => return Err(err),
        }
    }
    stream.flush()
}

#[cfg(test)]
mod tests {
    use std::net::TcpListener;

    use super::super::HostServices;
    use super::HttpServerEntry;
    use crate::tier0::{Data, Heap, Value};

    fn function(heap: &mut Heap, code: u32) -> Value {
        heap.allocate(Data::Closure {
            execution: 0,
            code,
            captures: Vec::new(),
        })
    }

    fn server(handler: Value) -> HttpServerEntry {
        HttpServerEntry {
            listener: TcpListener::bind("127.0.0.1:0").expect("bind a local port"),
            conns: Vec::new(),
            handler,
        }
    }

    #[test]
    fn a_swap_hands_the_new_function_to_a_server_holding_the_old_one() {
        let mut heap = Heap::new();
        let mut services = HostServices::new();
        // the global's object, and the same function allocated again for the server
        let old = function(&mut heap, 1);
        let held = function(&mut heap, 1);
        let other = function(&mut heap, 2);
        let new = function(&mut heap, 3);
        services.http_servers.insert(1, server(held));
        services.http_servers.insert(2, server(other));

        let old_parts = heap.closure_parts(&old).expect("a closure");
        services
            .relink_http_handlers(&mut heap, &[(old_parts, new.representation())])
            .expect("relink");

        let code = |id| {
            heap.closure_parts(&services.http_servers[&id].handler)
                .map(|p| p.0)
        };
        assert_eq!(
            code(1),
            Some(3),
            "the server of the old function serves the new one"
        );
        assert_eq!(code(2), Some(2), "a server of another function keeps it");
        let mut roots = vec![old, new];
        services.take_http_handlers(&mut roots);
        heap.drop_values(roots).expect("release");
        heap.finish().expect("no object leaks");
    }
}
