//! Native HTTP server host operations of `flick-vm`: listeners the VM owns,
//! the requests their workers hand the owner VM, and its replies.

use std::mem;
use std::net::{SocketAddr, TcpListener};
use std::sync::Arc;
use std::time::Duration;

use flick_core::ir::Lit;
use flick_core::ir::memory::HostServiceIntrinsic;
use num_traits::ToPrimitive as _;

use flick_vm_core::{ClosureParts, Data, DurationData, Error, Heap, Value};
use flick_vm_stdlib::hooks::VmHooks;

use super::NativeHostTable;
use super::error_map::{expect_float, option_some, record_field};
use super::http_route::match_route;
use super::http_server::{CallbackFactory, HttpServer, Reply};
use super::http_values::{ResponseParts, request_record};
use flick_vm_stdlib::HostMode;

#[derive(Debug)]
pub(crate) struct HttpServerEntry {
    server: HttpServer,
    /// Held here rather than by the accept loop, so a hot swap of the
    /// handler's binding reaches the next request.
    handler: Value,
    /// The callback of every request, with the handler as its argument.
    respond: Value,
}

impl HttpServerEntry {
    pub(super) const fn local_addr(&self) -> SocketAddr {
        self.server.local
    }
}

/// A request the owner VM took and has not answered yet.
#[derive(Debug)]
pub(crate) struct HttpConnEntry {
    server: i64,
    reply: Reply,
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
    let Some(services) = super::table_mut(hooks) else {
        return Err(Error::UnsupportedOperation(
            "host HTTP server without host services",
        ));
    };
    match op {
        H::HttpBind => http_bind(heap, &args[0], &args[1], &args[2], services),
        H::HttpClose => http_close(heap, &args[0], services),
        H::HttpAccept => http_accept(heap, &args[0], services),
        H::HttpRespond => http_respond(heap, &args[0], &args[1], services),
        H::HttpHandler => {
            let entry = services
                .http_servers
                .get(&handle(&args[0])?)
                .ok_or_else(|| Error::UnsupportedPrimitive("unknown HTTP server handle".into()))?;
            heap.dup(&entry.handler)
        }
        _ => Err(Error::UnsupportedPrimitive(
            "unexpected http host service op".into(),
        )),
    }
}

fn handle(val: &Value) -> Result<i64, Error> {
    match val {
        Value::Int64(id) => Ok(*id),
        _ => Err(Error::UnsupportedPrimitive(
            "expected Int64 HTTP handle".into(),
        )),
    }
}

/// The grace period of `ServeOptions.gracefulShutdownTimeout`, if it names one.
fn grace_period(heap: &Heap, opts: &Value) -> Result<Option<Duration>, Error> {
    let Some(value) = option_some(heap, record_field(heap, opts, "gracefulShutdownTimeout")?)?
    else {
        return Ok(None);
    };
    let Value::Object(tok) = value else {
        return Err(Error::PatternKind("Duration"));
    };
    let millis = match &heap.object(tok.id())?.data {
        Data::Duration(DurationData::Millis(ms)) => *ms,
        Data::Duration(DurationData::Nanos(ns)) => ns.to_f64().unwrap_or(f64::MAX) / 1e6,
        Data::Duration(DurationData::Infinite) => f64::MAX,
        Data::Duration(DurationData::NegativeInfinite) => 0.0,
        _ => return Err(Error::PatternKind("Duration")),
    };
    Ok(Some(Duration::from_secs_f64(
        millis.clamp(0.0, 1e12) / 1000.0,
    )))
}

fn http_bind(
    heap: &mut Heap,
    opts: &Value,
    handler: &Value,
    respond: &Value,
    services: &mut NativeHostTable,
) -> Result<Value, Error> {
    let host = heap.string_lossy(record_field(heap, opts, "host")?)?;
    let port_f = expect_float(record_field(heap, opts, "port")?)?;
    let grace = grace_period(heap, opts)?;
    let callbacks = services.http_callbacks.take();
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
    let server = match HttpServer::start(listener, grace, callbacks) {
        Ok(server) => server,
        Err(io_err) => return serve_err(heap, &io_err.to_string()),
    };
    let bound_host = server.local.ip().to_string();
    let bound_port = f64::from(server.local.port());
    let server_id = services.alloc_handle();
    services.http_servers.insert(
        server_id,
        HttpServerEntry {
            server,
            handler: heap.dup(handler)?,
            respond: heap.dup(respond)?,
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

/// Stops the server; `false` while requests the owner took still run
/// within the grace period, `true` once its sockets and threads are gone.
fn http_close(
    heap: &mut Heap,
    server_val: &Value,
    services: &mut NativeHostTable,
) -> Result<Value, Error> {
    let server_id = handle(server_val)?;
    let Some(entry) = services.http_servers.get(&server_id) else {
        return Ok(Value::Bool(true));
    };
    entry.server.stop();
    if entry.server.draining() {
        return Ok(Value::Bool(false));
    }
    let mut entry = services
        .http_servers
        .remove(&server_id)
        .expect("server entry");
    services
        .http_conns
        .retain(|_, conn| conn.server != server_id);
    entry.server.finish();
    heap.drop_values(vec![entry.handler, entry.respond])?;
    Ok(Value::Bool(true))
}

fn http_accept(
    heap: &mut Heap,
    server_val: &Value,
    services: &mut NativeHostTable,
) -> Result<Value, Error> {
    let server_id = handle(server_val)?;
    let Some(entry) = services.http_servers.get(&server_id) else {
        let none = heap.construct("Prelude.Option.None", Vec::new())?;
        return heap.construct("Prelude.Result.Ok", vec![none]);
    };
    let Some(request) = entry.server.next_request() else {
        let inner_none = heap.construct("Prelude.Option.None", Vec::new())?;
        let outer_some = heap.construct("Prelude.Option.Some", vec![inner_none])?;
        return heap.construct("Prelude.Result.Ok", vec![outer_some]);
    };
    let conn_id = services.alloc_handle();
    let req_val = request_record(heap, conn_id, &request.remote, request.parsed)?;
    services.http_conns.insert(
        conn_id,
        HttpConnEntry {
            server: server_id,
            reply: request.reply,
        },
    );
    let inner_some = heap.construct("Prelude.Option.Some", vec![req_val])?;
    let outer_some = heap.construct("Prelude.Option.Some", vec![inner_some])?;
    heap.construct("Prelude.Result.Ok", vec![outer_some])
}

fn http_respond(
    heap: &mut Heap,
    conn_val: &Value,
    resp_val: &Value,
    services: &mut NativeHostTable,
) -> Result<Value, Error> {
    let parts = ResponseParts::read(heap, resp_val)?;
    if let Some(conn) = services.http_conns.remove(&handle(conn_val)?) {
        conn.reply.send(parts);
        if let Some(entry) = services.http_servers.get(&conn.server) {
            entry.server.answered();
        }
    }
    heap.construct("Prelude.Result.Ok", vec![Value::Unit])
}

impl NativeHostTable {
    /// Hands the next `HttpBind` the workers' callbacks of the server it
    /// starts: the owner certified them.
    pub(crate) fn offer_http_callbacks(&mut self, callbacks: Arc<dyn CallbackFactory>) {
        self.http_callbacks = Some(callbacks);
    }

    /// Hands each server whose handler is the old function of one of
    /// `relinks` its new value, so the next request runs the new code. Every
    /// server's workers hand requests to the owner from then on: a swap may
    /// change any code or global their snapshot holds.
    pub(crate) fn relink_http_handlers_inner(
        &mut self,
        heap: &mut Heap,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        for server in self.http_servers.values_mut() {
            server.server.decertify();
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
    pub(crate) fn take_http_handlers_inner(&mut self, roots: &mut Vec<Value>) {
        for server in self.http_servers.values_mut() {
            roots.push(mem::replace(&mut server.handler, Value::Unit));
            roots.push(mem::replace(&mut server.respond, Value::Unit));
        }
    }
}

#[cfg(test)]
mod tests {
    use std::net::TcpListener;

    use super::super::NativeHostTable;
    use super::{HttpServer, HttpServerEntry};
    use flick_vm_core::{Data, Heap, Value};
    use flick_vm_stdlib::host::NativeHostState as _;

    fn function(heap: &mut Heap, code: u32) -> Value {
        heap.allocate(Data::Closure {
            execution: 0,
            code,
            captures: Vec::new(),
        })
    }

    fn server(handler: Value) -> HttpServerEntry {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind a local port");
        HttpServerEntry {
            server: HttpServer::start(listener, None, None).expect("start a server"),
            handler,
            respond: Value::Unit,
        }
    }

    #[test]
    fn a_swap_hands_the_new_function_to_a_server_holding_the_old_one() {
        let mut heap = Heap::new();
        let mut services = NativeHostTable::new();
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
        services.take_http_handlers_inner(&mut roots);
        heap.drop_values(roots).expect("release");
        heap.finish().expect("no object leaks");
    }
}
