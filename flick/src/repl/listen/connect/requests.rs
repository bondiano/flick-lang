//! One-shot RPC response handling and feature negotiation with existing servers.

use serde_json::{Value, json};
use std::io::{self, BufReader, ErrorKind};

use super::{ClientConn, ConnectOptions, connect_oneshot, send_request_sync};

pub(super) fn execute(
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
    options: &ConnectOptions,
) -> io::Result<u8> {
    let request = |method: &str, params: &Value| {
        let response = send_request_sync(writer, reader, method, params)?;
        if let Some(error) = response.get("error") {
            return Ok(
                json!({"ok":false, "error": error["message"].as_str().unwrap_or("RPC error")}),
            );
        }
        response
            .get("result")
            .filter(|r| r.is_object())
            .cloned()
            .ok_or_else(|| io::Error::new(ErrorKind::InvalidData, "missing REPL response"))
    };
    let reply = connect_oneshot::execute(options, check_capabilities(request))?;
    connect_oneshot::emit(options, &reply)
}

/// Older servers ignore unknown parameters. Verify requested guarantees before
/// running user code, but never block an interrupt on a queued describe call.
fn check_capabilities(
    mut send: impl FnMut(&str, &Value) -> io::Result<Value>,
) -> impl FnMut(&str, &Value) -> io::Result<Value> {
    let mut description = None;
    move |method, params| {
        for (required, name) in [
            (params.get("timeoutMs").is_some(), "timeoutMs"),
            (params["stopOnError"] == true, "stopOnError"),
        ] {
            if required {
                if description.is_none() {
                    description = Some(send("describe", &json!({}))?);
                }
                if description
                    .as_ref()
                    .is_none_or(|d| d["capabilities"][name] != true)
                {
                    return Err(io::Error::other(format!(
                        "REPL server does not support {name}; restart the server with the current version of Flick"
                    )));
                }
            }
        }
        send(method, params)
    }
}

#[cfg(test)]
mod tests {
    use super::check_capabilities;
    use serde_json::json;

    #[test]
    fn legacy_server_must_not_run_unbounded_or_unchecked_evaluations() {
        let mut sent = Vec::new();
        {
            let mut request = check_capabilities(|method, _| {
                sent.push(method.to_owned());
                Ok(json!({"capabilities":{"eval":true,"evalBuffer":true}}))
            });
            request("interrupt", &json!({})).expect("interrupt");
            request("eval", &json!({"text":"1"})).expect("plain evaluation");
            request("evalBuffer", &json!({"stopOnError":false})).expect("keep going");
            for (method, params) in [
                ("eval", json!({"timeoutMs": 1})),
                ("evalBuffer", json!({"stopOnError":true})),
            ] {
                let err = request(method, &params).expect_err("missing capability");
                assert!(err.to_string().contains("restart the server"));
            }
        }
        assert_eq!(sent, ["interrupt", "eval", "evalBuffer", "describe"]);
    }
}
