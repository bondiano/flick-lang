//! An HTTP server that mirrors the objects of a store.

use std::io::{self, Read};
use std::path::Path;
use std::time::Duration;

use flick_core::ir::identity::{ContentId, DecodeLimits, DirectoryHost, StoreHost};

/// The agent of a remote cache: no redirects, and five seconds at most.
pub(crate) fn agent() -> ureq::Agent {
    ureq::AgentBuilder::new()
        .user_agent(concat!("flick/", env!("CARGO_PKG_VERSION")))
        .redirects(0)
        .timeout(Duration::from_secs(5))
        .build()
}

/// Whether `endpoint` is an HTTPS address, or HTTP on this machine, with no
/// credentials, query or fragment.
pub(crate) fn plain_endpoint(agent: &ureq::Agent, endpoint: &str) -> bool {
    let Ok(base) = agent.get(endpoint).request_url() else {
        return false;
    };
    let url = base.as_url();
    url.query().is_none()
        && url.fragment().is_none()
        && url.username().is_empty()
        && url.password().is_none()
        && (base.scheme() == "https" || (base.scheme() == "http" && base.host() == "127.0.0.1"))
}

/// Objects at `<base>/cas/v1/objects/…`, the places they have in a store.
#[derive(Clone)]
pub(crate) struct HttpHost {
    base: String,
    token: Option<String>,
    agent: ureq::Agent,
}

impl HttpHost {
    pub(crate) const fn new(base: String, token: Option<String>, agent: ureq::Agent) -> Self {
        Self { base, token, agent }
    }

    fn url(&self, id: ContentId) -> String {
        // the object's place in any store, with `/` on every host
        let place = DirectoryHost::new(Path::new("")).path(id);
        let parts: Vec<_> = place.iter().map(|part| part.to_string_lossy()).collect();
        format!("{}/{}", self.base, parts.join("/"))
    }

    /// The response to `method` on the place of `id`, sending `body` if
    /// any; `None` for no object.
    fn call(
        &self,
        method: &str,
        id: ContentId,
        body: Option<&[u8]>,
    ) -> io::Result<Option<ureq::Response>> {
        let mut request = self.agent.request(method, &self.url(id));
        if let Some(token) = &self.token {
            request = request.set("Authorization", &format!("Bearer {token}"));
        }
        let refused = |kind, status| io::Error::new(kind, format!("status {status}"));
        let response = match body {
            Some(bytes) => request.send_bytes(bytes),
            None => request.call(),
        };
        match response {
            Ok(response) if response.status() < 300 => Ok(Some(response)),
            Ok(response) => Err(refused(io::ErrorKind::InvalidData, response.status())),
            Err(ureq::Error::Status(404, _)) => Ok(None),
            Err(ureq::Error::Status(status @ (401 | 403), _)) => {
                Err(refused(io::ErrorKind::PermissionDenied, status))
            }
            Err(ureq::Error::Status(status, _)) => Err(refused(io::ErrorKind::InvalidData, status)),
            Err(ureq::Error::Transport(failure)) => Err(io::Error::other(failure.to_string())),
        }
    }
}

impl StoreHost for HttpHost {
    fn contains(&self, id: ContentId) -> io::Result<bool> {
        Ok(self.call("HEAD", id, None)?.is_some())
    }

    fn read(&self, id: ContentId) -> io::Result<Option<Vec<u8>>> {
        let Some(response) = self.call("GET", id, None)? else {
            return Ok(None);
        };
        let limit = DecodeLimits::DEFAULT.max_bytes;
        let mut bytes = Vec::new();
        (response.into_reader())
            .take(limit as u64 + 1)
            .read_to_end(&mut bytes)?;
        if bytes.len() > limit {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("larger than {limit} bytes"),
            ));
        }
        Ok(Some(bytes))
    }

    fn write(&self, id: ContentId, bytes: &[u8]) -> io::Result<()> {
        match self.call("PUT", id, Some(bytes))? {
            Some(_) => Ok(()),
            None => Err(io::Error::new(io::ErrorKind::InvalidData, "status 404")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{agent, plain_endpoint};

    #[test]
    fn only_a_plain_https_or_local_http_endpoint_is_asked() {
        let agent = agent();
        for endpoint in ["https://cache.example.com/flick", "http://127.0.0.1:8080/"] {
            assert!(plain_endpoint(&agent, endpoint), "{endpoint}");
        }
        for endpoint in [
            "not a url",
            "http://cache.example.com/",
            "http://localhost:8080/",
            "ftp://cache.example.com/",
            "https://user:secret@cache.example.com/",
            "https://cache.example.com/?key=1",
            "https://cache.example.com/#part",
        ] {
            assert!(!plain_endpoint(&agent, endpoint), "{endpoint}");
        }
    }
}
