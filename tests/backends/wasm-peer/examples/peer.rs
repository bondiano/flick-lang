//! The Rust producer called by the Flick guest.
use flick_test_wasm_peer::exports::fixture::peer::text::Guest;

struct Peer;

impl Guest for Peer {
    fn tag(s: String) -> String {
        format!("Rust[{}]{s}", s.len())
    }
}

flick_test_wasm_peer::export!(Peer);
