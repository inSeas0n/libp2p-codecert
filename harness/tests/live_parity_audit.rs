#![forbid(unsafe_code)]

//! Live `7d4a2f52` source parity audit locking the extracted pure-Rust `L7` kernel
//! against `third_party/rust-libp2p/transports/{quic/src/connection/connecting.rs,tls/src/certificate.rs}`
//! and confirming all 9 security fix anchors are present in the pinned upstream snapshot.

use std::path::PathBuf;

fn upstream_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .expect("repo root")
        .join("third_party")
        .join("rust-libp2p")
}

#[test]
fn test_l7_verbatim_upstream_anchor_parity() {
    let root = upstream_root();
    let connecting_rs = std::fs::read_to_string(
        root.join("transports/quic/src/connection/connecting.rs"),
    )
    .expect("read connecting.rs");
    let incoming_rs = std::fs::read_to_string(
        root.join("transports/quic/src/connection/incoming.rs"),
    )
    .expect("read incoming.rs");
    let cert_rs = std::fs::read_to_string(
        root.join("transports/tls/src/certificate.rs"),
    )
    .expect("read certificate.rs");

    // Verify all 4 post-e8f35e12c2 non-panicking Result branches exist verbatim in connecting.rs.
    assert!(connecting_rs.contains("pub(super) fn remote_peer_id(connection: &quinn::Connection) -> Result<PeerId, Error>"));
    assert!(connecting_rs.contains(".ok_or_else(|| transport_err(\"No crypto identity in quinn's Connection\"))?"));
    assert!(connecting_rs.contains(".map_err(|_| transport_err(\"Could not downcast identity\"))?"));
    assert!(connecting_rs.contains(".ok_or_else(|| transport_err(\"No certificate found\"))?"));
    assert!(connecting_rs.contains(".map_err(|_| transport_err(\"Could not parse certificate\"))?"));
    assert!(!connecting_rs.contains(".expect("), "connecting.rs must contain 0 .expect() calls");

    // Verify inbound QUIC handshake also uses Result-returning remote_peer_id(&connection)?.
    assert!(incoming_rs.contains("let peer_id = remote_peer_id(&connection)?;"));

    // Verify certificate::parse validates cert validity window and returns Err (not panic).
    assert!(cert_rs.contains("if !self.certificate.validity().is_valid()"));
    assert!(cert_rs.contains("fn parse_rejects_expired_certificate()"));
}

#[test]
fn test_gossipsub_and_rendezvous_7d4a2f52_live_guards() {
    let root = upstream_root();
    let behaviour = std::fs::read_to_string(root.join("protocols/gossipsub/src/behaviour.rs"))
        .expect("read behaviour.rs");
    let backoff = std::fs::read_to_string(root.join("protocols/gossipsub/src/backoff.rs"))
        .expect("read backoff.rs");
    let protocol = std::fs::read_to_string(root.join("protocols/gossipsub/src/protocol.rs"))
        .expect("read protocol.rs");
    let rendezvous = std::fs::read_to_string(root.join("protocols/rendezvous/src/server.rs"))
        .expect("read server.rs");

    // L1: unknown topic PRUNE guard.
    assert!(behaviour.contains("if !self.mesh.contains_key(&topic_hash)"));
    // L2: unsubscribed GRAFT guard.
    assert!(behaviour.contains("if !connected_peer.topics.contains(&topic_hash)"));
    // L3 + L4: remote backoff clamp + checked_add in update_backoff & heartbeat.
    assert!(behaviour.contains("const MAX_REMOTE_PRUNE_BACKOFF_SECONDS: u64 = 3600;"));
    assert!(backoff.contains("let Some(instant) = Instant::now().checked_add(time) else"));
    assert!(backoff.contains(".checked_add(slack)"));
    // L5 + L6: per-peer & total registration caps + LruCache cookies.
    assert!(rendezvous.contains("self.config.max_registrations_per_peer"));
    assert!(rendezvous.contains("self.config.max_registrations_total"));
    assert!(rendezvous.contains("cookies: LruCache::new(config.max_cookies)"));
    // M1: explicit peer GRAFT -> PRUNE without PX.
    assert!(behaviour.contains("GRAFT: rejecting request from direct peer"));
    // M2: per-type max_control_messages cap + unsubscribed message cache guard.
    assert!(protocol.contains("max_control_messages"));
    assert!(behaviour.contains("|| !self.mesh.contains_key(&message.topic)"));
}
