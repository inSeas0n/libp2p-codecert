#![forbid(unsafe_code)]

//! Verbatim extracted pure-Rust `post_handshake_cert_expiry` kernel (`L7`, `CVE-2026-61544`,
//! commit `e8f35e12c2`), mirroring `transports/quic/src/connection/connecting.rs:55-78` and
//! `transports/tls/src/certificate.rs:124-132,379-385` with zero `aws-lc-sys` dependencies.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CertWindow {
    pub not_before: u64,
    pub not_after: u64,
    pub peer_id: u64,
    pub has_identity: bool,
    pub downcast_ok: bool,
    pub has_cert: bool,
    pub sig_valid: bool,
    pub has_libp2p_ext: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuicPeerError {
    NoCryptoIdentity,
    DowncastFailed,
    NoCertificate,
    ParseOrExpired,
}

/// Mirrors `transports/tls/src/certificate.rs::parse` validity window & signature checks.
pub fn parse_cert_at(w: &CertWindow, t_now: u64) -> Result<u64, QuicPeerError> {
    if w.not_before <= t_now && t_now <= w.not_after && w.sig_valid && w.has_libp2p_ext {
        Ok(w.peer_id)
    } else {
        Err(QuicPeerError::ParseOrExpired)
    }
}

/// Mirrors `transports/quic/src/connection/connecting.rs::remote_peer_id` (post-`e8f35e12c2`).
pub fn remote_peer_id(w: &CertWindow, t_finish: u64) -> Result<u64, QuicPeerError> {
    if !w.has_identity {
        return Err(QuicPeerError::NoCryptoIdentity);
    }
    if !w.downcast_ok {
        return Err(QuicPeerError::DowncastFailed);
    }
    if !w.has_cert {
        return Err(QuicPeerError::NoCertificate);
    }
    let p2p_cert_peer = parse_cert_at(w, t_finish).map_err(|_| QuicPeerError::ParseOrExpired)?;
    Ok(p2p_cert_peer)
}
