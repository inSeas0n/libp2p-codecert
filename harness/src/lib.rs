#![forbid(unsafe_code)]

//! Pure-Rust, zero-`unsafe`, zero-`aws-lc-sys` verification harness for `Libp2pCodeCert`.

pub mod quic_cert_expiry_kernel;
pub mod raw_gossipsub_peer;
