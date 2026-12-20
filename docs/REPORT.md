# Libp2pCodeCert Technical Report (`docs/REPORT.md`)

**Author:** Jordan D. Endres (Independent Researcher, ORCID `0009-0007-1081-324X`, `https://jordanendres.com`)
**AI Assistance:** Gemini 4 Neon (XHigh) (all Lean proofs, disproofs, negative controls, Rust parity tests, and 5-kernel replays independently machine-verified)
**Date:** `2026-12-20` · **License:** `MIT`
**Target Pin:** `libp2p/rust-libp2p` `master@7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4` (`2026-12-18`; `libp2p-gossipsub v0.51.0`, `libp2p-rendezvous v0.19.0`, `libp2p-quic v0.15.0`, `libp2p-tls v0.8.0`)

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Protocol Labs, the `rust-libp2p` maintainers, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Executive Summary & Release Status

`Libp2pCodeCert` formally verifies nine deployed security invariants (`S1`–`S9`) across `libp2p/rust-libp2p` (`7d4a2f52`) in Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, axioms strictly `<= {propext}`), reuses the bit-exact vendored `ConstellationCoreSingle.lean` shared proof canon (`08a1612`), and validates non-vacuity through:

1. **85 Audited Public Theorems (`56` Palomar `Challenge.lean` Pins, `5/5` Kernels):** `70` positive soundness, boundary, and multi-step `TransSys`/`EpochMono` reachability theorems plus `15` `BugInjection/` disproofs and combined bundles (`69` zero-axiom `[]`, `16` `[propext]` overall; `46` `[]` and `10` `[propext]` in `Challenge.lean`).
2. **9/9 Executable `BugInjection/` Disproofs & Isolated TempDir `cve-reintro`:** All 7 real 2026 HIGH-severity published GHSAs (`L1`–`L7`) plus 2 late-2026 Gossipsub hardening fixes (`M1` `#6840`, `M2` `#6765` + `#6711`) are machine-disproved in Lean (`0` axioms) and verified **`9/9 PASS_BUG_CAUGHT`** in isolated `TemporaryDirectory()` Rust runs (`8/9` directly against real upstream `libp2p-gossipsub` + `libp2p-rendezvous` over in-memory `MemoryTransport` + `libp2p-plaintext` + `libp2p-yamux`; `1/9` against the SHA-256-locked verbatim extracted pure-Rust `post_handshake_cert_expiry` kernel for `L7`; `live_repo_unchanged == true`; `W3` surrogate-to-anchor Pearson correlation `r = 1.0000 >= 0.85`).
3. **`105,000`-Vector Rust-vs-Compiled-Lean Differential Parity:** Compiled Lean `diff_eval` (`337 ms`) matches the `#![forbid(unsafe_code)]`, zero-`aws-lc-sys` pure-Rust comparator across all `105,000` vectors (`45,000` Gossipsub + `35,000` Rendezvous + `25,000` QUIC cert-expiry) with **`0` mismatches**.
4. **Defensive Live `7d4a2f52` Audit (`CLEAR FOR MANUAL PUBLIC RELEASE`):** Offline source inspection confirmed **`unpatched_live_vulns = 0`** (`auto_embargo_latched = false`) and documented three non-exploitable defense-in-depth observations (§4).

---

## 2. Formalization Architecture & `ConstellationCoreSingle.lean` Reuse

- **Vendored Shared Proof Canon (`lean/Libp2pCodeCert/ConstellationCoreSingle.lean`):** Copied bit-exact from `inSeas0n/constellation-core@08a1612` (`103,435 B`, SHA-256 `b17074225f7f1801c95fa673a6e5383490ef1e4df7ee68d5443efc2cff6737d0`, `1,638` code LOC; strictly excluded from project-owned Tier-1 TCB). Actively reused across all three verification domains:
  - `ConstellationCore.Protocol.inv_holds_all_reachable`: drives multi-step reachability safety (`gossip_all_reachable_safe`, `rendezvous_all_reachable_safe`, `quicConn_all_reachable_no_panic`).
  - `ConstellationCore.Protocol.epoch_no_rollback`: proves monotonic QUIC handshake clock progression (`quicConn_clock_never_rolls_back`).
  - `ConstellationCore.CryptoPrim.addNoOverflowU64_sound`: proves exact `UInt64` checked addition (`checkedAddU64_exact`).
  - `ConstellationCore.CertComb.checkAll_sound`: lifts batch backoff clamping checks (`gossip_backoff_batch_cert_sound`).
- **Tier-1 Human-Audited Spec (`lean/Libp2pCodeCert/SecuritySpec.lean`, `58` code LOC):** Defines `S1`–`S9` directly over primitive `Init` types (`1.2241%` of project-owned LOC; `2.4628%` of project-owned Lean LOC; `4.1189%` including the `39`-LOC `L7` pure-Rust kernel).

---

## 3. Complete `9/9` Vulnerability & Disproof Coverage

| Bug | Upstream Advisory / Commit | Upstream File(s) | Invariant | Lean Disproof | Live `cve-reintro` Observation |
| :---: | :--- | :--- | :---: | :--- | :--- |
| `L1` | `GHSA-vrx6-jcp8-vm7m` (`6c5a10b410`) | `protocols/gossipsub/src/behaviour.rs` | `S1` | `BugInjection.L1.disproof` | Unknown-topic `PRUNE` polluted `backoffs` & blocked clean `GRAFT` (`rc=101`) |
| `L2` | `CVE-2026-95859` (`7cacf1397e`) | `protocols/gossipsub/src/behaviour.rs` | `S2` | `BugInjection.L2.disproof` | Unsubscribed `GRAFT` mutated `mesh=true, peer_topics=1` (`rc=101`) |
| `L3` | `CVE-2026-34219` (`5d47d9d5ca`) | `protocols/gossipsub/src/{backoff,behaviour}.rs` | `S3` | `BugInjection.L3.disproof` | Near-max `PRUNE.backoff` panicked in `heartbeat()` (`attempt to add with overflow`) |
| `L4` | `CVE-2026-33040` (`a7d59cbf91`) | `protocols/gossipsub/src/{backoff,behaviour}.rs` | `S4` | `BugInjection.L4.disproof` | `PRUNE.backoff = u64::MAX` panicked in `update_backoff` (`overflow when adding duration to instant`) |
| `L5` | `CVE-2026-35405` (`3f88b30977`) | `protocols/rendezvous/src/server.rs` | `S5` | `BugInjection.L5.disproof` | 3rd namespace bypassed `max_registrations_per_peer=2` (`rc=101`) |
| `L6` | `CVE-2026-35457` (`3f88b30977`) | `protocols/rendezvous/src/server.rs` | `S6` | `BugInjection.L6.disproof` | `cookie1` was not evicted past `max_stored_cookies=2` (`left: 0, right: 1`) |
| `L7` | `CVE-2026-61544` (`e8f35e12c2`) | `transports/quic/src/connection/connecting.rs`, `transports/tls/src/certificate.rs` | `S7` | `BugInjection.L7.disproof` | Expired cert panicked `.expect("the certificate was validated during TLS handshake; qed")` |
| `M1` | `#6840` (`9f87b6c305`) | `protocols/gossipsub/src/behaviour.rs` | `S8` | `BugInjection.M1.disproof` | Explicit-peer `GRAFT` emitted `prunes=0` instead of `1` (`rc=101`) |
| `M2` | `#6765` (`07a11fb4d5`) + `#6711` (`7a9dac35d1`) | `protocols/gossipsub/src/{protocol,behaviour}.rs` | `S9` | `BugInjection.M2.disproof` | `5` GRAFTs bypassed `max_control_messages=2` & unsubscribed msg cached (`rc=101`) |

---

## 4. Defensive Live `7d4a2f52` Audit & Hardening Observations

Offline inspection of `7d4a2f52` across `libp2p-gossipsub` (`handle_prune`, `handle_graft`, `backoff.rs`, `protocol.rs`, `handle_received_message`, `handle_ihave`, `handle_iwant`, `partial_messages.rs`), `libp2p-rendezvous` (`server.rs`, `codec.rs`), and `libp2p-quic`/`libp2p-tls` (`connecting.rs`, `incoming.rs`, `certificate.rs`, `verifier.rs`, `upgrade.rs`) confirmed **0 unpatched remotely exploitable vulnerabilities** (`artifacts/live_audit_report.json`).

Three non-exploitable defense-in-depth observations were recorded:
1. **`protocols/gossipsub/src/backoff.rs:55`:** `ConfigBuilder::build()` validates `unsubscribe_backoff > 0` but does not reject `heartbeat_interval == Duration::ZERO` (local developer config only; default `1s`, not remotely reachable).
2. **`protocols/gossipsub/src/extensions/partial_messages.rs:317`:** Under the opt-in `partial-messages` feature (disabled by default), `peer_subscription.partial_messages` relies on 5-heartbeat TTL eviction and disconnect cleanup rather than an explicit per-peer `group_id` cardinality cap within a single window.
3. **`transports/tls/src/upgrade.rs:150`:** `extract_single_certificate` retains a `panic!` fallback if `peer_certificates().len() != 1`; unreachable under `rustls` + `Libp2pCertificateVerifier` mandatory single-cert invariants, though returning `ParseError` would align with `transports/quic/src/connection/connecting.rs`.

---

## 5. References

1. `libp2p/rust-libp2p` (`master@7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4`), MIT License, `https://github.com/libp2p/rust-libp2p`.
2. Jordan D. Endres, *ConstellationCore: Pure-Init Lean 4.37.0 Shared Proof Canon (v1.0.0)*, Zenodo, `https://doi.org/10.5281/zenodo.25448873` (2026).
3. Patrick Hayden, *Palomar Minimal-Import Formal Verification Specification (`formalization.yaml` v0.4 & `Challenge.lean`)*, `arXiv:2611.21749` (2026).
4. Google DeepMind, *`code-verification` (`BugInjection/` and `comparator/` pattern)*, `https://github.com/google-deepmind/code-verification`.
