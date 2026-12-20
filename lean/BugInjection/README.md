# `BugInjection/` Non-Vacuity Disproof Suite (`9 / 9`, `0 sorry`, `0` Axioms)

Each module `lean/BugInjection/{L1..L7,M1,M2}.lean` models the exact pre-fix vulnerable code
from `libp2p/rust-libp2p`, proves non-vacuity on a concrete counterexample witness (clean
`7d4a2f52` model passes while the mutant fails), and machine-checks a zero-axiom refutation
(`disproof : ¬ S_k ...`) proving that our Tier-1 specifications (`S1`–`S9`) reject every
reintroduced vulnerability.

| Bug ID | Advisory / Commit | Upstream File(s) | Lean Disproof (`0` Axioms) | Isolated Rust `cve-reintro` Mode | Canonical `WITNESS_*` Token |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **`L1`** | `GHSA-vrx6-jcp8-vm7m` (`6c5a10b410`) | `protocols/gossipsub/src/behaviour.rs` | `BugInjection.L1.disproof` | Live TempDir `libp2p-gossipsub` | `WITNESS_L1_GOSSIPSUB_PRUNE_UNKNOWN_TOPIC_BACKOFF` |
| **`L2`** | `CVE-2026-95859` (`7cacf1397e`) | `protocols/gossipsub/src/behaviour.rs` | `BugInjection.L2.disproof` | Live TempDir `libp2p-gossipsub` | `WITNESS_L2_GOSSIPSUB_GRAFT_UNSUBSCRIBED` |
| **`L3`** | `CVE-2026-34219` (`5d47d9d5ca`) | `protocols/gossipsub/src/{backoff,behaviour}.rs` | `BugInjection.L3.disproof` | Live TempDir `libp2p-gossipsub` | `WITNESS_L3_GOSSIPSUB_HEARTBEAT_INSTANT_OVERFLOW` |
| **`L4`** | `CVE-2026-33040` (`a7d59cbf91`) | `protocols/gossipsub/src/{backoff,behaviour}.rs` | `BugInjection.L4.disproof` | Live TempDir `libp2p-gossipsub` | `WITNESS_L4_GOSSIPSUB_PRUNE_BACKOFF_DURATION_OVERFLOW` |
| **`L5`** | `CVE-2026-35405` (`3f88b30977`) | `protocols/rendezvous/src/server.rs` | `BugInjection.L5.disproof` | Live TempDir `libp2p-rendezvous` | `WITNESS_L5_RENDEZVOUS_UNBOUNDED_PEER_REG` |
| **`L6`** | `CVE-2026-35457` (`3f88b30977`) | `protocols/rendezvous/src/server.rs` | `BugInjection.L6.disproof` | Live TempDir `libp2p-rendezvous` | `WITNESS_L6_RENDEZVOUS_UNBOUNDED_COOKIES` |
| **`L7`** | `CVE-2026-61544` (`e8f35e12c2`) | `transports/quic/src/connection/connecting.rs`, `transports/tls/src/certificate.rs` | `BugInjection.L7.disproof` | Verbatim Pure-Rust Kernel (`0` `aws-lc-sys`) | `WITNESS_L7_QUIC_POST_HANDSHAKE_CERT_EXPIRY_PANIC` |
| **`M1`** | `#6840` (`9f87b6c305`) | `protocols/gossipsub/src/behaviour.rs` | `BugInjection.M1.disproof` | Live TempDir `libp2p-gossipsub` | `WITNESS_M1_GOSSIPSUB_EXPLICIT_PEER_NO_PRUNE` |
| **`M2`** | `#6765` (`07a11fb4d5`) + `#6711` (`7a9dac35d1`) | `protocols/gossipsub/src/{protocol,behaviour}.rs` | `BugInjection.M2.disproof` | Live TempDir `libp2p-gossipsub` | `WITNESS_M2_GOSSIPSUB_RPC_CAP_AND_UNSUB_CACHE` |
