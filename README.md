<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Libp2pCodeCert v1.0.0: Real-Code Formal Verification and BugInjection Suite for libp2p/rust-libp2p" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`wasmtime-codecert`](https://github.com/inSeas0n/wasmtime-codecert) · [`constellation-core`](https://github.com/inSeas0n/constellation-core) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# Libp2pCodeCert: Real-Code Formal Verification & Bug-Injection Disproof Suite for `libp2p/rust-libp2p`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25451911.svg)](https://doi.org/10.5281/zenodo.25451911) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE) [![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8.svg)](lean/lean-toolchain) [![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-137333.svg)](comparator.json)

Pure-`Init` Lean 4 (`v4.37.0`, `0` Mathlib, `0 sorry`, `0 Classical.choice`, axioms strictly `<= {propext}`) real-code formal verification of **`libp2p/rust-libp2p`** (`master@7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4`, `2026-12-18`; `libp2p-gossipsub v0.51.0` + `libp2p-rendezvous v0.19.0` + `libp2p-quic v0.15.0` / `libp2p-tls v0.8.0`, `MIT`). Reuses bit-exact `ConstellationCoreSingle.lean` (`08a1612`, excluded from project-owned TCB denominator) and pairs `9/9` machine-checked `BugInjection/` disproofs with offline pure-Rust `cve-reintro` (`0` `aws-lc-sys`, `#![forbid(unsafe_code)]`) and `105,000`-vector differential parity.

> **Live Audit Verdict (`CLEAR FOR MANUAL PUBLIC RELEASE`):** All nine security invariants (`S1`–`S9`) hold on `7d4a2f52`. Our strictly offline defensive audit confirmed **0 unpatched remotely exploitable vulnerabilities** (`artifacts/live_audit_report.json`) and documented three non-exploitable hardening notes in [`docs/REPORT.md`](docs/REPORT.md).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
|---|---|---|
| **Lean 4.37.0 Build & Axioms** | **74 / 74** Lake jobs, **85** audited public theorems (`69` zero-axiom `[]`, `16` `[propext]`, **`0 Classical.choice`**, `0 sorry`) | `cd lean && lake build` |
| **Palomar `Challenge.lean` Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **56 / 56** curated theorems | [`comparator.json`](comparator.json) · [`Challenge.lean`](lean/Challenge.lean) |
| **`105,000`-Vector Diff Parity** | **105,000 / 105,000** Rust-vs-compiled-Lean vectors (`0` mismatches; `45k` Gossipsub + `35k` Rendezvous + `25k` QUIC); `0` `aws-lc-sys`, `0` `unsafe` | [`differential_parity.rs`](harness/tests/differential_parity.rs) · `cargo test --offline` |
| **9/9 `BugInjection/` & `cve-reintro`** | **9 / 9** disproved (`0` axioms) & **9 / 9 `PASS_BUG_CAUGHT`** in isolated TempDir (`8/9` live upstream + `1/9` verbatim `L7` kernel; `W3` `r = 1.0000`) | [`BugInjection/README.md`](lean/BugInjection/README.md) · [`rc_cve_reintro_receipt.json`](artifacts/rc_cve_reintro_receipt.json) |
| **Anti-Goodhart Dual TCB** | **Tier-1:** `58 / 4,738` project LOC (**`1.2241%`** `<= 5.00%`; `2.4628%` over project Lean; `4.1189%` incl. `L7` kernel; Stratum 5 vendored `1,638` LOC excl.) | [`TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`human_review_packet.md`](artifacts/human_review_packet.md) |
| **Negative Controls & Feeds** | **12 / 12** `lean/neg/` fail (`rc = 1`, incl. `T2-HN1`); **4** Harbor `1.3` seeds + **9** HF staging rows | [`neg/README.md`](lean/neg/README.md) · [`codecert_bench_seeds.json`](artifacts/codecert_bench_seeds.json) |

## `9 / 9` `BugInjection/` Matrix (`rust-libp2p@7d4a2f52`)

| ID | Advisory / Commit | Target Predicate | Lean Disproof (`0` Axioms) | Canonical `WITNESS_*` Token |
| :---: | :--- | :--- | :--- | :--- |
| `L1` | `GHSA-vrx6-jcp8-vm7m` (`6c5a10b410`) | `S1_PruneUnknownTopicNoBackoffGrowth` | `BugInjection.L1.disproof` | `WITNESS_L1_GOSSIPSUB_PRUNE_UNKNOWN_TOPIC_BACKOFF` |
| `L2` | `CVE-2026-95859` (`7cacf1397e`) | `S2_GraftUnsubscribedNoTopicOrMeshInsert` | `BugInjection.L2.disproof` | `WITNESS_L2_GOSSIPSUB_GRAFT_UNSUBSCRIBED` |
| `L3` | `CVE-2026-34219` (`5d47d9d5ca`) | `S3_HeartbeatBackoffNoInstantOverflow` | `BugInjection.L3.disproof` | `WITNESS_L3_GOSSIPSUB_HEARTBEAT_INSTANT_OVERFLOW` |
| `L4` | `CVE-2026-33040` (`a7d59cbf91`) | `S4_PruneBackoffDurationBoundedNoPanic` | `BugInjection.L4.disproof` | `WITNESS_L4_GOSSIPSUB_PRUNE_BACKOFF_DURATION_OVERFLOW` |
| `L5` | `CVE-2026-35405` (`3f88b30977`) | `S5_RendezvousPeerAndTotalRegBounded` | `BugInjection.L5.disproof` | `WITNESS_L5_RENDEZVOUS_UNBOUNDED_PEER_REG` |
| `L6` | `CVE-2026-35457` (`3f88b30977`) | `S6_RendezvousDiscoverCookieCacheBounded` | `BugInjection.L6.disproof` | `WITNESS_L6_RENDEZVOUS_UNBOUNDED_COOKIES` |
| `L7` | `CVE-2026-61544` (`e8f35e12c2`) | `S7_QuicPostHandshakeCertExpiryNoPanic` | `BugInjection.L7.disproof` | `WITNESS_L7_QUIC_POST_HANDSHAKE_CERT_EXPIRY_PANIC` |
| `M1` | `#6840` (`9f87b6c305`) | `S8_ExplicitPeerGraftRejectedWithPruneNoPx` | `BugInjection.M1.disproof` | `WITNESS_M1_GOSSIPSUB_EXPLICIT_PEER_NO_PRUNE` |
| `M2` | `#6765` (`07a11fb4d5`) + `#6711` (`7a9dac35d1`) | `S9_RpcControlCapAndUnsubscribedNoCache` | `BugInjection.M2.disproof` | `WITNESS_M2_GOSSIPSUB_RPC_CAP_AND_UNSUB_CACHE` |

## Quick Local Verification

```powershell
# Run from the repository root (`libp2p-codecert/`)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
Push-Location lean; lake build; Pop-Location
cargo test --manifest-path harness/Cargo.toml --offline --tests
python scripts/trust_audit.py boundary . --max-unverified-ratio 0.05
python scripts/trust_audit.py self-test . --json
pytest tests/test_libp2p_codecert.py -v
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (Independent Researcher, ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [`jordanendres.com`](https://jordanendres.com))
- **AI Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean proofs, disproofs, negative controls, Rust parity tests, and 5-kernel replays were independently machine-verified.
- **License:** [`MIT`](LICENSE). Pinned read-only upstream `libp2p/rust-libp2p` is also `MIT`.
- **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Protocol Labs, the `rust-libp2p` maintainers, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
