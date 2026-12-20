# Security & Coordinated Disclosure Policy

## Scope

`Libp2pCodeCert` is an independent, strictly offline formal-verification and non-vacuity
disproof suite targeting **`libp2p/rust-libp2p`** pinned read-only at `master` commit
`7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4` (`2026-12-18`).

## Live `7d4a2f52` Defensive Audit Verdict

- **Status:** `CLEAR FOR MANUAL PUBLIC RELEASE` (`unpatched_live_vulns = 0`,
  `auto_embargo_latched = false`).
- All nine target security invariants (`S1`–`S9`, covering the seven published 2026
  HIGH-severity advisories `L1`–`L7` and late-2026 hardening fixes `M1`–`M2`) hold on
  `7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4`.
- All `BugInjection/` witnesses and isolated `TemporaryDirectory()` `cve-reintro` patches
  target **already-patched historical vulnerabilities** and run strictly offline over
  in-memory transports (`0` remote network probes, `0` weaponized DoS payloads).

## Reporting Upstream `rust-libp2p` Vulnerabilities

If a future audit uncovers any unpatched vulnerability in `libp2p/rust-libp2p`, this
project enforces a fail-closed auto-embargo latch (`0` public release artifacts, `0`
public issues/PRs) and routes private disclosure exclusively through the upstream
GitHub Private Vulnerability Reporting portal:

- **Upstream Security Advisory Portal:**
  `https://github.com/libp2p/rust-libp2p/security/advisories/new`

## Reporting Issues in `Libp2pCodeCert`

For proof soundness, specification fidelity, or build-hygiene issues in `Libp2pCodeCert`
itself, contact Jordan D. Endres (`jdendres93@gmail.com`).

## Non-Affiliation

Independent formal verification research by Jordan D. Endres (`@inSeas0n`). Not affiliated
with, endorsed by, sponsored by, or officially connected to Protocol Labs, the
`rust-libp2p` maintainers, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature
/ Nature Portfolio.
