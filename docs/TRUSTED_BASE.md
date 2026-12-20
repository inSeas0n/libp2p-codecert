# Anti-Goodhart Dual Trust-Boundary Audit (`docs/TRUSTED_BASE.md`)

**Campaign:** `Libp2pCodeCert` (`libp2p/rust-libp2p@7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4`)
**Date:** `2026-12-20` · **Verdict:** `PASS_TRUST_BOUNDARY` (`0` violations)

## 1. Anti-Goodhart Vendor-Exclusion Policy

`Libp2pCodeCert` vendors the bit-exact `ConstellationCoreSingle.lean` shared proof canon
(`HEAD = 08a1612`, SHA-256 `b17074225f7f1801c95fa673a6e5383490ef1e4df7ee68d5443efc2cff6737d0`,
`1,638` non-comment Lean code LOC / `1,984` raw lines / `103,435 B`) into
`lean/Libp2pCodeCert/ConstellationCoreSingle.lean`.

To prevent denominator inflation (Goodharting), `ConstellationCoreSingle.lean` is **strictly
excluded** from both the numerator and denominator of every project-owned TCB ratio and is
reported transparently as **Stratum 5** in the 5-strata full-repository table below. This
invariant is regression-tested fail-closed by `anti_goodhart_vendor_excluded` inside
`scripts/trust_audit.py self-test`.

## 2. Exact Post-Freeze 4-Strata Project-Owned + 5-Strata Full-Repo Partition

Measured directly from [`artifacts/trust_boundary_report.json`](../artifacts/trust_boundary_report.json)
after freezing all `.lean`, `.rs`, and `.py` files (`0` Rust `unsafe`, `0` C FFI, `0` forbidden Lean):

| Stratum | Surface / Files | Non-Comment LOC | Share of Project (`4,738` LOC) | Share of Full Repo (`6,376` LOC) |
| :--- | :--- | :---: | :---: | :---: |
| **Stratum 1 (Tier-1 TCB)** | `lean/Libp2pCodeCert/SecuritySpec.lean` (`S1`–`S9`, `TRUST_BOUNDARY_SPEC_FILE`) | **`58`** | **`1.2241%`** | `0.9097%` |
| **Stratum 2 (Tier-2 Models)** | `GossipsubSpec.lean` (`183`) + `RendezvousSpec.lean` (`122`) + `QuicCertExpirySpec.lean` (`75`) | **`380`** | `8.0203%` | `5.9598%` |
| **Stratum 3 (Disjoint Proofs)** | `GossipsubProofs` (`474`) + `RendezvousProofs` (`279`) + `QuicCertExpiryProofs` (`113`) + `BugInjection/` (`309`) + `Challenge` (`356`) + `VerifyAxioms` (`171`) + `EmitDiffVectors` (`181`) + `Libp2pCodeCert` (`9`) | **`1,917`** | `40.4601%` | `30.0659%` |
| **Stratum 4 (Safe Host)** | `#![forbid(unsafe_code)]` Rust `harness/` (`1,335`, incl. `39`-LOC `L7` kernel) + Python `scripts/` & `tests/` (`1,048`) | **`2,383`** | `50.2955%` | `37.3745%` |
| **Project-Owned Subtotal (`29` files)** | **Disjoint 4-Strata Sum (`58 + 380 + 1,917 + 2,383`)** | **`4,738`** | **`100.0000%`** | `74.3100%` |
| **Stratum 5 (Vendored Canon)** | `lean/Libp2pCodeCert/ConstellationCoreSingle.lean` (`08a1612`, bit-exact, excluded from TCB ratio) | **`1,638`** | *excluded* | `25.6900%` |
| **Full 5-Strata Repo Sum (`30` files)** | **All tracked `.lean`, `.rs`, `.py` source code** | **`6,376`** | — | **`100.0000%`** |

### Strict Dual-TCB Ceiling Verification (`<= 5.00%`)

1. **Tier-1 / Project-Owned Total Code LOC:** `58 / 4,738` = **`1.2241%`** (`<= 5.00%` PASS).
2. **Tier-1 / Project-Owned Lean LOC:** `58 / 2,355` = **`2.4628%`** (`<= 5.00%` PASS).
3. **`(Tier-1 + Verbatim L7 Pure-Rust Kernel)` / Project-Owned Lean LOC:** `(58 + 39) / 2,355` = `97 / 2,355` = **`4.1189%`** (`<= 5.00%` PASS).
4. **Human Review Packet:** [`artifacts/human_review_packet.md`](../artifacts/human_review_packet.md) = **`2,358 B`** (`<= 8,192 B` PASS).

## 3. Reconciliation: `scripts/trust_audit.py` vs. `rc trust-audit boundary`

- `scripts/trust_audit.py boundary .`: counts all non-`#` Python lines (including triple-quoted docstrings) and classifies `TRUST_BOUNDARY_SPEC_FILE` (`58` LOC) as Tier-1 `boundary_loc`, yielding `6,376` full-repo LOC (`4,738` project-owned + `1,638` vendored canon) and `2,383` Safe Host LOC.
- `rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg`: strips Python AST triple-quoted docstrings (`35` lines across `scripts/trust_audit.py` and `tests/test_libp2p_codecert.py`) and counts only `unsafe`/FFI/`sorry`/forbidden lines as `boundary_loc = 0`, yielding `total_loc = 6,341` (`machine_verified_loc = 3,993 = 2,355 + 1,638`, `safe_host_loc = 2,348 = 2,383 - 35`, `beta_audit = 0.0000%`).
- Both tools agree identically on `30` files scanned, `3,993` total Lean code LOC, `0` Rust `unsafe`, `0` C FFI, and `0` forbidden Lean primitives.

## 4. Zero `aws-lc-sys` / Zero C / Zero `unsafe` Proof

- Every `.rs` file under `harness/` declares `#![forbid(unsafe_code)]`.
- `cargo tree --manifest-path harness/Cargo.toml --offline` confirms **0** transitive dependencies on `aws-lc-sys`, `ring`, `openssl`, `nasm`, `cmake`, `bindgen`, or `cc` (`347` pure-Rust tree lines).
