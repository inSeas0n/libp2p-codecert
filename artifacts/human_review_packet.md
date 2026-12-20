# Libp2pCodeCert Human Trust-Boundary Review Packet

- **Verdict:** `PASS_TRUST_BOUNDARY`
- **Project-Owned Tier-1 Ratio (`beta_audit`, excluding Stratum 5 vendored canon):** `58 / 4738` = **`1.2241%`** (cap `<= 5.00%`)
- **Tier-1 / Project-Owned Lean LOC:** `58 / 2355` = **`2.4628%`**
- **Dual TCB (`Tier-1 + L7 pure-Rust kernel`) / Project-Owned Lean LOC:** `97 / 2355` = **`4.1189%`**
- **Tier-2 Manual Rust-to-Lean Models (`GossipsubSpec`, `RendezvousSpec`, `QuicCertExpirySpec`):** `380` code LOC (`9.2444%` combined Tier-1+Tier-2)
- **Disjoint Machine-Verified Lean Proofs:** `1917` code LOC (`0 sorry`, `0 axiom`, `0 Classical.choice`)
- **Safe Host Surface (`#![forbid(unsafe_code)]` Rust `1335` + Python `1048`):** `2383` code LOC
- **Exact Disjoint 4-Strata Project-Owned Sum:** `58 + 380 + 1917 + 2383 = 4738` (`100.00%`)
- **Stratum 5 Vendored Canon (`ConstellationCoreSingle.lean`, Excluded from Ratio):** `1638` code LOC (Full 5-Strata Sum = `6376` LOC)
- **Audited Rust `unsafe` / Forbidden Lean / C FFI:** `0` / `0` / `0` LOC

## Prioritized Human Review Checklist

| Priority | Location | Category | Declaration / Code |
|---|---|---|---|
| `AUDIT_TIER1` | `lean/Libp2pCodeCert/SecuritySpec.lean:24` | `tier1_security_spec` | `def S1_PruneUnknownTopicNoBackoffGrowth` |
| `AUDIT_TIER1` | `lean/Libp2pCodeCert/SecuritySpec.lean:32` | `tier1_security_spec` | `def S2_GraftUnsubscribedNoTopicOrMeshInsert` |
| `AUDIT_TIER1` | `lean/Libp2pCodeCert/SecuritySpec.lean:41` | `tier1_security_spec` | `def S3_HeartbeatBackoffNoInstantOverflow` |
| `AUDIT_TIER1` | `lean/Libp2pCodeCert/SecuritySpec.lean:46` | `tier1_security_spec` | `def S4_PruneBackoffDurationBoundedNoPanic` |
| `AUDIT_TIER1` | `lean/Libp2pCodeCert/SecuritySpec.lean:53` | `tier1_security_spec` | `def S5_RendezvousPeerAndTotalRegBounded` |
| `AUDIT_TIER1` | `lean/Libp2pCodeCert/SecuritySpec.lean:62` | `tier1_security_spec` | `def S6_RendezvousDiscoverCookieCacheBounded` |
| `AUDIT_TIER1` | `lean/Libp2pCodeCert/SecuritySpec.lean:67` | `tier1_security_spec` | `def S7_QuicPostHandshakeCertExpiryNoPanic` |
| `AUDIT_TIER1` | `lean/Libp2pCodeCert/SecuritySpec.lean:74` | `tier1_security_spec` | `def S8_ExplicitPeerGraftRejectedWithPruneNoPx` |
| `AUDIT_TIER1` | `lean/Libp2pCodeCert/SecuritySpec.lean:83` | `tier1_security_spec` | `def S9_RpcControlCapAndUnsubscribedNoCache` |
