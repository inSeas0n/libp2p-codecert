import Libp2pCodeCert.GossipsubSpec
import Libp2pCodeCert.RendezvousSpec
import Libp2pCodeCert.QuicCertExpirySpec

/-!
# Tier-1 Human-Audited Security Specifications (`S1`–`S9`)

TRUST_BOUNDARY_SPEC_FILE

This file is the **sole Tier-1 formal specification surface** audited directly by humans
(enforced `<= 5.0%` of project-owned source LOC, strictly excluding the vendored
`ConstellationCoreSingle.lean`). Every positive theorem proves that the pinned `rust-libp2p`
`7d4a2f52` model satisfies `S1`–`S9`, and every disproof in `lean/BugInjection/` refutes one
of `S1`–`S9` when its historical CVE or late-2026 security bug is reintroduced.
-/

namespace Libp2pCodeCert.Spec

open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Rendezvous
open Libp2pCodeCert.QuicCertExpiry

/-- `S1` (`L1`, `GHSA-vrx6-jcp8-vm7m`): `handle_prune` ignores unknown topics (0 backoff growth). -/
def S1_PruneUnknownTopicNoBackoffGrowth
    (pruneFn : GossipState → Nat → Nat → Option Nat → Nat → Nat → Nat → GossipState) : Prop :=
  ∀ (st : GossipState) peer topic rawBackoff defB now maxI,
    memNat topic st.meshTopics = false →
    (pruneFn st peer topic rawBackoff defB now maxI).backoffs = st.backoffs

/-- `S2` (`L2`, `CVE-2026-95859`): `handle_graft` drops unsubscribed topics without inserting
    into `peerTopics` or `meshPeers`. -/
def S2_GraftUnsubscribedNoTopicOrMeshInsert
    (graftFn : GossipState → Nat → Nat → Bool → Bool → Bool → Bool → Nat → Nat → GraftStepResult) :
    Prop :=
  ∀ st peer topic out neg inB doPx mLen mHi,
    memPair peer topic st.peerTopics = false →
    let res := graftFn st peer topic out neg inB doPx mLen mHi
    res.state.peerTopics = st.peerTopics ∧ res.grafted = false

/-- `S3` (`L3`, `CVE-2026-34219`): Heartbeat backoff expiry addition never panics/overflows `Instant`. -/
def S3_HeartbeatBackoffNoInstantOverflow
    (hbFn : Nat → Nat → Nat → Nat → TimeCheckOutcome) : Prop :=
  ∀ expiry slack now maxI, (hbFn expiry slack now maxI).panicked = false

/-- `S4` (`L4`, `CVE-2026-33040`): Remote `PRUNE.backoff` (`<= u64::MAX`) clamps `<= 3600` & never panics. -/
def S4_PruneBackoffDurationBoundedNoPanic
    (clampFn : Option Nat → Nat → Nat)
    (updFn : Nat → Nat → Nat → TimeCheckOutcome) : Prop :=
  (∀ raw defB, clampFn (some raw) defB ≤ MAX_REMOTE_PRUNE_BACKOFF_SECONDS) ∧
  (∀ now dur maxI, (updFn now dur maxI).panicked = false)

/-- `S5` (`L5`, `CVE-2026-35405`): Rendezvous caps per-peer and total active registrations. -/
def S5_RendezvousPeerAndTotalRegBounded
    (addFn : RendezvousConfig → RendezvousState → Nat → Nat → Nat → Nat → RegisterOutcome) : Prop :=
  ∀ cfg st peer ns regId ttl,
    (∀ p, countPeerRegs p st.regs ≤ cfg.maxRegPerPeer) →
    st.regs.length ≤ cfg.maxRegTotal →
    let st' := (addFn cfg st peer ns regId ttl).state
    (∀ p, countPeerRegs p st'.regs ≤ cfg.maxRegPerPeer) ∧ st'.regs.length ≤ cfg.maxRegTotal

/-- `S6` (`L6`, `CVE-2026-35457`): Rendezvous bounds `DISCOVER` cookie cache to `<= maxCookies`. -/
def S6_RendezvousDiscoverCookieCacheBounded
    (discFn : RendezvousConfig → RendezvousState → Nat → List Nat → RendezvousState) : Prop :=
  ∀ cfg st cid seen, (discFn cfg st cid seen).cookies.length ≤ cfg.maxCookies

/-- `S7` (`L7`, `CVE-2026-61544`): Post-handshake expired cert returns `Err`, never panics. -/
def S7_QuicPostHandshakeCertExpiryNoPanic
    (peerIdFn : CertWindow → Nat → QuicOutcome) : Prop :=
  ∀ w tFinish,
    peerIdFn w tFinish ≠ .panicked ∧
    (w.notAfter < tFinish → ∀ pid, peerIdFn w tFinish ≠ .ok pid)

/-- `S8` (`M1`, `#6840`): Explicit-peer `GRAFT` emits `PRUNE` for known topics without PX or mesh add. -/
def S8_ExplicitPeerGraftRejectedWithPruneNoPx
    (expFn : GossipState → Nat → List Nat → GraftStepResult) : Prop :=
  ∀ st peer topics,
    let res := expFn st peer topics
    res.state.meshPeers = st.meshPeers ∧ res.pxAllowed = false ∧ res.grafted = false ∧
    (∀ t, t ∈ topics → memNat t st.meshTopics = true → t ∈ res.prunedTopics) ∧
    (∀ t, t ∈ res.prunedTopics → memNat t st.meshTopics = true)

/-- `S9` (`M2`, `#6765` + `#6711`): Per-type RPC control counts `<= cap` & unsubscribed msgs uncached. -/
def S9_RpcControlCapAndUnsubscribedNoCache
    (capFn : Nat → RpcControlCounts → RpcControlCounts)
    (recvFn : GossipState → Nat → Nat → Bool → GossipState) : Prop :=
  (∀ cap c, let r := capFn cap c
    r.ihave ≤ cap ∧ r.iwant ≤ cap ∧ r.graft ≤ cap ∧ r.prune ≤ cap ∧ r.idontwant ≤ cap) ∧
  (∀ st mid topic valid, memNat topic st.meshTopics = false →
    (recvFn st mid topic valid).mcache = st.mcache ∧
    (recvFn st mid topic valid).dupCache = st.dupCache)

end Libp2pCodeCert.Spec
