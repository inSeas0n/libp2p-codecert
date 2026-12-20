import Libp2pCodeCert

/-!
# The Theorems of Libp2pCodeCert, Restated, and Their Axioms (`lean/Challenge.lean`)

Structured after the Palomar minimal-import `Challenge.lean` convention
(Pure-`Init` Lean 4.37.0, `0` Mathlib, `0` `Classical.choice`, `0` `Quot.sound`):
- Each definitional `example` verifies by `rfl` how the Tier-1 security predicates
  (`Libp2pCodeCert/SecuritySpec.lean`, `S1`–`S9`) unfold into primitive Lean `Init` types.
- Each theorem `example` restates **56** curated headline theorems (**41** positive
  soundness, boundary, and multi-step reachability theorems across `libp2p-gossipsub`,
  `libp2p-rendezvous`, and `libp2p-quic`/`libp2p-tls` pinned at
  `7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4`, plus **15** machine-checked `BugInjection/`
  disproofs covering all `7` real 2026 HIGH GHSAs `L1`–`L7`, both late-2026 hardening
  fixes `M1`–`M2`, multi-hunk clauses, and combined bundles).
- Every `#guard_msgs` block fails `lake build` unless every audited theorem matches
  its exact live axiom footprint strictly within `{propext}` (`46` zero-axiom `[]`,
  `10` `[propext]`; `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`,
  `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, `0` custom axioms).
-/

open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Rendezvous
open Libp2pCodeCert.QuicCertExpiry
open Libp2pCodeCert.Spec
open Libp2pCodeCert.Proofs

namespace Libp2pCodeCert.Challenge

/-! ## Tier-1 `SecuritySpec.lean` Definitional Unfolding Checks (`S1`–`S9`) -/

example (pruneFn : GossipState → Nat → Nat → Option Nat → Nat → Nat → Nat → GossipState) :
    S1_PruneUnknownTopicNoBackoffGrowth pruneFn =
      (∀ (st : GossipState) peer topic rawBackoff defB now maxI,
        memNat topic st.meshTopics = false →
        (pruneFn st peer topic rawBackoff defB now maxI).backoffs = st.backoffs) := rfl

example (graftFn : GossipState → Nat → Nat → Bool → Bool → Bool → Bool → Nat → Nat → GraftStepResult) :
    S2_GraftUnsubscribedNoTopicOrMeshInsert graftFn =
      (∀ st peer topic out neg inB doPx mLen mHi,
        memPair peer topic st.peerTopics = false →
        let res := graftFn st peer topic out neg inB doPx mLen mHi
        res.state.peerTopics = st.peerTopics ∧ res.grafted = false) := rfl

example (hbFn : Nat → Nat → Nat → Nat → TimeCheckOutcome) :
    S3_HeartbeatBackoffNoInstantOverflow hbFn =
      (∀ expiry slack now maxI, (hbFn expiry slack now maxI).panicked = false) := rfl

example (clampFn : Option Nat → Nat → Nat) (updFn : Nat → Nat → Nat → TimeCheckOutcome) :
    S4_PruneBackoffDurationBoundedNoPanic clampFn updFn =
      ((∀ raw defB, clampFn (some raw) defB ≤ MAX_REMOTE_PRUNE_BACKOFF_SECONDS) ∧
       (∀ now dur maxI, (updFn now dur maxI).panicked = false)) := rfl

example (addFn : RendezvousConfig → RendezvousState → Nat → Nat → Nat → Nat → RegisterOutcome) :
    S5_RendezvousPeerAndTotalRegBounded addFn =
      (∀ cfg st peer ns regId ttl,
        (∀ p, countPeerRegs p st.regs ≤ cfg.maxRegPerPeer) →
        st.regs.length ≤ cfg.maxRegTotal →
        let st' := (addFn cfg st peer ns regId ttl).state
        (∀ p, countPeerRegs p st'.regs ≤ cfg.maxRegPerPeer) ∧
        st'.regs.length ≤ cfg.maxRegTotal) := rfl

example (discFn : RendezvousConfig → RendezvousState → Nat → List Nat → RendezvousState) :
    S6_RendezvousDiscoverCookieCacheBounded discFn =
      (∀ cfg st cid seen, (discFn cfg st cid seen).cookies.length ≤ cfg.maxCookies) := rfl

example (peerIdFn : CertWindow → Nat → QuicOutcome) :
    S7_QuicPostHandshakeCertExpiryNoPanic peerIdFn =
      (∀ w tFinish,
        peerIdFn w tFinish ≠ .panicked ∧
        (w.notAfter < tFinish → ∀ pid, peerIdFn w tFinish ≠ .ok pid)) := rfl

example (expFn : GossipState → Nat → List Nat → GraftStepResult) :
    S8_ExplicitPeerGraftRejectedWithPruneNoPx expFn =
      (∀ st peer topics,
        let res := expFn st peer topics
        res.state.meshPeers = st.meshPeers ∧ res.pxAllowed = false ∧ res.grafted = false ∧
        (∀ t, t ∈ topics → memNat t st.meshTopics = true → t ∈ res.prunedTopics) ∧
        (∀ t, t ∈ res.prunedTopics → memNat t st.meshTopics = true)) := rfl

example (capFn : Nat → RpcControlCounts → RpcControlCounts)
    (recvFn : GossipState → Nat → Nat → Bool → GossipState) :
    S9_RpcControlCapAndUnsubscribedNoCache capFn recvFn =
      ((∀ cap c, let r := capFn cap c
        r.ihave ≤ cap ∧ r.iwant ≤ cap ∧ r.graft ≤ cap ∧ r.prune ≤ cap ∧ r.idontwant ≤ cap) ∧
       (∀ st mid topic valid, memNat topic st.meshTopics = false →
        (recvFn st mid topic valid).mcache = st.mcache ∧
        (recvFn st mid topic valid).dupCache = st.dupCache)) := rfl

/-! ## Curated Positive Soundness, Boundary & Reachability Theorems (41 Headline Results) -/

example : S1_PruneUnknownTopicNoBackoffGrowth handlePrune :=
  Libp2pCodeCert.Proofs.s1_prune_unknown_topic_no_backoff_growth

example : ∀ st peer topic rawBackoff defB now maxI,
    memNat topic st.meshTopics = false →
    handlePrune st peer topic rawBackoff defB now maxI = st :=
  @Libp2pCodeCert.Proofs.handlePrune_unknown_topic_state_unchanged

example : ∀ st peer topic rawBackoff defB now maxI,
    (handlePrune st peer topic rawBackoff defB now maxI).meshTopics = st.meshTopics :=
  @Libp2pCodeCert.Proofs.handlePrune_preserves_meshTopics

example : ∀ st peer topic rawBackoff defB now maxI,
    (handlePrune st peer topic rawBackoff defB now maxI).peerTopics = st.peerTopics :=
  @Libp2pCodeCert.Proofs.handlePrune_preserves_peerTopics

example : S2_GraftUnsubscribedNoTopicOrMeshInsert handleGraftSingle :=
  Libp2pCodeCert.Proofs.s2_graft_unsubscribed_no_topic_or_mesh_insert

example : ∀ st peer topic out neg inB doPx mLen mHi,
    (handleGraftSingle st peer topic out neg inB doPx mLen mHi).state.peerTopics = st.peerTopics :=
  @Libp2pCodeCert.Proofs.handleGraftSingle_never_mutates_peerTopics

example : ∀ st peer topic out mLen mHi,
    memNat peer st.explicitPeers = false →
    memNat topic st.meshTopics = true →
    memPair topic peer st.meshPeers = false →
    memPair peer topic st.peerTopics = false →
    (handleGraftSingle st peer topic out false false true mLen mHi).pxAllowed = false ∧
    (handleGraftSingle st peer topic out false false true mLen mHi).prunedTopics = [] :=
  @Libp2pCodeCert.Proofs.handleGraftSingle_unsubscribed_disables_px

example : S3_HeartbeatBackoffNoInstantOverflow heartbeatRetainChecked :=
  Libp2pCodeCert.Proofs.s3_heartbeat_backoff_no_instant_overflow

example : ∀ expiry slack now maxI, maxI < expiry + slack →
    heartbeatRetainChecked expiry slack now maxI = { value := none, keep := false, panicked := false } :=
  @Libp2pCodeCert.Proofs.heartbeatRetainChecked_drops_on_overflow

example : ∀ raw defB, clampRemoteBackoff (some raw) defB ≤ MAX_REMOTE_PRUNE_BACKOFF_SECONDS :=
  @Libp2pCodeCert.Proofs.clampRemoteBackoff_le_max

example : ∀ raw defB, clampRemoteBackoff (some raw) defB ≤ raw :=
  @Libp2pCodeCert.Proofs.clampRemoteBackoff_le_raw

example : ∀ defB, clampRemoteBackoff (some U64_MAX_NAT) defB = MAX_REMOTE_PRUNE_BACKOFF_SECONDS :=
  @Libp2pCodeCert.Proofs.clampRemoteBackoff_u64_max

example : ∀ now dur maxI, (updateBackoffChecked now dur maxI).panicked = false :=
  @Libp2pCodeCert.Proofs.updateBackoffChecked_never_panics

example : S4_PruneBackoffDurationBoundedNoPanic clampRemoteBackoff updateBackoffChecked :=
  Libp2pCodeCert.Proofs.s4_prune_backoff_duration_bounded_no_panic

example : ∀ now raw defB maxI, (remotePruneBackoffChecked now raw defB maxI).panicked = false :=
  @Libp2pCodeCert.Proofs.remotePruneBackoffChecked_never_panics

example : ∀ now raw defB maxI exp,
    (remotePruneBackoffChecked now (some raw) defB maxI).value = some exp →
    exp ≤ now + MAX_REMOTE_PRUNE_BACKOFF_SECONDS ∧ exp ≤ maxI :=
  @Libp2pCodeCert.Proofs.remotePruneBackoffChecked_bounded_expiry

example : ∀ backoffExpiry now pruneBackoff graftFloodThreshold,
    (graftFloodExtraPenaltyChecked backoffExpiry now pruneBackoff graftFloodThreshold).2 = false :=
  @Libp2pCodeCert.Proofs.graftFloodExtraPenaltyChecked_never_panics

example : ∀ a b res : UInt64, checkedAddU64 a b = some res →
    res.toNat = a.toNat + b.toNat ∧ res.toNat < POW64 :=
  @Libp2pCodeCert.Proofs.checkedAddU64_exact

example : S8_ExplicitPeerGraftRejectedWithPruneNoPx handleGraftExplicit :=
  Libp2pCodeCert.Proofs.s8_explicit_peer_graft_rejected_with_prune_no_px

example : ∀ st peer topic out neg inB doPx mLen mHi,
    memNat peer st.explicitPeers = true →
    let res := handleGraftSingle st peer topic out neg inB doPx mLen mHi
    res.state = st ∧ res.pxAllowed = false ∧ res.grafted = false :=
  @Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_never_grafts

example : ∀ st peer topic out neg inB doPx mLen mHi,
    memNat peer st.explicitPeers = true →
    memNat topic st.meshTopics = true →
    (handleGraftSingle st peer topic out neg inB doPx mLen mHi).prunedTopics = [topic] :=
  @Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_prunes_known_topic

example : ∀ st peer topic out neg inB doPx mLen mHi,
    memNat peer st.explicitPeers = true →
    memNat topic st.meshTopics = false →
    (handleGraftSingle st peer topic out neg inB doPx mLen mHi).prunedTopics = [] :=
  @Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_ignores_unknown_topic

example : ∀ cap c,
    let r := capControlCounts cap c
    r.ihave + r.iwant + r.graft + r.prune + r.idontwant ≤ 5 * cap :=
  @Libp2pCodeCert.Proofs.capControlCounts_total_bounded

example : S9_RpcControlCapAndUnsubscribedNoCache capControlCounts handleReceivedMessage :=
  Libp2pCodeCert.Proofs.s9_rpc_control_cap_and_unsubscribed_no_cache

example : ∀ meshTopics explicitPeers st,
    Reachable (gossipTransSys meshTopics explicitPeers) st → GossipSafeInv st :=
  @Libp2pCodeCert.Proofs.gossip_all_reachable_safe

example : ∀ (batch : List (Nat × Nat)) (cap : Nat),
    checkAll (fun pr => decide (clampRemoteBackoff (some pr.1) pr.2 ≤ cap)) batch = true →
    ∀ pr, pr ∈ batch → clampRemoteBackoff (some pr.1) pr.2 ≤ cap :=
  @Libp2pCodeCert.Proofs.gossip_backoff_batch_cert_sound

example : S5_RendezvousPeerAndTotalRegBounded addRegistration :=
  Libp2pCodeCert.Proofs.s5_rendezvous_peer_and_total_reg_bounded

example : ∀ cfg st peer ns regId ttl,
    cfg.minTtl ≤ ttl → ttl ≤ cfg.maxTtl →
    findRegId peer ns st.regs = none →
    cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs →
    (addRegistration cfg st peer ns regId ttl).status = .unavailable ∧
    (addRegistration cfg st peer ns regId ttl).state = st :=
  @Libp2pCodeCert.Proofs.addRegistration_rejects_new_ns_at_peer_cap

example : ∀ cfg st peer ns regId oldId ttl,
    cfg.minTtl ≤ ttl → ttl ≤ cfg.maxTtl →
    findRegId peer ns st.regs = some oldId →
    (addRegistration cfg st peer ns regId ttl).status = .registered :=
  @Libp2pCodeCert.Proofs.addRegistration_allows_renewal_at_peer_cap

example : ∀ cfg st peer ns regId ttl,
    cfg.maxTtl < ttl ∨ ttl < cfg.minTtl →
    (addRegistration cfg st peer ns regId ttl).status = .invalidTtl ∧
    (addRegistration cfg st peer ns regId ttl).state = st :=
  @Libp2pCodeCert.Proofs.addRegistration_rejects_invalid_ttl

example : S6_RendezvousDiscoverCookieCacheBounded discoverInsertCookie :=
  Libp2pCodeCert.Proofs.s6_rendezvous_discover_cookie_cache_bounded

example : ∀ cfg st cid seen, cfg.maxCookies = 0 →
    (discoverInsertCookie cfg st cid seen).cookies = [] :=
  @Libp2pCodeCert.Proofs.discoverInsertCookie_zero_cap_empty

example : ∀ cfg st, Reachable (rendezvousTransSys cfg) st → RendezvousSafeInv cfg st :=
  @Libp2pCodeCert.Proofs.rendezvous_all_reachable_safe

example : S7_QuicPostHandshakeCertExpiryNoPanic remotePeerIdChecked :=
  Libp2pCodeCert.Proofs.s7_quic_post_handshake_cert_expiry_no_panic

example : ∀ w tFinish,
    w.hasIdentity = true → w.downcastOk = true → w.hasCert = true → w.notAfter < tFinish →
    remotePeerIdChecked w tFinish = .err .parseOrExpired :=
  @Libp2pCodeCert.Proofs.remotePeerIdChecked_expired_returns_parse_err

example : ∀ w tFinish,
    w.hasIdentity = true → w.downcastOk = true → w.hasCert = true →
    w.notBefore ≤ tFinish → tFinish ≤ w.notAfter → w.sigValid = true → w.hasLibp2pExt = true →
    remotePeerIdChecked w tFinish = .ok w.peerId :=
  @Libp2pCodeCert.Proofs.remotePeerIdChecked_valid_returns_peer_id

example : ∀ w tFinish, w.hasIdentity = false →
    remotePeerIdChecked w tFinish = .err .noCryptoIdentity :=
  @Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_identity_err

example : ∀ w tFinish, w.hasIdentity = true → w.downcastOk = false →
    remotePeerIdChecked w tFinish = .err .downcastFailed :=
  @Libp2pCodeCert.Proofs.remotePeerIdChecked_downcast_err

example : ∀ w tFinish, w.hasIdentity = true → w.downcastOk = true → w.hasCert = false →
    remotePeerIdChecked w tFinish = .err .noCertificate :=
  @Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_cert_err

example : ∀ w t0 {s0 s : QuicConnState},
    ReachableFrom (quicConnTransSys w t0) s0 s → s.clock < s0.clock → False :=
  @Libp2pCodeCert.Proofs.quicConn_clock_never_rolls_back

example : ∀ w t0 s, Reachable (quicConnTransSys w t0) s → QuicNoPanicInv s :=
  @Libp2pCodeCert.Proofs.quicConn_all_reachable_no_panic

/-! ## BugInjection Disproofs (15 Curated Refutation Results: L1–L7, M1–M2 + Clauses + Bundles) -/

example : ¬ S1_PruneUnknownTopicNoBackoffGrowth BugInjection.L1.handlePruneMutant :=
  BugInjection.L1.disproof

example : ¬ S2_GraftUnsubscribedNoTopicOrMeshInsert BugInjection.L2.handleGraftMutant :=
  BugInjection.L2.disproof

example :
    (BugInjection.L2.handleGraftMutant BugInjection.L2.witnessState 11 999 false false false true 0 12).state.peerTopics ≠
    BugInjection.L2.witnessState.peerTopics :=
  BugInjection.L2.disproof_peerTopics_pollution

example : ¬ S3_HeartbeatBackoffNoInstantOverflow BugInjection.L3.heartbeatRetainMutant :=
  BugInjection.L3.disproof

example : ¬ S4_PruneBackoffDurationBoundedNoPanic
    BugInjection.L4.clampRemoteBackoffMutant BugInjection.L4.updateBackoffMutant :=
  BugInjection.L4.disproof

example : ¬ (∀ raw defB, BugInjection.L4.clampRemoteBackoffMutant (some raw) defB ≤ MAX_REMOTE_PRUNE_BACKOFF_SECONDS) :=
  BugInjection.L4.disproof_unclamped_duration

example : ¬ S5_RendezvousPeerAndTotalRegBounded BugInjection.L5.addRegistrationMutant :=
  BugInjection.L5.disproof

example : ¬ S6_RendezvousDiscoverCookieCacheBounded BugInjection.L6.discoverInsertCookieMutant :=
  BugInjection.L6.disproof

example : ¬ S7_QuicPostHandshakeCertExpiryNoPanic BugInjection.L7.remotePeerIdMutant :=
  BugInjection.L7.disproof

example : ¬ S8_ExplicitPeerGraftRejectedWithPruneNoPx BugInjection.M1.handleGraftExplicitMutant :=
  BugInjection.M1.disproof

example : ¬ S9_RpcControlCapAndUnsubscribedNoCache
    BugInjection.M2.capControlCountsMutant BugInjection.M2.handleReceivedMessageMutant :=
  BugInjection.M2.disproof

example : ¬ S9_RpcControlCapAndUnsubscribedNoCache
    BugInjection.M2.capControlCountsMutant handleReceivedMessage :=
  BugInjection.M2.disproof_control_cap_hunk

example : ¬ S9_RpcControlCapAndUnsubscribedNoCache
    capControlCounts BugInjection.M2.handleReceivedMessageMutant :=
  BugInjection.M2.disproof_unsubscribed_cache_hunk

example :
    ¬ S1_PruneUnknownTopicNoBackoffGrowth BugInjection.L1.handlePruneMutant ∧
    ¬ S2_GraftUnsubscribedNoTopicOrMeshInsert BugInjection.L2.handleGraftMutant ∧
    ¬ S3_HeartbeatBackoffNoInstantOverflow BugInjection.L3.heartbeatRetainMutant ∧
    ¬ S4_PruneBackoffDurationBoundedNoPanic
        BugInjection.L4.clampRemoteBackoffMutant BugInjection.L4.updateBackoffMutant ∧
    ¬ S5_RendezvousPeerAndTotalRegBounded BugInjection.L5.addRegistrationMutant ∧
    ¬ S6_RendezvousDiscoverCookieCacheBounded BugInjection.L6.discoverInsertCookieMutant ∧
    ¬ S7_QuicPostHandshakeCertExpiryNoPanic BugInjection.L7.remotePeerIdMutant :=
  BugInjection.All.all_ghsa_disproofs

example :
    ¬ S8_ExplicitPeerGraftRejectedWithPruneNoPx BugInjection.M1.handleGraftExplicitMutant ∧
    ¬ S9_RpcControlCapAndUnsubscribedNoCache
        BugInjection.M2.capControlCountsMutant BugInjection.M2.handleReceivedMessageMutant ∧
    ¬ S9_RpcControlCapAndUnsubscribedNoCache
        BugInjection.M2.capControlCountsMutant handleReceivedMessage ∧
    ¬ S9_RpcControlCapAndUnsubscribedNoCache
        capControlCounts BugInjection.M2.handleReceivedMessageMutant :=
  BugInjection.All.all_hardening_disproofs

/-! ## Axiom Footprint Pins (`#guard_msgs`, Strictly `<= {propext}`, `0 Classical.choice`) -/

/-- info: 'Libp2pCodeCert.Proofs.s1_prune_unknown_topic_no_backoff_growth' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s1_prune_unknown_topic_no_backoff_growth

/-- info: 'Libp2pCodeCert.Proofs.handlePrune_unknown_topic_state_unchanged' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handlePrune_unknown_topic_state_unchanged

/-- info: 'Libp2pCodeCert.Proofs.handlePrune_preserves_meshTopics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handlePrune_preserves_meshTopics

/-- info: 'Libp2pCodeCert.Proofs.handlePrune_preserves_peerTopics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handlePrune_preserves_peerTopics

/-- info: 'Libp2pCodeCert.Proofs.s2_graft_unsubscribed_no_topic_or_mesh_insert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s2_graft_unsubscribed_no_topic_or_mesh_insert

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_never_mutates_peerTopics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_never_mutates_peerTopics

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_unsubscribed_disables_px' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_unsubscribed_disables_px

/-- info: 'Libp2pCodeCert.Proofs.s3_heartbeat_backoff_no_instant_overflow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s3_heartbeat_backoff_no_instant_overflow

/-- info: 'Libp2pCodeCert.Proofs.heartbeatRetainChecked_drops_on_overflow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.heartbeatRetainChecked_drops_on_overflow

/-- info: 'Libp2pCodeCert.Proofs.clampRemoteBackoff_le_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.clampRemoteBackoff_le_max

/-- info: 'Libp2pCodeCert.Proofs.clampRemoteBackoff_le_raw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.clampRemoteBackoff_le_raw

/-- info: 'Libp2pCodeCert.Proofs.clampRemoteBackoff_u64_max' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.clampRemoteBackoff_u64_max

/-- info: 'Libp2pCodeCert.Proofs.updateBackoffChecked_never_panics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.updateBackoffChecked_never_panics

/-- info: 'Libp2pCodeCert.Proofs.s4_prune_backoff_duration_bounded_no_panic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s4_prune_backoff_duration_bounded_no_panic

/-- info: 'Libp2pCodeCert.Proofs.remotePruneBackoffChecked_never_panics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePruneBackoffChecked_never_panics

/-- info: 'Libp2pCodeCert.Proofs.remotePruneBackoffChecked_bounded_expiry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePruneBackoffChecked_bounded_expiry

/-- info: 'Libp2pCodeCert.Proofs.graftFloodExtraPenaltyChecked_never_panics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.graftFloodExtraPenaltyChecked_never_panics

/-- info: 'Libp2pCodeCert.Proofs.checkedAddU64_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.checkedAddU64_exact

/-- info: 'Libp2pCodeCert.Proofs.s8_explicit_peer_graft_rejected_with_prune_no_px' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s8_explicit_peer_graft_rejected_with_prune_no_px

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_never_grafts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_never_grafts

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_prunes_known_topic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_prunes_known_topic

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_ignores_unknown_topic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_ignores_unknown_topic

/-- info: 'Libp2pCodeCert.Proofs.capControlCounts_total_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.capControlCounts_total_bounded

/-- info: 'Libp2pCodeCert.Proofs.s9_rpc_control_cap_and_unsubscribed_no_cache' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s9_rpc_control_cap_and_unsubscribed_no_cache

/-- info: 'Libp2pCodeCert.Proofs.gossip_all_reachable_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.gossip_all_reachable_safe

/-- info: 'Libp2pCodeCert.Proofs.gossip_backoff_batch_cert_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.gossip_backoff_batch_cert_sound

/-- info: 'Libp2pCodeCert.Proofs.s5_rendezvous_peer_and_total_reg_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s5_rendezvous_peer_and_total_reg_bounded

/-- info: 'Libp2pCodeCert.Proofs.addRegistration_rejects_new_ns_at_peer_cap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.addRegistration_rejects_new_ns_at_peer_cap

/-- info: 'Libp2pCodeCert.Proofs.addRegistration_allows_renewal_at_peer_cap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.addRegistration_allows_renewal_at_peer_cap

/-- info: 'Libp2pCodeCert.Proofs.addRegistration_rejects_invalid_ttl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.addRegistration_rejects_invalid_ttl

/-- info: 'Libp2pCodeCert.Proofs.s6_rendezvous_discover_cookie_cache_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s6_rendezvous_discover_cookie_cache_bounded

/-- info: 'Libp2pCodeCert.Proofs.discoverInsertCookie_zero_cap_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.discoverInsertCookie_zero_cap_empty

/-- info: 'Libp2pCodeCert.Proofs.rendezvous_all_reachable_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.rendezvous_all_reachable_safe

/-- info: 'Libp2pCodeCert.Proofs.s7_quic_post_handshake_cert_expiry_no_panic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s7_quic_post_handshake_cert_expiry_no_panic

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_expired_returns_parse_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_expired_returns_parse_err

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_valid_returns_peer_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_valid_returns_peer_id

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_identity_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_identity_err

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_downcast_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_downcast_err

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_cert_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_cert_err

/-- info: 'Libp2pCodeCert.Proofs.quicConn_clock_never_rolls_back' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.quicConn_clock_never_rolls_back

/-- info: 'Libp2pCodeCert.Proofs.quicConn_all_reachable_no_panic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.quicConn_all_reachable_no_panic

/-- info: 'BugInjection.L1.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L1.disproof

/-- info: 'BugInjection.L2.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L2.disproof

/-- info: 'BugInjection.L2.disproof_peerTopics_pollution' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L2.disproof_peerTopics_pollution

/-- info: 'BugInjection.L3.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L3.disproof

/-- info: 'BugInjection.L4.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L4.disproof

/-- info: 'BugInjection.L4.disproof_unclamped_duration' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L4.disproof_unclamped_duration

/-- info: 'BugInjection.L5.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L5.disproof

/-- info: 'BugInjection.L6.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L6.disproof

/-- info: 'BugInjection.L7.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L7.disproof

/-- info: 'BugInjection.M1.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.M1.disproof

/-- info: 'BugInjection.M2.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.M2.disproof

/-- info: 'BugInjection.M2.disproof_control_cap_hunk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.M2.disproof_control_cap_hunk

/-- info: 'BugInjection.M2.disproof_unsubscribed_cache_hunk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.M2.disproof_unsubscribed_cache_hunk

/-- info: 'BugInjection.All.all_ghsa_disproofs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.All.all_ghsa_disproofs

/-- info: 'BugInjection.All.all_hardening_disproofs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.All.all_hardening_disproofs

end Libp2pCodeCert.Challenge
