import Libp2pCodeCert.SecuritySpec

/-!
# BugInjection.L2 — `GHSA-g3g5-x568-qvqx` / `CVE-2026-95859` (`7cacf1397e` / `#6608`)

Pre-fix `protocols/gossipsub/src/behaviour.rs::handle_graft` blindly inserted every
GRAFTed topic into `connected_peer.topics` and grafted unsubscribed peers without
checking `connected_peer.topics.contains(&topic_hash)`. Both hunks are refuted here.
-/

namespace BugInjection.L2

open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Spec

/-- Pre-`7cacf1397e` mutant: inserts `topic` into `peerTopics` and grafts unsubscribed peers. -/
def handleGraftMutant (st : GossipState) (peer topic : Nat)
    (isOutbound negScore inBackoff defaultDoPx : Bool) (meshLen meshNHigh : Nat) :
    GraftStepResult :=
  let st1 := { st with peerTopics := insertPairUnique peer topic st.peerTopics }
  if memNat peer st1.explicitPeers then
    handleGraftExplicit st1 peer [topic]
  else if !memNat topic st1.meshTopics then
    { state := st1, prunedTopics := [], pxAllowed := false, grafted := false }
  else if memPair topic peer st1.meshPeers then
    { state := st1, prunedTopics := [], pxAllowed := defaultDoPx, grafted := false }
  else if inBackoff || negScore then
    { state := st1, prunedTopics := [topic], pxAllowed := false, grafted := false }
  else if decide (meshNHigh ≤ meshLen) && !isOutbound then
    { state := st1, prunedTopics := [topic], pxAllowed := defaultDoPx, grafted := false }
  else
    { state := { st1 with meshPeers := insertPairUnique topic peer st1.meshPeers },
      prunedTopics := [],
      pxAllowed := defaultDoPx,
      grafted := true }

def witnessState : GossipState :=
  { meshTopics := [7],
    meshPeers := [],
    peerTopics := [],
    explicitPeers := [],
    backoffs := [],
    dupCache := [],
    mcache := [] }

theorem witness_nonvacuous_clean :
    let res := handleGraftSingle witnessState 11 7 false false false true 0 12
    res.state.peerTopics = [] ∧ res.grafted = false := ⟨rfl, rfl⟩

theorem witness_mutant_inserts_topic_and_grafts :
    let res := handleGraftMutant witnessState 11 7 false false false true 0 12
    res.state.peerTopics = [(11, 7)] ∧ res.grafted = true := ⟨rfl, rfl⟩

/-- Machine-checked refutation of `S2` when `CVE-2026-95859` (`7cacf1397e`) is reverted. -/
theorem disproof : ¬ S2_GraftUnsubscribedNoTopicOrMeshInsert handleGraftMutant := by
  intro hspec
  have h := hspec witnessState 11 7 false false false true 0 12 rfl
  exact Bool.noConfusion h.2

/-- Second-hunk check: mutant also violates `peerTopics` immutability even on unknown topics. -/
theorem disproof_peerTopics_pollution :
    (handleGraftMutant witnessState 11 999 false false false true 0 12).state.peerTopics ≠
    witnessState.peerTopics := by
  intro h
  cases h

end BugInjection.L2
