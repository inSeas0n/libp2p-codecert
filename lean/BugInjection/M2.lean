import Libp2pCodeCert.SecuritySpec

/-!
# BugInjection.M2 — Uncapped Per-Type RPC Controls (`07a11fb4d5` / `#6765`) & Unsubscribed Message Cache (`7a9dac35d1` / `#6711`)

Covers BOTH security hardening commits paired in `M2`:
1. Pre-`07a11fb4d5` `protocols/gossipsub/src/protocol.rs` did not truncate per-type
   control vectors (`ihave`/`iwant`/`graft`/`prune`/`idontwant`) to `max_control_messages`.
2. Pre-`7a9dac35d1` `protocols/gossipsub/src/behaviour.rs::handle_received_message`
   inserted messages for unsubscribed topics into `duplicate_cache` and `mcache`
   before checking `self.mesh.contains_key(&message.topic)`.
Both clauses are independently disproved below (`0 sorry`, `0 Classical.choice`).
-/

namespace BugInjection.M2

open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Spec

/-- Pre-`07a11fb4d5` mutant: omits per-type `max_control_messages` truncation. -/
def capControlCountsMutant (_cap : Nat) (c : RpcControlCounts) : RpcControlCounts := c

/-- Pre-`7a9dac35d1` mutant: caches messages before checking `memNat topic st.meshTopics`. -/
def handleReceivedMessageMutant (st : GossipState) (msgId topic : Nat) (isValid : Bool) :
    GossipState :=
  if !isValid then
    st
  else if memNat msgId st.dupCache then
    st
  else
    { st with
      dupCache := msgId :: st.dupCache,
      mcache := (msgId, topic) :: st.mcache }

def witnessExcessRpc : RpcControlCounts :=
  { ihave := 600, iwant := 501, graft := 750, prune := 512, idontwant := 1000 }

def witnessState : GossipState :=
  { meshTopics := [1],
    meshPeers := [],
    peerTopics := [],
    explicitPeers := [],
    backoffs := [],
    dupCache := [],
    mcache := [] }

theorem witness_nonvacuous_clean :
    capControlCounts 500 witnessExcessRpc =
      { ihave := 500, iwant := 500, graft := 500, prune := 500, idontwant := 500 } ∧
    (handleReceivedMessage witnessState 77 999 true).mcache = [] := ⟨rfl, rfl⟩

/-- Clause-1 refutation: reverting `#6765` (`07a11fb4d5`) alone violates `S9`. -/
theorem disproof_control_cap_hunk :
    ¬ S9_RpcControlCapAndUnsubscribedNoCache capControlCountsMutant handleReceivedMessage := by
  intro hspec
  have hle : 600 ≤ 500 := (hspec.1 500 witnessExcessRpc).1
  exact Nat.not_lt_of_ge hle (by decide : 500 < 600)

/-- Clause-2 refutation: reverting `#6711` (`7a9dac35d1`) alone violates `S9`. -/
theorem disproof_unsubscribed_cache_hunk :
    ¬ S9_RpcControlCapAndUnsubscribedNoCache capControlCounts handleReceivedMessageMutant := by
  intro hspec
  have hm := (hspec.2 witnessState 77 999 true rfl).1
  cases hm

/-- Combined `M2` refutation when both `#6765` and `#6711` are reverted. -/
theorem disproof :
    ¬ S9_RpcControlCapAndUnsubscribedNoCache capControlCountsMutant handleReceivedMessageMutant := by
  intro hspec
  have hm := (hspec.2 witnessState 77 999 true rfl).1
  cases hm

end BugInjection.M2
