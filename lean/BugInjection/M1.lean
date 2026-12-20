import Libp2pCodeCert.SecuritySpec

/-!
# BugInjection.M1 — Explicit-Peer `GRAFT` Ignored Without `PRUNE` (`9f87b6c305` / `#6840`)

Pre-`9f87b6c305` `protocols/gossipsub/src/behaviour.rs::handle_graft` logged a warning
and returned immediately when `self.explicit_peers.contains(peer_id)` without sending
a `PRUNE` for each known topic, leaving the explicit peer keeping the node in its mesh.
-/

namespace BugInjection.M1

open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Spec

/-- Pre-`9f87b6c305` mutant: ignores explicit-peer `GRAFT` silently (0 `PRUNE`s emitted). -/
def handleGraftExplicitMutant (st : GossipState) (_peer : Nat) (_topics : List Nat) :
    GraftStepResult :=
  { state := st, prunedTopics := [], pxAllowed := false, grafted := false }

def witnessState : GossipState :=
  { meshTopics := [1, 2],
    meshPeers := [],
    peerTopics := [(9, 1), (9, 2)],
    explicitPeers := [9],
    backoffs := [],
    dupCache := [],
    mcache := [] }

theorem witness_nonvacuous_clean :
    (handleGraftExplicit witnessState 9 [1, 2, 999]).prunedTopics = [1, 2] ∧
    (handleGraftExplicit witnessState 9 [1, 2, 999]).pxAllowed = false := ⟨rfl, rfl⟩

theorem witness_mutant_emits_zero_prunes :
    (handleGraftExplicitMutant witnessState 9 [1, 2, 999]).prunedTopics = [] := rfl

/-- Machine-checked refutation of `S8` when `#6840` (`9f87b6c305`) is reverted. -/
theorem disproof : ¬ S8_ExplicitPeerGraftRejectedWithPruneNoPx handleGraftExplicitMutant := by
  intro hspec
  have h := hspec witnessState 9 [1, 2, 999]
  have hmem : 1 ∈ (handleGraftExplicitMutant witnessState 9 [1, 2, 999]).prunedTopics :=
    h.2.2.2.1 1 (List.Mem.head [2, 999]) rfl
  cases hmem

end BugInjection.M1
