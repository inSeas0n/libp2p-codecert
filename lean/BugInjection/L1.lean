import Libp2pCodeCert.SecuritySpec

/-!
# BugInjection.L1 — `GHSA-vrx6-jcp8-vm7m` (`6c5a10b410` / `#6707`)

Pre-fix `protocols/gossipsub/src/behaviour.rs::handle_prune` omitted the
`if !self.mesh.contains_key(&topic_hash) { continue; }` guard and called
`remove_peer_from_mesh(peer_id, &topic_hash, backoff, true)` unconditionally,
allowing remote peers to insert unbounded unknown-topic entries into `self.backoffs`.
-/

namespace BugInjection.L1

open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Spec

/-- Pre-`6c5a10b410` mutant: updates `backoffs` even when `topic` is absent from `meshTopics`. -/
def handlePruneMutant (st : GossipState) (peer topic : Nat) (rawBackoff : Option Nat)
    (defaultBackoff now maxInstant : Nat) : GossipState :=
  let meshPeers' := removePair topic peer st.meshPeers
  let dur := clampRemoteBackoff rawBackoff defaultBackoff
  match checkedInstantAdd now dur maxInstant with
  | some exp =>
    { st with
      meshPeers := meshPeers',
      backoffs := upsertBackoff topic peer exp st.backoffs }
  | none =>
    { st with meshPeers := meshPeers' }

def witnessState : GossipState :=
  { meshTopics := [1],
    meshPeers := [],
    peerTopics := [],
    explicitPeers := [],
    backoffs := [],
    dupCache := [],
    mcache := [] }

theorem witness_nonvacuous_clean :
    (handlePrune witnessState 42 999 (some 60) 60 1000 100000).backoffs = [] := rfl

theorem witness_mutant_grows_backoffs :
    (handlePruneMutant witnessState 42 999 (some 60) 60 1000 100000).backoffs.length = 1 := rfl

/-- Machine-checked refutation of `S1` when `GHSA-vrx6-jcp8-vm7m` (`6c5a10b410`) is reverted. -/
theorem disproof : ¬ S1_PruneUnknownTopicNoBackoffGrowth handlePruneMutant := by
  intro hspec
  have heq := hspec witnessState 42 999 (some 60) 60 1000 100000 rfl
  cases heq

end BugInjection.L1
