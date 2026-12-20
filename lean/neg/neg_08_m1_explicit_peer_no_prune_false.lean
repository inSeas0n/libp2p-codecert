import Libp2pCodeCert

/-! Negative Control 08: `M1` (`#6840`) explicit-peer mutant MUST NOT satisfy `S8`. -/
theorem neg_08_m1_explicit_peer_no_prune_false :
    Libp2pCodeCert.Spec.S8_ExplicitPeerGraftRejectedWithPruneNoPx BugInjection.M1.handleGraftExplicitMutant := by
  intro st peer topics
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro _ _ _; exact List.Mem.head []
  · intro _ h; cases h
