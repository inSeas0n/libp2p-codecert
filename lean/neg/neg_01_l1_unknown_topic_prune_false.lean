import Libp2pCodeCert

/-! Negative Control 01: `L1` (`GHSA-vrx6-jcp8-vm7m`) mutant MUST NOT satisfy `S1`. -/
theorem neg_01_l1_unknown_topic_prune_false :
    Libp2pCodeCert.Spec.S1_PruneUnknownTopicNoBackoffGrowth BugInjection.L1.handlePruneMutant := by
  intro st peer topic rawBackoff defB now maxI _
  rfl
