import Libp2pCodeCert

/-! Negative Control 02: `L2` (`CVE-2026-95859`) mutant MUST NOT satisfy `S2`. -/
theorem neg_02_l2_unsubscribed_graft_false :
    Libp2pCodeCert.Spec.S2_GraftUnsubscribedNoTopicOrMeshInsert BugInjection.L2.handleGraftMutant := by
  intro st peer topic out neg inB doPx mLen mHi _
  exact ⟨rfl, rfl⟩
