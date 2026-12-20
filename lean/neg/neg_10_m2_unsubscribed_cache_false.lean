import Libp2pCodeCert

/-! Negative Control 10: `M2` (`#6711`) unsubscribed message mutant MUST NOT leave `mcache` empty. -/
theorem neg_10_m2_unsubscribed_cache_false :
    (BugInjection.M2.handleReceivedMessageMutant BugInjection.M2.witnessState 77 999 true).mcache = [] := by
  rfl
