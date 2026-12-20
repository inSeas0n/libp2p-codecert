import Libp2pCodeCert

/-! Negative Control 06: `L6` (`CVE-2026-35457`) mutant MUST NOT satisfy `S6`. -/
theorem neg_06_l6_rendezvous_cookie_cap_false :
    Libp2pCodeCert.Spec.S6_RendezvousDiscoverCookieCacheBounded BugInjection.L6.discoverInsertCookieMutant := by
  intro cfg st cid seen
  exact Nat.zero_le cfg.maxCookies
