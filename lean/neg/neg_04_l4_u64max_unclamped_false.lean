import Libp2pCodeCert

/-! Negative Control 04: `L4` (`CVE-2026-33040`) unclamped `u64::MAX` MUST NOT be `<= 3600`. -/
theorem neg_04_l4_u64max_unclamped_false :
    BugInjection.L4.clampRemoteBackoffMutant (some Libp2pCodeCert.Gossipsub.U64_MAX_NAT) 60 ≤
      Libp2pCodeCert.Gossipsub.MAX_REMOTE_PRUNE_BACKOFF_SECONDS := by
  decide
