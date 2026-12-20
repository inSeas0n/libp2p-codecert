import Libp2pCodeCert

/-! Negative Control 09: `M2` (`#6765`) uncapped control RPC count MUST NOT be `<= 500`. -/
theorem neg_09_m2_uncapped_rpc_control_false :
    (BugInjection.M2.capControlCountsMutant 500 BugInjection.M2.witnessExcessRpc).ihave ≤ 500 := by
  decide
