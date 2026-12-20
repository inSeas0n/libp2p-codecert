import Libp2pCodeCert

/-! Negative Control 11: `sorry` MUST be rejected fail-closed under `-DwarningAsError=true -Dwarn.sorry=true`. -/
theorem neg_11_sorry_rejected : False := by
  sorry
