import Libp2pCodeCert

/-! Negative Control 12 (`T2-HN1`): Palomar `#guard_msgs` MUST reject tampered custom axiom or `Classical.choice`. -/
axiom t2_hn1_injected : False

theorem neg_12_t2_hn1_tampered : True := by
  have _ := t2_hn1_injected
  exact True.intro

/-- info: 'neg_12_t2_hn1_tampered' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms neg_12_t2_hn1_tampered
