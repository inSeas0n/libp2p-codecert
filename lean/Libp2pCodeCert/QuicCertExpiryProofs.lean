import Libp2pCodeCert.SecuritySpec

/-!
# Libp2pCodeCert.QuicCertExpiryProofs — Machine-Checked Post-Handshake Cert-Expiry Proofs

Proves `S7` (`L7` `GHSA-5hq8-qhww-jm7q` / `CVE-2026-61544`, `e8f35e12c2`), structured
`Result` error propagation across all 4 failure branches of `remote_peer_id`, monotonic
handshake clock progression via `ConstellationCore.Protocol.epoch_mono_reachable` &
`epoch_no_rollback`, and multi-step `QuicNoPanicInv` reachability via
`ConstellationCore.Protocol.inv_holds_all_reachable`.
Axiom ceiling: strictly `<= {propext}` (`0` `Classical.choice`, `0` `Quot.sound`).
-/

namespace Libp2pCodeCert.Proofs

open ConstellationCore.Protocol
open Libp2pCodeCert.QuicCertExpiry
open Libp2pCodeCert.Spec

theorem parseCertAt_none_of_expired (w : CertWindow) (tFinish : Nat)
    (hexp : w.notAfter < tFinish) :
    parseCertAt w tFinish = none := by
  dsimp only [parseCertAt]
  have hf : decide (tFinish ≤ w.notAfter) = false := decide_eq_false (Nat.not_le_of_gt hexp)
  rw [hf]
  cases decide (w.notBefore ≤ tFinish) <;> rfl

theorem parseCertAt_none_of_not_yet_valid (w : CertWindow) (tFinish : Nat)
    (hearly : tFinish < w.notBefore) :
    parseCertAt w tFinish = none := by
  dsimp only [parseCertAt]
  have hf : decide (w.notBefore ≤ tFinish) = false := decide_eq_false (Nat.not_le_of_gt hearly)
  rw [hf]
  rfl

theorem remotePeerIdChecked_never_panics (w : CertWindow) (tFinish : Nat) :
    remotePeerIdChecked w tFinish ≠ .panicked := by
  dsimp only [remotePeerIdChecked]
  cases w.hasIdentity with
  | false => intro h; exact QuicOutcome.noConfusion h
  | true =>
    cases w.downcastOk with
    | false => intro h; exact QuicOutcome.noConfusion h
    | true =>
      cases w.hasCert with
      | false => intro h; exact QuicOutcome.noConfusion h
      | true =>
        cases parseCertAt w tFinish with
        | some _ => intro h; exact QuicOutcome.noConfusion h
        | none => intro h; exact QuicOutcome.noConfusion h

theorem remotePeerIdChecked_rejects_expired (w : CertWindow) (tFinish : Nat)
    (hexp : w.notAfter < tFinish) (pid : Nat) :
    remotePeerIdChecked w tFinish ≠ .ok pid := by
  dsimp only [remotePeerIdChecked]
  cases w.hasIdentity with
  | false => intro h; exact QuicOutcome.noConfusion h
  | true =>
    cases w.downcastOk with
    | false => intro h; exact QuicOutcome.noConfusion h
    | true =>
      cases w.hasCert with
      | false => intro h; exact QuicOutcome.noConfusion h
      | true =>
        rw [parseCertAt_none_of_expired w tFinish hexp]
        intro h; exact QuicOutcome.noConfusion h

theorem s7_quic_post_handshake_cert_expiry_no_panic :
    S7_QuicPostHandshakeCertExpiryNoPanic remotePeerIdChecked :=
  fun w tFinish =>
    ⟨remotePeerIdChecked_never_panics w tFinish,
     remotePeerIdChecked_rejects_expired w tFinish⟩

theorem remotePeerIdChecked_expired_returns_parse_err (w : CertWindow) (tFinish : Nat)
    (hid : w.hasIdentity = true) (hdc : w.downcastOk = true) (hc : w.hasCert = true)
    (hexp : w.notAfter < tFinish) :
    remotePeerIdChecked w tFinish = .err .parseOrExpired := by
  dsimp only [remotePeerIdChecked]
  rw [hid, hdc, hc, parseCertAt_none_of_expired w tFinish hexp]
  rfl

theorem remotePeerIdChecked_valid_returns_peer_id (w : CertWindow) (tFinish : Nat)
    (hid : w.hasIdentity = true) (hdc : w.downcastOk = true) (hc : w.hasCert = true)
    (hlo : w.notBefore ≤ tFinish) (hhi : tFinish ≤ w.notAfter)
    (hsig : w.sigValid = true) (hext : w.hasLibp2pExt = true) :
    remotePeerIdChecked w tFinish = .ok w.peerId := by
  dsimp only [remotePeerIdChecked, parseCertAt]
  rw [hid, hdc, hc, decide_eq_true hlo, decide_eq_true hhi, hsig, hext]
  rfl

theorem remotePeerIdChecked_missing_identity_err (w : CertWindow) (tFinish : Nat)
    (hno : w.hasIdentity = false) :
    remotePeerIdChecked w tFinish = .err .noCryptoIdentity := by
  dsimp only [remotePeerIdChecked]
  rw [hno]
  rfl

theorem remotePeerIdChecked_downcast_err (w : CertWindow) (tFinish : Nat)
    (hid : w.hasIdentity = true) (hno : w.downcastOk = false) :
    remotePeerIdChecked w tFinish = .err .downcastFailed := by
  dsimp only [remotePeerIdChecked]
  rw [hid, hno]
  rfl

theorem remotePeerIdChecked_missing_cert_err (w : CertWindow) (tFinish : Nat)
    (hid : w.hasIdentity = true) (hdc : w.downcastOk = true) (hno : w.hasCert = false) :
    remotePeerIdChecked w tFinish = .err .noCertificate := by
  dsimp only [remotePeerIdChecked]
  rw [hid, hdc, hno]
  rfl

/-! ### `ConstellationCore.Protocol` Clock Monotonicity & Reachability Bridges -/

theorem quicConn_clock_mono (w : CertWindow) (t0 : Nat) :
    EpochMono (quicConnTransSys w t0) (fun s => s.clock) := by
  intro s s' hstep
  cases hstep with
  | advanceClock dt => exact Nat.le_add_right s.clock dt
  | verifyTls _ _ _ => exact Nat.le_refl _
  | finishHandshake _ _ => exact Nat.le_refl _

theorem quicConn_clock_never_rolls_back (w : CertWindow) (t0 : Nat) {s0 s : QuicConnState}
    (hr : ReachableFrom (quicConnTransSys w t0) s0 s) (hlt : s.clock < s0.clock) : False :=
  epoch_no_rollback (quicConnTransSys w t0) (fun st => st.clock) (quicConn_clock_mono w t0) hr hlt

theorem quicConn_no_panic_preserved (w : CertWindow) (t0 : Nat) :
    InvPreserved (quicConnTransSys w t0) QuicNoPanicInv := by
  constructor
  · intro s hinit
    rw [hinit]
    exact trivial
  · intro s s' hinv hstep
    cases hstep with
    | advanceClock _ => exact hinv
    | verifyTls _ _ _ => exact True.intro
    | finishHandshake _ _ => exact remotePeerIdChecked_never_panics s.cert s.clock

/-- Multi-step QUIC post-handshake non-panicking theorem reusing `inv_holds_all_reachable`. -/
theorem quicConn_all_reachable_no_panic (w : CertWindow) (t0 : Nat) :
    ∀ s, Reachable (quicConnTransSys w t0) s → QuicNoPanicInv s :=
  inv_holds_all_reachable (quicConnTransSys w t0) QuicNoPanicInv
    (quicConn_no_panic_preserved w t0)

end Libp2pCodeCert.Proofs
