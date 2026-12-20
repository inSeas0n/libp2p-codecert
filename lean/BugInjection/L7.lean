import Libp2pCodeCert.SecuritySpec

/-!
# BugInjection.L7 — `GHSA-5hq8-qhww-jm7q` / `CVE-2026-61544` (`e8f35e12c2` / `#6525`)

Pre-fix `transports/quic/src/connection/connecting.rs::remote_peer_id` unwrapped
`libp2p_tls::certificate::parse(end_entity).expect("the certificate was validated during TLS handshake; qed")`.
When a short-lived certificate passed TLS handshake verification at `tVerify <= notAfter`
and expired before `Connecting::poll` called `remote_peer_id` at `tFinish > notAfter`,
the `.expect(...)` panicked the QUIC transport task.
-/

namespace BugInjection.L7

open Libp2pCodeCert.QuicCertExpiry
open Libp2pCodeCert.Spec

/-- Pre-`e8f35e12c2` mutant: panics via `.expect(...)` when post-handshake cert parse fails. -/
def remotePeerIdMutant (w : CertWindow) (tFinish : Nat) : QuicOutcome :=
  if !w.hasIdentity then .panicked
  else if !w.downcastOk then .panicked
  else if !w.hasCert then .panicked
  else
    match parseCertAt w tFinish with
    | some pid => .ok pid
    | none => .panicked

def witnessExpiredCert : CertWindow :=
  { notBefore := 50,
    notAfter := 100,
    peerId := 777,
    hasIdentity := true,
    downcastOk := true,
    hasCert := true,
    sigValid := true,
    hasLibp2pExt := true }

theorem witness_valid_during_handshake :
    parseCertAt witnessExpiredCert 100 = some 777 := rfl

theorem witness_nonvacuous_clean :
    remotePeerIdChecked witnessExpiredCert 200 = .err .parseOrExpired := rfl

theorem witness_mutant_panics_on_expiry :
    remotePeerIdMutant witnessExpiredCert 200 = .panicked := rfl

/-- Machine-checked refutation of `S7` when `CVE-2026-61544` (`e8f35e12c2`) is reverted. -/
theorem disproof : ¬ S7_QuicPostHandshakeCertExpiryNoPanic remotePeerIdMutant := by
  intro hspec
  have hnoPanic := (hspec witnessExpiredCert 200).1
  exact hnoPanic rfl

end BugInjection.L7
