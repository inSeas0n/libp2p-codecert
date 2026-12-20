import Libp2pCodeCert.ConstellationCoreSingle

/-!
# Libp2pCodeCert.QuicCertExpirySpec — Formal Model of `libp2p-quic` Post-Handshake Cert Expiry

Faithful Pure-`Init` Lean 4.37.0 model of `libp2p/rust-libp2p` commit
`7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4` across:
- `transports/quic/src/connection/connecting.rs` (`remote_peer_id`, `Connecting::poll`, fix `e8f35e12c2`)
- `transports/quic/src/connection/incoming.rs` (`Incoming::poll`)
- `transports/tls/src/certificate.rs` (`parse`, `P2pCertificate::verify`)

Covers security invariant `S7` (`L7` `GHSA-5hq8-qhww-jm7q` / `CVE-2026-61544`): delayed
post-handshake certificate expiry returns structured `Err(ProtocolViolation)` and NEVER
panics. Uses `ConstellationCore.Protocol.EpochMono` to formalize monotonic handshake clock
progression (`tVerify <= tFinish`). Zero Mathlib, zero `Classical.choice`.
-/

namespace Libp2pCodeCert.QuicCertExpiry

open ConstellationCore.Protocol

structure CertWindow where
  notBefore : Nat
  notAfter : Nat
  peerId : Nat
  hasIdentity : Bool
  downcastOk : Bool
  hasCert : Bool
  sigValid : Bool
  hasLibp2pExt : Bool
  deriving DecidableEq, Repr

inductive QuicPeerError where
  | noCryptoIdentity
  | downcastFailed
  | noCertificate
  | parseOrExpired
  deriving DecidableEq, Repr

inductive QuicOutcome where
  | ok (peerId : Nat)
  | err (e : QuicPeerError)
  | panicked
  deriving DecidableEq, Repr

def isPanicked : QuicOutcome → Bool
  | .panicked => true
  | _ => false

/-- Models `transports/tls/src/certificate.rs:379-423` (`P2pCertificate::verify` + `parse`). -/
def parseCertAt (w : CertWindow) (tNow : Nat) : Option Nat :=
  if decide (w.notBefore ≤ tNow) && decide (tNow ≤ w.notAfter) &&
     w.sigValid && w.hasLibp2pExt then
    some w.peerId
  else
    none

/-- Models `transports/quic/src/connection/connecting.rs:55-78` (`remote_peer_id`, fix `e8f35e12c2`):
    every post-handshake failure maps to structured `Err(TransportError(PROTOCOL_VIOLATION))`. -/
def remotePeerIdChecked (w : CertWindow) (tFinish : Nat) : QuicOutcome :=
  if !w.hasIdentity then
    .err .noCryptoIdentity
  else if !w.downcastOk then
    .err .downcastFailed
  else if !w.hasCert then
    .err .noCertificate
  else
    match parseCertAt w tFinish with
    | some pid => .ok pid
    | none => .err .parseOrExpired

/-- Handshake phase state machine tracking monotonic wall clock (`tVerify <= tFinish`). -/
inductive HandshakePhase where
  | handshaking
  | verifiedAt (tVerify : Nat)
  | completed (outcome : QuicOutcome)
  deriving DecidableEq, Repr

structure QuicConnState where
  cert : CertWindow
  clock : Nat
  phase : HandshakePhase
  deriving DecidableEq, Repr

/-- Monotone clock transition system for post-handshake expiry race (`tVerify <= tFinish`). -/
inductive QuicConnStep : QuicConnState → QuicConnState → Prop where
  | advanceClock (s : QuicConnState) (dt : Nat) :
      QuicConnStep s { s with clock := s.clock + dt }
  | verifyTls (s : QuicConnState) (pid : Nat)
      (hphase : s.phase = .handshaking)
      (hvalid : parseCertAt s.cert s.clock = some pid) :
      QuicConnStep s { s with phase := .verifiedAt s.clock }
  | finishHandshake (s : QuicConnState) (tV : Nat)
      (hphase : s.phase = .verifiedAt tV) :
      QuicConnStep s { s with phase := .completed (remotePeerIdChecked s.cert s.clock) }

def quicConnInit (w : CertWindow) (t0 : Nat) (s : QuicConnState) : Prop :=
  s = { cert := w, clock := t0, phase := .handshaking }

def quicConnTransSys (w : CertWindow) (t0 : Nat) : TransSys QuicConnState :=
  { init := quicConnInit w t0,
    step := QuicConnStep }

def QuicNoPanicInv (s : QuicConnState) : Prop :=
  match s.phase with
  | .handshaking => True
  | .verifiedAt _ => True
  | .completed out => out ≠ .panicked

end Libp2pCodeCert.QuicCertExpiry
