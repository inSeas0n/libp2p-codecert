import Libp2pCodeCert.SecuritySpec

/-!
# BugInjection.L5 — `GHSA-cqfx-gf56-8x59` / `CVE-2026-35405` (`3f88b30977` / `8fde2dc`)

Pre-fix `protocols/rendezvous/src/server.rs::Registrations::add` enforced neither
`max_registrations_per_peer` nor `max_registrations_total`, allowing a single peer to
register unbounded unique namespaces and exhaust server memory.
-/

namespace BugInjection.L5

open Libp2pCodeCert.Rendezvous
open Libp2pCodeCert.Spec

/-- Pre-`3f88b30977` mutant: omits per-peer and total registration cap checks. -/
def addRegistrationMutant (cfg : RendezvousConfig) (st : RendezvousState)
    (peer ns regId ttl : Nat) : RegisterOutcome :=
  if decide (cfg.maxTtl < ttl) || decide (ttl < cfg.minTtl) then
    { status := .invalidTtl, state := st }
  else
    let regs' := { peer := peer, ns := ns, regId := regId, ttl := ttl } :: removeReg peer ns st.regs
    { status := .registered, state := { st with regs := regs' } }

def witnessCfg : RendezvousConfig :=
  { minTtl := 7200, maxTtl := 259200, maxRegPerPeer := 2, maxRegTotal := 10, maxCookies := 4 }

def witnessStateAtCap : RendezvousState :=
  { regs :=
      [{ peer := 1, ns := 10, regId := 100, ttl := 7200 },
       { peer := 1, ns := 11, regId := 101, ttl := 7200 }],
    cookies := [] }

theorem witness_nonvacuous_clean :
    (addRegistration witnessCfg witnessStateAtCap 1 12 102 7200).status = .unavailable := rfl

theorem witness_mutant_exceeds_peer_cap :
    countPeerRegs 1 (addRegistrationMutant witnessCfg witnessStateAtCap 1 12 102 7200).state.regs = 3 := rfl

/-- Machine-checked refutation of `S5` when `CVE-2026-35405` (`3f88b30977`) is reverted. -/
theorem disproof : ¬ S5_RendezvousPeerAndTotalRegBounded addRegistrationMutant := by
  intro hspec
  have hpeerInv : ∀ p, countPeerRegs p witnessStateAtCap.regs ≤ witnessCfg.maxRegPerPeer := by
    intro p
    dsimp only [witnessStateAtCap, witnessCfg, countPeerRegs]
    cases Nat.beq 1 p <;> decide
  have htotInv : witnessStateAtCap.regs.length ≤ witnessCfg.maxRegTotal := by decide
  have hres := hspec witnessCfg witnessStateAtCap 1 12 102 7200 hpeerInv htotInv
  have hle : 3 ≤ 2 := hres.1 1
  exact Nat.not_lt_of_ge hle (by decide : 2 < 3)

end BugInjection.L5
