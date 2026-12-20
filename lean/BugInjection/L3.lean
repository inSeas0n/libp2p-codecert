import Libp2pCodeCert.SecuritySpec

/-!
# BugInjection.L3 — `GHSA-xqmp-fxgv-xvq5` / `CVE-2026-34219` (`5d47d9d` / `v0.49.4`)

Pre-fix `protocols/gossipsub/src/backoff.rs::heartbeat` evaluated `backoff_time + slack > now`
with unchecked `Instant` addition. An attacker-supplied `PRUNE.backoff` close to the platform
`Instant` ceiling passed `update_backoff` (`now + dur <= maxInstant`), then panicked inside
`heartbeat()` when adding `slack` overflowed `maxInstant`.
-/

namespace BugInjection.L3

open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Spec

/-- Pre-`5d47d9d` mutant: unchecked `backoffExpiry + slack` panics when exceeding `maxInstant`. -/
def heartbeatRetainMutant (backoffExpiry slack now maxInstant : Nat) : TimeCheckOutcome :=
  if decide (backoffExpiry + slack ≤ maxInstant) then
    { value := some (backoffExpiry + slack),
      keep := decide (now < backoffExpiry + slack),
      panicked := false }
  else
    { value := none, keep := false, panicked := true }

def witnessMaxInstant : Nat := 922337203685
def witnessNow : Nat := 1000
def witnessSlack : Nat := 10
def witnessNearMaxExpiry : Nat := 922337203680

theorem witness_nonvacuous_clean :
    heartbeatRetainChecked witnessNearMaxExpiry witnessSlack witnessNow witnessMaxInstant =
      { value := none, keep := false, panicked := false } := rfl

theorem witness_mutant_panics :
    (heartbeatRetainMutant witnessNearMaxExpiry witnessSlack witnessNow witnessMaxInstant).panicked = true := rfl

/-- Machine-checked refutation of `S3` when `CVE-2026-34219` (`5d47d9d`) is reverted. -/
theorem disproof : ¬ S3_HeartbeatBackoffNoInstantOverflow heartbeatRetainMutant := by
  intro hspec
  have h := hspec witnessNearMaxExpiry witnessSlack witnessNow witnessMaxInstant
  exact Bool.noConfusion h

end BugInjection.L3
