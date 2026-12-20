import Libp2pCodeCert.SecuritySpec

/-!
# BugInjection.L4 — `GHSA-gc42-3jg7-rxr2` / `CVE-2026-33040` (`a7d59cbf91` / `v0.49.3`)

Pre-fix `protocols/gossipsub/src/backoff.rs::update_backoff` evaluated
`let instant = Instant::now() + time;` without `checked_add`, and `behaviour.rs`
passed unclamped `Duration::from_secs(backoff)` up to `u64::MAX`, triggering an
immediate remote panic on `PRUNE.backoff = u64::MAX`.
-/

namespace BugInjection.L4

open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Spec

/-- Pre-`5d47d9d` mutant: leaves remote `PRUNE.backoff` unclamped up to `u64::MAX`. -/
def clampRemoteBackoffMutant (raw : Option Nat) (defaultBackoff : Nat) : Nat :=
  match raw with
  | some b => b
  | none => defaultBackoff

/-- Pre-`a7d59cbf91` mutant: unchecked `Instant::now() + dur` panics when exceeding `maxInstant`. -/
def updateBackoffMutant (now dur maxInstant : Nat) : TimeCheckOutcome :=
  if decide (now + dur ≤ maxInstant) then
    { value := some (now + dur), keep := true, panicked := false }
  else
    { value := none, keep := false, panicked := true }

def witnessMaxInstant : Nat := 922337203685

theorem witness_nonvacuous_clean :
    clampRemoteBackoff (some U64_MAX_NAT) 60 = 3600 ∧
    (updateBackoffChecked 1000 U64_MAX_NAT witnessMaxInstant).panicked = false := ⟨rfl, rfl⟩

theorem witness_mutant_panics :
    (updateBackoffMutant 1000 U64_MAX_NAT witnessMaxInstant).panicked = true := rfl

/-- Machine-checked refutation of `S4` when `CVE-2026-33040` (`a7d59cbf91`) is reverted. -/
theorem disproof :
    ¬ S4_PruneBackoffDurationBoundedNoPanic clampRemoteBackoffMutant updateBackoffMutant := by
  intro hspec
  have hp := hspec.2 1000 U64_MAX_NAT witnessMaxInstant
  exact Bool.noConfusion hp

/-- Second-clause refutation: unclamped `u64::MAX` also violates the `3600 s` clamp alone. -/
theorem disproof_unclamped_duration :
    ¬ (∀ raw defB, clampRemoteBackoffMutant (some raw) defB ≤ MAX_REMOTE_PRUNE_BACKOFF_SECONDS) := by
  intro hbound
  have hle := hbound U64_MAX_NAT 60
  exact Nat.not_lt_of_ge hle (by decide : MAX_REMOTE_PRUNE_BACKOFF_SECONDS < U64_MAX_NAT)

end BugInjection.L4
