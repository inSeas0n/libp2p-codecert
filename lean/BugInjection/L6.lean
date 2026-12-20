import Libp2pCodeCert.SecuritySpec

/-!
# BugInjection.L6 — `GHSA-v5hw-cv9c-rpg7` / `CVE-2026-35457` (`3f88b30977` / `8fde2dc`)

Pre-fix `protocols/rendezvous/src/server.rs` stored pagination cookies in an unbounded
`HashMap<Cookie, HashSet<RegistrationId>>` instead of `LruCache::new(config.max_cookies)`,
allowing repeated `DISCOVER` queries to exhaust server memory.
-/

namespace BugInjection.L6

open Libp2pCodeCert.Rendezvous
open Libp2pCodeCert.Spec

/-- Pre-`3f88b30977` mutant: unbounded cookie insertion ignoring `cfg.maxCookies`. -/
def discoverInsertCookieMutant (_cfg : RendezvousConfig) (st : RendezvousState)
    (cookieId : Nat) (seenIds : List Nat) : RendezvousState :=
  { st with cookies := { cookieId := cookieId, seenIds := seenIds } :: removeCookie cookieId st.cookies }

def witnessCfg : RendezvousConfig :=
  { minTtl := 7200, maxTtl := 259200, maxRegPerPeer := 32, maxRegTotal := 10000, maxCookies := 2 }

def witnessStateAtCookieCap : RendezvousState :=
  { regs := [],
    cookies :=
      [{ cookieId := 1, seenIds := [10] },
       { cookieId := 2, seenIds := [10] }] }

theorem witness_nonvacuous_clean :
    (discoverInsertCookie witnessCfg witnessStateAtCookieCap 3 [10]).cookies.length = 2 := rfl

theorem witness_mutant_exceeds_cookie_cap :
    (discoverInsertCookieMutant witnessCfg witnessStateAtCookieCap 3 [10]).cookies.length = 3 := rfl

/-- Machine-checked refutation of `S6` when `CVE-2026-35457` (`3f88b30977`) is reverted. -/
theorem disproof : ¬ S6_RendezvousDiscoverCookieCacheBounded discoverInsertCookieMutant := by
  intro hspec
  have hle : 3 ≤ 2 := hspec witnessCfg witnessStateAtCookieCap 3 [10]
  exact Nat.not_lt_of_ge hle (by decide : 2 < 3)

end BugInjection.L6
