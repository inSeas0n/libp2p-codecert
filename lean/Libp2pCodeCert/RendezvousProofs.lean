import Libp2pCodeCert.SecuritySpec

/-!
# Libp2pCodeCert.RendezvousProofs — Machine-Checked Soundness & Reachability Proofs

Proves `S5` (`L5` `CVE-2026-35405`), `S6` (`L6` `CVE-2026-35457`), renewal-at-cap
preservation (`#6738` `0167864`), cookie pruning monotonicity (`#6620` `c6b5f5c`), TTL
enforcement, and multi-step reachability safety (`RendezvousSafeInv` via
`ConstellationCore.Protocol.inv_holds_all_reachable`) in Pure-`Init` Lean 4.37.0.
Axiom ceiling: strictly `<= {propext}` (`0` `Classical.choice`, `0` `Quot.sound`).
-/

namespace Libp2pCodeCert.Proofs

open ConstellationCore.Protocol
open Libp2pCodeCert.Rendezvous
open Libp2pCodeCert.Spec

/-! ### Constructive Counting, Removal & Pruning Lemmas -/

theorem removeReg_length_le (peer ns : Nat) (rs : List RegEntry) :
    (removeReg peer ns rs).length ≤ rs.length := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    dsimp only [removeReg]
    cases (Nat.beq r.peer peer && Nat.beq r.ns ns) with
    | true => exact Nat.le_trans ih (Nat.le_succ rs.length)
    | false => exact Nat.succ_le_succ ih

theorem removeReg_length_lt_of_findRegId (peer ns oldId : Nat) (rs : List RegEntry)
    (h : findRegId peer ns rs = some oldId) :
    (removeReg peer ns rs).length < rs.length := by
  induction rs with
  | nil => cases h
  | cons r rs ih =>
    dsimp only [findRegId] at h
    dsimp only [removeReg]
    cases hcond : (Nat.beq r.peer peer && Nat.beq r.ns ns) with
    | true =>
      exact Nat.lt_succ_of_le (removeReg_length_le peer ns rs)
    | false =>
      rw [hcond] at h
      exact Nat.succ_lt_succ (ih h)

theorem countPeerRegs_removeReg_le (p peer ns : Nat) (rs : List RegEntry) :
    countPeerRegs p (removeReg peer ns rs) ≤ countPeerRegs p rs := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    dsimp only [removeReg, countPeerRegs]
    cases (Nat.beq r.peer peer && Nat.beq r.ns ns) with
    | true =>
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    | false =>
      exact Nat.add_le_add_left ih _

theorem countPeerRegs_removeReg_lt_of_findRegId (peer ns oldId : Nat) (rs : List RegEntry)
    (h : findRegId peer ns rs = some oldId) :
    countPeerRegs peer (removeReg peer ns rs) < countPeerRegs peer rs := by
  induction rs with
  | nil => cases h
  | cons r rs ih =>
    dsimp only [findRegId] at h
    dsimp only [removeReg, countPeerRegs]
    cases hcond : (Nat.beq r.peer peer && Nat.beq r.ns ns) with
    | true =>
      cases hp : Nat.beq r.peer peer with
      | true =>
        show countPeerRegs peer (removeReg peer ns rs) <
             (if true = true then 1 else 0) + countPeerRegs peer rs
        have hle := countPeerRegs_removeReg_le peer peer ns rs
        have h1 : (if true = true then 1 else 0) + countPeerRegs peer rs =
                  countPeerRegs peer rs + 1 := Nat.add_comm 1 _
        rw [h1]
        exact Nat.lt_succ_of_le hle
      | false =>
        rw [hp] at hcond
        exact False.elim (Bool.noConfusion hcond)
    | false =>
      rw [hcond] at h
      exact Nat.add_lt_add_left (ih h) _

theorem mem_removeReg_subset {peer ns : Nat} {rs : List RegEntry} {r : RegEntry}
    (hr : r ∈ removeReg peer ns rs) : r ∈ rs := by
  induction rs with
  | nil => cases hr
  | cons hd tl ih =>
    dsimp only [removeReg] at hr
    cases hcond : (Nat.beq hd.peer peer && Nat.beq hd.ns ns) with
    | true =>
      rw [hcond] at hr
      exact List.Mem.tail hd (ih hr)
    | false =>
      rw [hcond] at hr
      cases hr with
      | head => exact List.Mem.head tl
      | tail _ htl => exact List.Mem.tail hd (ih htl)

theorem pruneRegFromCookies_length_le (regId : Nat) (cs : List CookieEntry) :
    (pruneRegFromCookies regId cs).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    dsimp only [pruneRegFromCookies]
    cases removeNat regId c.seenIds with
    | nil => exact Nat.le_trans ih (Nat.le_succ cs.length)
    | cons _ _ => exact Nat.succ_le_succ ih

theorem list_take_length_le {α : Type u} (n : Nat) (xs : List α) :
    (xs.take n).length ≤ n := by
  rw [List.length_take]
  exact Nat.min_le_left n xs.length

/-! ### `S5` (`L5`, `CVE-2026-35405`): Per-Peer & Total Registration Caps -/

theorem s5_rendezvous_peer_and_total_reg_bounded :
    S5_RendezvousPeerAndTotalRegBounded addRegistration := by
  intro cfg st peer ns regId ttl hpeer htot
  dsimp only [addRegistration]
  cases httl : (decide (cfg.maxTtl < ttl) || decide (ttl < cfg.minTtl)) with
  | true => exact ⟨hpeer, htot⟩
  | false =>
    cases hfind : findRegId peer ns st.regs with
    | some oldId =>
      constructor
      · intro p
        have hgoal : (if Nat.beq peer p = true then 1 else 0) +
                     countPeerRegs p (removeReg peer ns st.regs) ≤ cfg.maxRegPerPeer := by
          cases hp : Nat.beq peer p with
          | true =>
            have hpeq : peer = p := Nat.eq_of_beq_eq_true hp
            rw [← hpeq]
            have hlt := countPeerRegs_removeReg_lt_of_findRegId peer ns oldId st.regs hfind
            have hadd : (if true = true then 1 else 0) +
                        countPeerRegs peer (removeReg peer ns st.regs) ≤
                        countPeerRegs peer st.regs := by
              rw [show (if true = true then 1 else 0) = 1 from rfl, Nat.add_comm]
              exact hlt
            exact Nat.le_trans hadd (hpeer peer)
          | false =>
            rw [show (if false = true then 1 else 0) = 0 from rfl, Nat.zero_add]
            exact Nat.le_trans (countPeerRegs_removeReg_le p peer ns st.regs) (hpeer p)
        exact hgoal
      · dsimp only [List.length]
        have hlt := removeReg_length_lt_of_findRegId peer ns oldId st.regs hfind
        exact Nat.le_trans hlt htot
    | none =>
      cases hcap : (decide (cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs) ||
                    decide (cfg.maxRegTotal ≤ st.regs.length)) with
      | true => exact ⟨hpeer, htot⟩
      | false =>
        have hcapPeerFalse : decide (cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs) = false := by
          cases h1 : decide (cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs) with
          | false => rfl
          | true => rw [h1] at hcap; exact False.elim (Bool.noConfusion hcap)
        have hcapTotFalse : decide (cfg.maxRegTotal ≤ st.regs.length) = false := by
          cases h1 : decide (cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs) with
          | true => rw [h1] at hcap; exact False.elim (Bool.noConfusion hcap)
          | false => rw [h1] at hcap; exact hcap
        have hltPeer : countPeerRegs peer st.regs < cfg.maxRegPerPeer :=
          Nat.lt_of_not_ge (of_decide_eq_false hcapPeerFalse)
        have hltTot : st.regs.length < cfg.maxRegTotal :=
          Nat.lt_of_not_ge (of_decide_eq_false hcapTotFalse)
        constructor
        · intro p
          have hgoal : (if Nat.beq peer p = true then 1 else 0) +
                       countPeerRegs p st.regs ≤ cfg.maxRegPerPeer := by
            cases hp : Nat.beq peer p with
            | true =>
              have hpeq : peer = p := Nat.eq_of_beq_eq_true hp
              rw [← hpeq, show (if true = true then 1 else 0) = 1 from rfl, Nat.add_comm]
              exact hltPeer
            | false =>
              rw [show (if false = true then 1 else 0) = 0 from rfl, Nat.zero_add]
              exact hpeer p
          exact hgoal
        · dsimp only [List.length]
          exact hltTot

/-- Exact boundary rejection when peer hits `maxRegPerPeer` on a new namespace (`L5`). -/
theorem addRegistration_rejects_new_ns_at_peer_cap
    (cfg : RendezvousConfig) (st : RendezvousState) (peer ns regId ttl : Nat)
    (httlLo : cfg.minTtl ≤ ttl) (httlHi : ttl ≤ cfg.maxTtl)
    (hnew : findRegId peer ns st.regs = none)
    (hatCap : cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs) :
    (addRegistration cfg st peer ns regId ttl).status = .unavailable ∧
    (addRegistration cfg st peer ns regId ttl).state = st := by
  dsimp only [addRegistration]
  have h1 : decide (cfg.maxTtl < ttl) = false := decide_eq_false (Nat.not_lt_of_ge httlHi)
  have h2 : decide (ttl < cfg.minTtl) = false := decide_eq_false (Nat.not_lt_of_ge httlLo)
  have h3 : decide (cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs) = true :=
    decide_eq_true hatCap
  rw [h1, h2, hnew, h3]
  exact ⟨rfl, rfl⟩

/-- `#6738` (`0167864`): peer at `maxRegPerPeer` CAN renew an existing `(peer, ns)` registration. -/
theorem addRegistration_allows_renewal_at_peer_cap
    (cfg : RendezvousConfig) (st : RendezvousState) (peer ns regId oldId ttl : Nat)
    (httlLo : cfg.minTtl ≤ ttl) (httlHi : ttl ≤ cfg.maxTtl)
    (hexists : findRegId peer ns st.regs = some oldId) :
    (addRegistration cfg st peer ns regId ttl).status = .registered := by
  dsimp only [addRegistration]
  have h1 : decide (cfg.maxTtl < ttl) = false := decide_eq_false (Nat.not_lt_of_ge httlHi)
  have h2 : decide (ttl < cfg.minTtl) = false := decide_eq_false (Nat.not_lt_of_ge httlLo)
  rw [h1, h2, hexists]
  rfl

/-- Out-of-range TTL is always rejected with `invalidTtl` and zero state change. -/
theorem addRegistration_rejects_invalid_ttl
    (cfg : RendezvousConfig) (st : RendezvousState) (peer ns regId ttl : Nat)
    (hbad : cfg.maxTtl < ttl ∨ ttl < cfg.minTtl) :
    (addRegistration cfg st peer ns regId ttl).status = .invalidTtl ∧
    (addRegistration cfg st peer ns regId ttl).state = st := by
  dsimp only [addRegistration]
  cases hbad with
  | inl hhi =>
    rw [decide_eq_true hhi]
    exact ⟨rfl, rfl⟩
  | inr hlo =>
    rw [decide_eq_true hlo]
    cases decide (cfg.maxTtl < ttl) <;> exact ⟨rfl, rfl⟩

/-! ### `S6` (`L6`, `CVE-2026-35457`): Bounded `DISCOVER` Cookie Cache -/

theorem s6_rendezvous_discover_cookie_cache_bounded :
    S6_RendezvousDiscoverCookieCacheBounded discoverInsertCookie := by
  intro cfg st cid seen
  dsimp only [discoverInsertCookie]
  exact list_take_length_le cfg.maxCookies _

theorem discoverInsertCookie_preserves_regs
    (cfg : RendezvousConfig) (st : RendezvousState) (cid : Nat) (seen : List Nat) :
    (discoverInsertCookie cfg st cid seen).regs = st.regs := rfl

theorem discoverInsertCookie_zero_cap_empty
    (cfg : RendezvousConfig) (st : RendezvousState) (cid : Nat) (seen : List Nat)
    (hzero : cfg.maxCookies = 0) :
    (discoverInsertCookie cfg st cid seen).cookies = [] := by
  dsimp only [discoverInsertCookie]
  rw [hzero]
  rfl

/-! ### Multi-Step Reachability Safety via `ConstellationCore.Protocol.inv_holds_all_reachable` -/

theorem rendezvousSafeInv_preserved (cfg : RendezvousConfig) :
    InvPreserved (rendezvousTransSys cfg) (RendezvousSafeInv cfg) := by
  constructor
  · intro st hinit
    rw [hinit]
    refine ⟨?_, Nat.zero_le _, ?_, Nat.zero_le _⟩
    · intro p; exact Nat.zero_le _
    · intro r hr; cases hr
  · intro st st' hinv hstep
    cases hstep with
    | register peer ns regId ttl =>
      have hcaps := s5_rendezvous_peer_and_total_reg_bounded cfg st peer ns regId ttl hinv.1 hinv.2.1
      refine ⟨hcaps.1, hcaps.2, ?_, ?_⟩
      · dsimp only [addRegistration]
        cases httl : (decide (cfg.maxTtl < ttl) || decide (ttl < cfg.minTtl)) with
        | true => exact hinv.2.2.1
        | false =>
          have hhiF : decide (cfg.maxTtl < ttl) = false := by
            cases h1 : decide (cfg.maxTtl < ttl) with
            | false => rfl
            | true => rw [h1] at httl; exact False.elim (Bool.noConfusion httl)
          have hloF : decide (ttl < cfg.minTtl) = false := by
            cases h1 : decide (cfg.maxTtl < ttl) with
            | true => rw [h1] at httl; exact False.elim (Bool.noConfusion httl)
            | false => rw [h1] at httl; exact httl
          have httlRange : cfg.minTtl ≤ ttl ∧ ttl ≤ cfg.maxTtl :=
            ⟨Nat.le_of_not_lt (of_decide_eq_false hloF),
             Nat.le_of_not_lt (of_decide_eq_false hhiF)⟩
          cases findRegId peer ns st.regs with
          | some oldId =>
            intro r hr
            cases hr with
            | head => exact httlRange
            | tail _ htl => exact hinv.2.2.1 r (mem_removeReg_subset htl)
          | none =>
            cases (decide (cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs) ||
                   decide (cfg.maxRegTotal ≤ st.regs.length)) with
            | true => exact hinv.2.2.1
            | false =>
              intro r hr
              cases hr with
              | head => exact httlRange
              | tail _ htl => exact hinv.2.2.1 r htl
      · dsimp only [addRegistration]
        cases (decide (cfg.maxTtl < ttl) || decide (ttl < cfg.minTtl)) with
        | true => exact hinv.2.2.2
        | false =>
          cases findRegId peer ns st.regs with
          | some oldId =>
            exact Nat.le_trans (pruneRegFromCookies_length_le oldId st.cookies) hinv.2.2.2
          | none =>
            cases (decide (cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs) ||
                   decide (cfg.maxRegTotal ≤ st.regs.length)) <;> exact hinv.2.2.2
    | unregister peer ns =>
      dsimp only [removeRegistration]
      cases findRegId peer ns st.regs with
      | none => exact hinv
      | some oldId =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p
          exact Nat.le_trans (countPeerRegs_removeReg_le p peer ns st.regs) (hinv.1 p)
        · exact Nat.le_trans (removeReg_length_le peer ns st.regs) hinv.2.1
        · intro r hr
          exact hinv.2.2.1 r (mem_removeReg_subset hr)
        · exact Nat.le_trans (pruneRegFromCookies_length_le oldId st.cookies) hinv.2.2.2
    | discover cid seen =>
      exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, s6_rendezvous_discover_cookie_cache_bounded cfg st cid seen⟩

/-- Multi-step safety theorem reusing `ConstellationCore.Protocol.inv_holds_all_reachable`. -/
theorem rendezvous_all_reachable_safe (cfg : RendezvousConfig) :
    ∀ st, Reachable (rendezvousTransSys cfg) st → RendezvousSafeInv cfg st :=
  inv_holds_all_reachable (rendezvousTransSys cfg) (RendezvousSafeInv cfg)
    (rendezvousSafeInv_preserved cfg)

end Libp2pCodeCert.Proofs
