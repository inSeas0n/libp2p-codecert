import Libp2pCodeCert.ConstellationCoreSingle

/-!
# Libp2pCodeCert.RendezvousSpec — Formal State Machine for `libp2p-rendezvous v0.19.0`

Faithful Pure-`Init` Lean 4.37.0 state-machine model of `libp2p/rust-libp2p` commit
`7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4` (`protocols/rendezvous/src/server.rs`,
incorporating `3f88b30977` / `8fde2dc`, `#6620` `c6b5f5c`, and `#6738` `0167864`).

Covers security invariants `S5` (`L5` `CVE-2026-35405` per-peer & total registration caps)
and `S6` (`L6` `CVE-2026-35457` bounded LRU `DISCOVER` cookie cache). Zero Mathlib,
zero `Classical.choice`.
-/

namespace Libp2pCodeCert.Rendezvous

open ConstellationCore.Protocol

/-! ### Upstream Constants (`protocols/rendezvous/src/{lib.rs,server.rs}`) -/

def MAX_REGISTRATION_PEER : Nat := 32
def MAX_REGISTRATIONS_TOTAL : Nat := 10000
def COOKIES_CACHE_SIZE : Nat := 10000
def DEFAULT_TTL : Nat := 7200
def MIN_TTL : Nat := 7200
def MAX_TTL : Nat := 259200
def MAX_NAMESPACE_LEN : Nat := 255

structure RendezvousConfig where
  minTtl : Nat
  maxTtl : Nat
  maxRegPerPeer : Nat
  maxRegTotal : Nat
  maxCookies : Nat
  deriving DecidableEq, Repr

def defaultConfig : RendezvousConfig :=
  { minTtl := MIN_TTL,
    maxTtl := MAX_TTL,
    maxRegPerPeer := MAX_REGISTRATION_PEER,
    maxRegTotal := MAX_REGISTRATIONS_TOTAL,
    maxCookies := COOKIES_CACHE_SIZE }

structure RegEntry where
  peer : Nat
  ns : Nat
  regId : Nat
  ttl : Nat
  deriving DecidableEq, Repr

structure CookieEntry where
  cookieId : Nat
  seenIds : List Nat
  deriving DecidableEq, Repr

structure RendezvousState where
  regs : List RegEntry
  cookies : List CookieEntry
  deriving DecidableEq, Repr

inductive RegisterStatus where
  | registered
  | invalidTtl
  | unavailable
  deriving DecidableEq, Repr

structure RegisterOutcome where
  status : RegisterStatus
  state : RendezvousState
  deriving DecidableEq, Repr

/-! ### Constructive Structural Helpers (`0` Axioms) -/

def hasReg (peer ns : Nat) : List RegEntry → Bool
  | [] => false
  | r :: rs => (Nat.beq r.peer peer && Nat.beq r.ns ns) || hasReg peer ns rs

def countPeerRegs (peer : Nat) : List RegEntry → Nat
  | [] => 0
  | r :: rs => (if Nat.beq r.peer peer then 1 else 0) + countPeerRegs peer rs

def removeReg (peer ns : Nat) : List RegEntry → List RegEntry
  | [] => []
  | r :: rs =>
    if Nat.beq r.peer peer && Nat.beq r.ns ns then removeReg peer ns rs
    else r :: removeReg peer ns rs

def findRegId (peer ns : Nat) : List RegEntry → Option Nat
  | [] => none
  | r :: rs =>
    if Nat.beq r.peer peer && Nat.beq r.ns ns then some r.regId
    else findRegId peer ns rs

def removeNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if Nat.beq x y then removeNat x ys else y :: removeNat x ys

/-- Models `server.rs:479-484`: prune superseded/removed `regId` from all cookies and drop empties. -/
def pruneRegFromCookies (regId : Nat) : List CookieEntry → List CookieEntry
  | [] => []
  | c :: cs =>
    let ids' := removeNat regId c.seenIds
    match ids' with
    | [] => pruneRegFromCookies regId cs
    | _ :: _ => { c with seenIds := ids' } :: pruneRegFromCookies regId cs

def removeCookie (cookieId : Nat) : List CookieEntry → List CookieEntry
  | [] => []
  | c :: cs =>
    if Nat.beq c.cookieId cookieId then removeCookie cookieId cs
    else c :: removeCookie cookieId cs

/-- Models `server.rs:414-462` (`Registrations::add`, incl. `#6738` renewal-at-limit & `#6620` cleanup). -/
def addRegistration (cfg : RendezvousConfig) (st : RendezvousState)
    (peer ns regId ttl : Nat) : RegisterOutcome :=
  if decide (cfg.maxTtl < ttl) || decide (ttl < cfg.minTtl) then
    { status := .invalidTtl, state := st }
  else
    match findRegId peer ns st.regs with
    | some oldId =>
      let regs' := { peer := peer, ns := ns, regId := regId, ttl := ttl } :: removeReg peer ns st.regs
      let cookies' := pruneRegFromCookies oldId st.cookies
      { status := .registered, state := { regs := regs', cookies := cookies' } }
    | none =>
      if decide (cfg.maxRegPerPeer ≤ countPeerRegs peer st.regs) ||
         decide (cfg.maxRegTotal ≤ st.regs.length) then
        { status := .unavailable, state := st }
      else
        let regs' := { peer := peer, ns := ns, regId := regId, ttl := ttl } :: st.regs
        { status := .registered, state := { st with regs := regs' } }

/-- Models `server.rs:464-485` (`Registrations::remove`). -/
def removeRegistration (st : RendezvousState) (peer ns : Nat) : RendezvousState :=
  match findRegId peer ns st.regs with
  | some oldId =>
    { regs := removeReg peer ns st.regs,
      cookies := pruneRegFromCookies oldId st.cookies }
  | none => st

/-- Models `server.rs:405, 538-539` (`LruCache::new(config.max_cookies)` insertion with LRU eviction). -/
def discoverInsertCookie (cfg : RendezvousConfig) (st : RendezvousState)
    (cookieId : Nat) (seenIds : List Nat) : RendezvousState :=
  let updated := { cookieId := cookieId, seenIds := seenIds } :: removeCookie cookieId st.cookies
  { st with cookies := updated.take cfg.maxCookies }

/-! ### Reachability Invariant & `ConstellationCore.Protocol.TransSys` Bridge -/

/-- Safety invariant for a Rendezvous server state under `cfg`:
    1. Every peer holds at most `cfg.maxRegPerPeer` active registrations;
    2. Total active registrations never exceed `cfg.maxRegTotal`;
    3. Every active registration has TTL strictly inside `[cfg.minTtl, cfg.maxTtl]`;
    4. Stored `DISCOVER` cookies never exceed `cfg.maxCookies`. -/
def RendezvousSafeInv (cfg : RendezvousConfig) (st : RendezvousState) : Prop :=
  (∀ p : Nat, countPeerRegs p st.regs ≤ cfg.maxRegPerPeer) ∧
  st.regs.length ≤ cfg.maxRegTotal ∧
  (∀ r, r ∈ st.regs → cfg.minTtl ≤ r.ttl ∧ r.ttl ≤ cfg.maxTtl) ∧
  st.cookies.length ≤ cfg.maxCookies

inductive RendezvousStep (cfg : RendezvousConfig) : RendezvousState → RendezvousState → Prop where
  | register (st : RendezvousState) (peer ns regId ttl : Nat) :
      RendezvousStep cfg st (addRegistration cfg st peer ns regId ttl).state
  | unregister (st : RendezvousState) (peer ns : Nat) :
      RendezvousStep cfg st (removeRegistration st peer ns)
  | discover (st : RendezvousState) (cookieId : Nat) (seenIds : List Nat) :
      RendezvousStep cfg st (discoverInsertCookie cfg st cookieId seenIds)

def rendezvousInit (st : RendezvousState) : Prop :=
  st = { regs := [], cookies := [] }

def rendezvousTransSys (cfg : RendezvousConfig) : TransSys RendezvousState :=
  { init := rendezvousInit,
    step := RendezvousStep cfg }

end Libp2pCodeCert.Rendezvous
