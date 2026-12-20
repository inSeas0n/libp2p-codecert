import Libp2pCodeCert

/-!
# EmitDiffVectors — Compiled Lean 4.37.0 `>= 100,000`-Vector Differential Evaluator

Generates and evaluates **105,000** deterministic Rust-vs-Lean differential vectors across
all 9 security pillars (`L1`–`L7`, `M1`, `M2`) using identical SplitMix64 streams plus
explicit edge-case prefixes (`0`, `1`, `3599`, `3600`, `3601`, `u64::MAX - 1`, `u64::MAX`,
exact registration/cookie caps, explicit peers, unjoined topics, expired certificates).

Outputs one canonical comma-separated record per vector (`--stream <path>` for full
105,000-row verification by Rust `differential_parity.rs`) and prints a deterministic
FNV-1a 64-bit summary JSON on stdout. Pure `Init`, zero `sorry`, zero `unsafe`.
-/

open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Rendezvous
open Libp2pCodeCert.QuicCertExpiry

def splitmix64 (state : UInt64) : UInt64 × UInt64 :=
  let s := state + 0x9e3779b97f4a7c15
  let z1 := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  let z3 := z2 ^^^ (z2 >>> 31)
  (s, z3)

def fnvMix (h : UInt64) (v : UInt64) : UInt64 :=
  (h ^^^ v) * 0x00000100000001B3

def FNV_OFFSET : UInt64 := 0xcbf29ce484222325

def boolU64 (b : Bool) : UInt64 := if b then 1 else 0

def evalGossipBatch (n : Nat) (seed0 : UInt64) : (UInt64 × Array String) := Id.run do
  let mut stSeed := seed0
  let mut digest := FNV_OFFSET
  let mut lines : Array String := Array.mkEmpty n
  let maxInst : Nat := 922337203685
  let edgeBackoffs : Array Nat := #[0, 1, 59, 60, 3599, 3600, 3601, 922337203680, U64_MAX_NAT - 1, U64_MAX_NAT]
  for i in [0:n] do
    let (s1, r1) := splitmix64 stSeed
    let (s2, r2) := splitmix64 s1
    let (s3, r3) := splitmix64 s2
    stSeed := s3
    let topic : Nat := (r1 % 6).toNat
    let peer : Nat := (r1 / 6 % 8).toNat
    let isKnown : Bool := (r2 &&& 1) == 1
    let isSub : Bool := ((r2 >>> 1) &&& 1) == 1
    let isExp : Bool := ((r2 >>> 2) &&& 1) == 1
    let isOut : Bool := ((r2 >>> 3) &&& 1) == 1
    let negScore : Bool := ((r2 >>> 4) &&& 1) == 1
    let inBackoff : Bool := ((r2 >>> 5) &&& 1) == 1
    let msgValid : Bool := ((r2 >>> 6) &&& 1) == 1
    let meshLen : Nat := ((r2 >>> 8) % 16).toNat
    let meshNHigh : Nat := 12
    let rawBackoff : Nat :=
      if i < edgeBackoffs.size then edgeBackoffs[i]!
      else if (r3 &&& 7) == 0 then U64_MAX_NAT
      else if (r3 &&& 7) == 1 then maxInst - 5
      else (r3 % 10000).toNat
    let now : Nat := ((r3 >>> 16) % 2000).toNat
    let slack : Nat := ((r3 >>> 28) % 20).toNat
    let rpcCap : Nat := 500
    let ctrlIn : RpcControlCounts :=
      { ihave := (r1 % 800).toNat,
        iwant := ((r1 >>> 10) % 800).toNat,
        graft := ((r1 >>> 20) % 800).toNat,
        prune := ((r1 >>> 30) % 800).toNat,
        idontwant := ((r1 >>> 40) % 800).toNat }
    let gSt : GossipState :=
      { meshTopics := if isKnown then [topic] else [99],
        meshPeers := [],
        peerTopics := if isSub then [(peer, topic)] else [],
        explicitPeers := if isExp then [peer] else [],
        backoffs := [],
        dupCache := [],
        mcache := [] }
    let stPrune := handlePrune gSt peer topic (some rawBackoff) DEFAULT_PRUNE_BACKOFF_SECONDS now maxInst
    let grRes := handleGraftSingle gSt peer topic isOut negScore inBackoff true meshLen meshNHigh
    let expRes := handleGraftExplicit gSt peer [topic, 999]
    let clamped := clampRemoteBackoff (some rawBackoff) DEFAULT_PRUNE_BACKOFF_SECONDS
    let hbOut := heartbeatRetainChecked (if rawBackoff > maxInst - 10 then maxInst - 5 else now + clamped) slack now maxInst
    let updOut := updateBackoffChecked now rawBackoff maxInst
    let capOut := capControlCounts rpcCap ctrlIn
    let stMsg := handleReceivedMessage gSt (i + 1) topic msgValid
    let code : UInt64 :=
      stPrune.backoffs.length.toUInt64 +
      (boolU64 grRes.grafted <<< 4) +
      (boolU64 grRes.pxAllowed <<< 5) +
      (grRes.prunedTopics.length.toUInt64 <<< 6) +
      (expRes.prunedTopics.length.toUInt64 <<< 8) +
      (boolU64 hbOut.keep <<< 10) +
      (boolU64 hbOut.panicked <<< 11) +
      (boolU64 updOut.panicked <<< 12) +
      (stMsg.mcache.length.toUInt64 <<< 13) +
      (clamped.toUInt64 <<< 16) +
      ((capOut.ihave + capOut.iwant + capOut.graft + capOut.prune + capOut.idontwant).toUInt64 <<< 32)
    digest := fnvMix digest code
    lines := lines.push s!"G,{i},{code}"
  return (digest, lines)

def evalRendezvousBatch (n : Nat) (seed0 : UInt64) : (UInt64 × Array String) := Id.run do
  let mut stSeed := seed0
  let mut digest := FNV_OFFSET
  let mut lines : Array String := Array.mkEmpty n
  for i in [0:n] do
    let (s1, r1) := splitmix64 stSeed
    let (s2, r2) := splitmix64 s1
    stSeed := s2
    let maxPeer : Nat := 1 + (r1 % 4).toNat
    let maxTot : Nat := maxPeer + ((r1 >>> 4) % 5).toNat
    let maxCk : Nat := (r1 >>> 8 % 5).toNat
    let cfg : RendezvousConfig :=
      { minTtl := 7200, maxTtl := 259200, maxRegPerPeer := maxPeer, maxRegTotal := maxTot, maxCookies := maxCk }
    let initCount : Nat := ((r1 >>> 12) % (maxPeer + 1)).toNat
    let mut regs : List RegEntry := []
    for k in [0:initCount] do
      regs := { peer := 1, ns := k, regId := 100 + k, ttl := 7200 } :: regs
    let mut cookies : List CookieEntry := []
    for k in [0:maxCk] do
      cookies := { cookieId := k, seenIds := [100] } :: cookies
    let st0 : RendezvousState := { regs := regs, cookies := cookies }
    let peer : Nat := 1 + ((r2) % 2).toNat
    let ns : Nat := ((r2 >>> 4) % 6).toNat
    let ttl : Nat :=
      match ((r2 >>> 10) % 5).toNat with
      | 0 => 0
      | 1 => 7199
      | 2 => 7200
      | 3 => 259200
      | _ => 259201
    let addRes := addRegistration cfg st0 peer ns (500 + i) ttl
    let discSt := discoverInsertCookie cfg addRes.state (900 + i) [100]
    let statusCode : UInt64 :=
      match addRes.status with
      | .registered => 1
      | .invalidTtl => 2
      | .unavailable => 3
    let code : UInt64 :=
      statusCode +
      (addRes.state.regs.length.toUInt64 <<< 4) +
      ((countPeerRegs 1 addRes.state.regs).toUInt64 <<< 12) +
      (discSt.cookies.length.toUInt64 <<< 20)
    digest := fnvMix digest code
    lines := lines.push s!"R,{i},{code}"
  return (digest, lines)

def evalQuicBatch (n : Nat) (seed0 : UInt64) : (UInt64 × Array String) := Id.run do
  let mut stSeed := seed0
  let mut digest := FNV_OFFSET
  let mut lines : Array String := Array.mkEmpty n
  for i in [0:n] do
    let (s1, r1) := splitmix64 stSeed
    let (s2, r2) := splitmix64 s1
    stSeed := s2
    let notBefore : Nat := (r1 % 1000).toNat
    let notAfter : Nat := notBefore + ((r1 >>> 12) % 500).toNat
    let tFinish : Nat :=
      match ((r2) % 5).toNat with
      | 0 => if notBefore > 0 then notBefore - 1 else 0
      | 1 => notBefore
      | 2 => notAfter
      | 3 => notAfter + 1
      | _ => notAfter + 1 + ((r2 >>> 8) % 200).toNat
    let w : CertWindow :=
      { notBefore := notBefore,
        notAfter := notAfter,
        peerId := (r1 >>> 24 % 65536).toNat,
        hasIdentity := ((r2 >>> 16) &&& 7) != 0,
        downcastOk := ((r2 >>> 20) &&& 7) != 0,
        hasCert := ((r2 >>> 24) &&& 7) != 0,
        sigValid := ((r2 >>> 28) &&& 7) != 0,
        hasLibp2pExt := ((r2 >>> 32) &&& 7) != 0 }
    let out := remotePeerIdChecked w tFinish
    let code : UInt64 :=
      match out with
      | .ok pid => (1 : UInt64) + (pid.toUInt64 <<< 8)
      | .err .noCryptoIdentity => 2
      | .err .downcastFailed => 3
      | .err .noCertificate => 4
      | .err .parseOrExpired => 5
      | .panicked => 255
    digest := fnvMix digest code
    lines := lines.push s!"Q,{i},{code}"
  return (digest, lines)

def main (args : List String) : IO Unit := do
  let nGossip : Nat := 45000
  let nRend : Nat := 35000
  let nQuic : Nat := 25000
  let (dG, lG) := evalGossipBatch nGossip 0x4C69627032704701
  let (dR, lR) := evalRendezvousBatch nRend 0x4C69627032705202
  let (dQ, lQ) := evalQuicBatch nQuic 0x4C69627032705103
  match args with
  | ["--stream", outPath] =>
    let handle ← IO.FS.Handle.mk outPath IO.FS.Mode.write
    for ln in lG do handle.putStrLn ln
    for ln in lR do handle.putStrLn ln
    for ln in lQ do handle.putStrLn ln
    handle.flush
  | _ => pure ()
  let total := nGossip + nRend + nQuic
  IO.println s!"\{\"schema_version\":\"libp2p-codecert-diff-v1\",\"total_vectors\":{total},\"gossipsub_vectors\":{nGossip},\"rendezvous_vectors\":{nRend},\"quic_cert_vectors\":{nQuic},\"gossipsub_fnv64\":{dG},\"rendezvous_fnv64\":{dR},\"quic_cert_fnv64\":{dQ}}"
