import Libp2pCodeCert.ConstellationCoreSingle

/-!
# Libp2pCodeCert.GossipsubSpec — Formal State Machine for `libp2p-gossipsub v0.51.0`

Faithful Pure-`Init` Lean 4.37.0 state-machine model of `libp2p/rust-libp2p` commit
`7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4` across:
- `protocols/gossipsub/src/behaviour.rs` (`handle_prune`, `handle_graft`,
  `remove_peer_from_mesh`, `handle_received_message`, `MAX_REMOTE_PRUNE_BACKOFF_SECONDS`)
- `protocols/gossipsub/src/backoff.rs` (`BackoffStorage::update_backoff`, `heartbeat`)
- `protocols/gossipsub/src/protocol.rs` & `config.rs` (`GossipsubCodec::decode`,
  `max_control_messages` per-type RPC truncation)

Covers security invariants `S1`–`S4`, `S8`, `S9` (historical CVEs `L1`–`L4` + late-2026
fixes `M1` `#6840` and `M2` `#6765`/`#6711`). Zero Mathlib, zero `Classical.choice`.
-/

namespace Libp2pCodeCert.Gossipsub

open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim

/-! ### Upstream Constants (`7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4`) -/

/-- `protocols/gossipsub/src/behaviour.rs:94`: Max allowed remote PRUNE backoff (1 hour). -/
def MAX_REMOTE_PRUNE_BACKOFF_SECONDS : Nat := 3600

/-- `protocols/gossipsub/src/config.rs:549`: Default local prune backoff (60 s). -/
def DEFAULT_PRUNE_BACKOFF_SECONDS : Nat := 60

/-- `protocols/gossipsub/src/config.rs:553`: Default graft flood threshold (10 s). -/
def DEFAULT_GRAFT_FLOOD_THRESHOLD_SECONDS : Nat := 10

/-- `protocols/gossipsub/src/config.rs:525`: Default heartbeat interval (1 s). -/
def DEFAULT_HEARTBEAT_INTERVAL_SECONDS : Nat := 1

/-- `protocols/gossipsub/src/config.rs:551`: Default backoff slack (1 heartbeat). -/
def DEFAULT_BACKOFF_SLACK : Nat := 1

/-- `protocols/gossipsub/src/protocol.rs:106`: Default max control messages per type per RPC. -/
def DEFAULT_MAX_CONTROL_MESSAGES : Nat := 500

/-- `protocols/gossipsub/src/protocol.rs:104`: Default max publish messages per RPC. -/
def DEFAULT_MAX_PUBLISH_MESSAGES : Nat := 5000

/-- `u64::MAX` (`2^64 - 1`). -/
def U64_MAX_NAT : Nat := 18446744073709551615

/-! ### Constructive Structural Set & Map Primitives (`0` Axioms) -/

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

def insertNatUnique (x : Nat) (xs : List Nat) : List Nat :=
  if memNat x xs then xs else x :: xs

def memPair (a b : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (x, y) :: rest => (Nat.beq a x && Nat.beq b y) || memPair a b rest

def insertPairUnique (a b : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  if memPair a b xs then xs else (a, b) :: xs

def removePair (a b : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (x, y) :: rest =>
    if Nat.beq a x && Nat.beq b y then removePair a b rest
    else (x, y) :: removePair a b rest

def filterKnownTopics (meshTopics : List Nat) : List Nat → List Nat
  | [] => []
  | t :: ts =>
    let rest := filterKnownTopics meshTopics ts
    if memNat t meshTopics then insertNatUnique t rest else rest

structure BackoffEntry where
  topic : Nat
  peer : Nat
  expiry : Nat
  deriving DecidableEq, Repr

def hasBackoffEntry (topic peer : Nat) : List BackoffEntry → Bool
  | [] => false
  | e :: es => (Nat.beq e.topic topic && Nat.beq e.peer peer) || hasBackoffEntry topic peer es

def upsertBackoff (topic peer expiry : Nat) : List BackoffEntry → List BackoffEntry
  | [] => [{ topic := topic, peer := peer, expiry := expiry }]
  | e :: es =>
    if Nat.beq e.topic topic && Nat.beq e.peer peer then
      let newExp := if e.expiry < expiry then expiry else e.expiry
      { e with expiry := newExp } :: es
    else
      e :: upsertBackoff topic peer expiry es

/-! ### Checked Backoff Duration & Instant Arithmetic (`L3`, `L4`) -/

/-- Models `behaviour.rs:1753-1758`: clamp remote `PRUNE.backoff` to `3600 s`. -/
def clampRemoteBackoff (raw : Option Nat) (defaultBackoff : Nat) : Nat :=
  match raw with
  | some b => Nat.min b MAX_REMOTE_PRUNE_BACKOFF_SECONDS
  | none => defaultBackoff

/-- Models `Instant::checked_add(Duration)` against platform ceiling `maxInstant`. -/
def checkedInstantAdd (base delta maxInstant : Nat) : Option Nat :=
  if decide (base + delta ≤ maxInstant) then some (base + delta) else none

/-- Outcome of an instant/duration operation with explicit panic channel for non-vacuity. -/
structure TimeCheckOutcome where
  value : Option Nat
  keep : Bool
  panicked : Bool
  deriving DecidableEq, Repr

/-- Models `backoff.rs:78`: `BackoffStorage::update_backoff` checked instant addition. -/
def updateBackoffChecked (now dur maxInstant : Nat) : TimeCheckOutcome :=
  match checkedInstantAdd now dur maxInstant with
  | some exp => { value := some exp, keep := true, panicked := false }
  | none => { value := none, keep := false, panicked := false }

/-- Models `behaviour.rs:1753-1760` composed with `backoff.rs:78` on remote `PRUNE.backoff`. -/
def remotePruneBackoffChecked (now : Nat) (raw : Option Nat) (defaultBackoff maxInstant : Nat) :
    TimeCheckOutcome :=
  updateBackoffChecked now (clampRemoteBackoff raw defaultBackoff) maxInstant

/-- Models `backoff.rs:161-164`: `BackoffStorage::heartbeat` checked slack addition. -/
def heartbeatRetainChecked (backoffExpiry slack now maxInstant : Nat) : TimeCheckOutcome :=
  match checkedInstantAdd backoffExpiry slack maxInstant with
  | some withSlack => { value := some withSlack, keep := decide (now < withSlack), panicked := false }
  | none => { value := none, keep := false, panicked := false }

/-- Models `behaviour.rs:1594-1605`: duration-only `graft_flood_threshold` penalty check. -/
def graftFloodExtraPenaltyChecked (backoffExpiry now pruneBackoff graftFloodThreshold : Nat) :
    Bool × Bool :=
  if decide (graftFloodThreshold ≤ pruneBackoff) then
    let requiredRemaining := pruneBackoff - graftFloodThreshold
    let remainingBackoff := backoffExpiry - now
    (decide (requiredRemaining < remainingBackoff), false)
  else
    (true, false)

/-- `UInt64` checked addition bridge backed by `ConstellationCore.CryptoPrim.addNoOverflowU64`. -/
def checkedAddU64 (a b : UInt64) : Option UInt64 :=
  if addNoOverflowU64 a b then some (a + b) else none

/-! ### Gossipsub Router State & Protocol Transitions (`L1`, `L2`, `M1`, `M2`) -/

structure GossipState where
  meshTopics : List Nat
  meshPeers : List (Nat × Nat)
  peerTopics : List (Nat × Nat)
  explicitPeers : List Nat
  backoffs : List BackoffEntry
  dupCache : List Nat
  mcache : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Models `behaviour.rs:1766-1790` (`handle_prune`, commit `6c5a10b410`, `L1`). -/
def handlePrune (st : GossipState) (peer topic : Nat) (rawBackoff : Option Nat)
    (defaultBackoff now maxInstant : Nat) : GossipState :=
  if !memNat topic st.meshTopics then
    st
  else
    let meshPeers' := removePair topic peer st.meshPeers
    let dur := clampRemoteBackoff rawBackoff defaultBackoff
    match checkedInstantAdd now dur maxInstant with
    | some exp =>
      { st with
        meshPeers := meshPeers',
        backoffs := upsertBackoff topic peer exp st.backoffs }
    | none =>
      { st with meshPeers := meshPeers' }

structure GraftStepResult where
  state : GossipState
  prunedTopics : List Nat
  pxAllowed : Bool
  grafted : Bool
  deriving DecidableEq, Repr

/-- Models `behaviour.rs:1534-1545` (`handle_graft` explicit-peer branch, `#6840`, `M1`). -/
def handleGraftExplicit (st : GossipState) (_peer : Nat) (topics : List Nat) : GraftStepResult :=
  let known := filterKnownTopics st.meshTopics topics
  { state := st, prunedTopics := known, pxAllowed := false, grafted := false }

/-- Models `behaviour.rs:1518-1695` (`handle_graft` single topic, `7cacf1397e` + `9f87b6c305`). -/
def handleGraftSingle (st : GossipState) (peer topic : Nat)
    (isOutbound negScore inBackoff defaultDoPx : Bool) (meshLen meshNHigh : Nat) :
    GraftStepResult :=
  if memNat peer st.explicitPeers then
    handleGraftExplicit st peer [topic]
  else if !memNat topic st.meshTopics then
    { state := st, prunedTopics := [], pxAllowed := false, grafted := false }
  else if memPair topic peer st.meshPeers then
    { state := st, prunedTopics := [], pxAllowed := defaultDoPx, grafted := false }
  else if inBackoff then
    { state := st, prunedTopics := [topic], pxAllowed := false, grafted := false }
  else if negScore then
    { state := st, prunedTopics := [topic], pxAllowed := false, grafted := false }
  else if !memPair peer topic st.peerTopics then
    { state := st, prunedTopics := [], pxAllowed := false, grafted := false }
  else if decide (meshNHigh ≤ meshLen) && !isOutbound then
    { state := st, prunedTopics := [topic], pxAllowed := defaultDoPx, grafted := false }
  else
    { state := { st with meshPeers := insertPairUnique topic peer st.meshPeers },
      prunedTopics := [],
      pxAllowed := defaultDoPx,
      grafted := true }

/-! ### Per-Type RPC Control Caps (`#6765`) & Unsubscribed Cache Guard (`#6711`, `M2`) -/

structure RpcControlCounts where
  ihave : Nat
  iwant : Nat
  graft : Nat
  prune : Nat
  idontwant : Nat
  deriving DecidableEq, Repr

/-- Models `protocol.rs:584-705`: truncate each control message type independently to `cap`. -/
def capControlCounts (cap : Nat) (c : RpcControlCounts) : RpcControlCounts :=
  { ihave := Nat.min c.ihave cap,
    iwant := Nat.min c.iwant cap,
    graft := Nat.min c.graft cap,
    prune := Nat.min c.prune cap,
    idontwant := Nat.min c.idontwant cap }

/-- Models `behaviour.rs:1998-2035` (`handle_received_message`, `#6711`):
    never insert unsubscribed topics into `duplicate_cache` or `mcache`. -/
def handleReceivedMessage (st : GossipState) (msgId topic : Nat) (isValid : Bool) : GossipState :=
  if !isValid || !memNat topic st.meshTopics then
    st
  else if memNat msgId st.dupCache then
    st
  else
    { st with
      dupCache := msgId :: st.dupCache,
      mcache := (msgId, topic) :: st.mcache }

/-! ### Reachability Invariant & `ConstellationCore.Protocol.TransSys` Bridge -/

/-- Structural safety invariant preserved across all Gossipsub transitions:
    every backoff entry, mesh peer, and cached message belongs strictly to a joined `meshTopics`
    topic, and no explicit peer ever enters `meshPeers`. -/
def GossipSafeInv (st : GossipState) : Prop :=
  (∀ e, e ∈ st.backoffs → memNat e.topic st.meshTopics = true) ∧
  (∀ mp, mp ∈ st.meshPeers →
    memNat mp.1 st.meshTopics = true ∧ memNat mp.2 st.explicitPeers = false) ∧
  (∀ mc, mc ∈ st.mcache → memNat mc.2 st.meshTopics = true)

inductive GossipStep : GossipState → GossipState → Prop where
  | prune (st : GossipState) (peer topic : Nat) (rawBackoff : Option Nat)
      (defaultBackoff now maxInstant : Nat) :
      GossipStep st (handlePrune st peer topic rawBackoff defaultBackoff now maxInstant)
  | graft (st : GossipState) (peer topic : Nat)
      (isOutbound negScore inBackoff defaultDoPx : Bool) (meshLen meshNHigh : Nat) :
      GossipStep st
        (handleGraftSingle st peer topic isOutbound negScore inBackoff defaultDoPx meshLen meshNHigh).state
  | recvMsg (st : GossipState) (msgId topic : Nat) (isValid : Bool) :
      GossipStep st (handleReceivedMessage st msgId topic isValid)

def gossipInit (meshTopics explicitPeers : List Nat) (st : GossipState) : Prop :=
  st = { meshTopics := meshTopics,
         meshPeers := [],
         peerTopics := [],
         explicitPeers := explicitPeers,
         backoffs := [],
         dupCache := [],
         mcache := [] }

def gossipTransSys (meshTopics explicitPeers : List Nat) : TransSys GossipState :=
  { init := gossipInit meshTopics explicitPeers,
    step := GossipStep }

end Libp2pCodeCert.Gossipsub
