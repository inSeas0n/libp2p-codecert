import Libp2pCodeCert.SecuritySpec

/-!
# Libp2pCodeCert.GossipsubProofs — Machine-Checked Soundness & Reachability Proofs

Proves `S1`, `S2`, `S3`, `S4`, `S8`, `S9`, exact boundary theorems, `UInt64` checked
addition soundness (via `ConstellationCore.CryptoPrim.addNoOverflowU64_sound`), and
multi-step reachability safety (`GossipSafeInv` via
`ConstellationCore.Protocol.inv_holds_all_reachable`) in Pure-`Init` Lean 4.37.0.
Axiom ceiling: strictly `<= {propext}` (`0` `Classical.choice`, `0` `Quot.sound`).
-/

namespace Libp2pCodeCert.Proofs

open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open Libp2pCodeCert.Gossipsub
open Libp2pCodeCert.Spec

/-! ### Constructive Structural Set & Map Lemmas -/

theorem memNat_insertNatUnique_self (x : Nat) (xs : List Nat) :
    memNat x (insertNatUnique x xs) = true := by
  dsimp only [insertNatUnique]
  cases h : memNat x xs with
  | true => exact h
  | false =>
    show (Nat.beq x x || memNat x xs) = true
    rw [Nat.beq_refl x]
    rfl

theorem mem_insertNatUnique_self (x : Nat) (xs : List Nat)
    (hmem : memNat x xs = true → x ∈ xs) :
    x ∈ insertNatUnique x xs := by
  dsimp only [insertNatUnique]
  cases h : memNat x xs with
  | true => exact hmem h
  | false => exact List.Mem.head xs

theorem memNat_iff_mem (x : Nat) (xs : List Nat) : memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; exact False.elim (Bool.noConfusion h)
    · intro h; cases h
  | cons y ys ih =>
    constructor
    · intro h
      dsimp only [memNat] at h
      cases hb : Nat.beq x y with
      | true =>
        rw [Nat.eq_of_beq_eq_true hb]
        exact List.Mem.head ys
      | false =>
        rw [hb] at h
        exact List.Mem.tail y (ih.mp h)
    · intro h
      cases h with
      | head =>
        dsimp only [memNat]
        rw [Nat.beq_refl x]
        rfl
      | tail _ htl =>
        dsimp only [memNat]
        rw [ih.mpr htl]
        cases Nat.beq x y <;> rfl

theorem mem_insertNatUnique_of_mem {a x : Nat} {xs : List Nat} (h : a ∈ xs) :
    a ∈ insertNatUnique x xs := by
  dsimp only [insertNatUnique]
  cases memNat x xs with
  | true => exact h
  | false => exact List.Mem.tail x h

theorem mem_of_mem_insertNatUnique {a x : Nat} {xs : List Nat} (h : a ∈ insertNatUnique x xs) :
    a = x ∨ a ∈ xs := by
  dsimp only [insertNatUnique] at h
  cases hm : memNat x xs with
  | true =>
    rw [hm] at h
    exact Or.inr h
  | false =>
    rw [hm] at h
    cases h with
    | head => exact Or.inl rfl
    | tail _ htl => exact Or.inr htl

theorem mem_filterKnownTopics_of_mem (meshTopics : List Nat) (topics : List Nat) (t : Nat)
    (ht : t ∈ topics) (hknown : memNat t meshTopics = true) :
    t ∈ filterKnownTopics meshTopics topics := by
  induction topics with
  | nil => cases ht
  | cons hd tl ih =>
    dsimp only [filterKnownTopics]
    cases ht with
    | head =>
      rw [hknown]
      exact mem_insertNatUnique_self t _ (memNat_iff_mem t _).mp
    | tail _ htl =>
      have hrec := ih htl
      cases memNat hd meshTopics with
      | true => exact mem_insertNatUnique_of_mem hrec
      | false => exact hrec

theorem mem_filterKnownTopics_known (meshTopics : List Nat) (topics : List Nat) (t : Nat)
    (ht : t ∈ filterKnownTopics meshTopics topics) :
    memNat t meshTopics = true := by
  induction topics with
  | nil => cases ht
  | cons hd tl ih =>
    dsimp only [filterKnownTopics] at ht
    cases hk : memNat hd meshTopics with
    | true =>
      rw [hk] at ht
      cases mem_of_mem_insertNatUnique ht with
      | inl heq => rw [heq]; exact hk
      | inr htl => exact ih htl
    | false =>
      rw [hk] at ht
      exact ih ht

theorem mem_removePair_subset {a b : Nat} {xs : List (Nat × Nat)} {p : Nat × Nat}
    (hp : p ∈ removePair a b xs) : p ∈ xs := by
  induction xs with
  | nil => cases hp
  | cons hd tl ih =>
    cases hd with
    | mk x y =>
      dsimp only [removePair] at hp
      cases hcond : (Nat.beq a x && Nat.beq b y) with
      | true =>
        rw [hcond] at hp
        exact List.Mem.tail (x, y) (ih hp)
      | false =>
        rw [hcond] at hp
        cases hp with
        | head => exact List.Mem.head tl
        | tail _ htl => exact List.Mem.tail (x, y) (ih htl)

theorem mem_insertPairUnique_cases {a b : Nat} {xs : List (Nat × Nat)} {p : Nat × Nat}
    (hp : p ∈ insertPairUnique a b xs) : p = (a, b) ∨ p ∈ xs := by
  dsimp only [insertPairUnique] at hp
  cases hm : memPair a b xs with
  | true =>
    rw [hm] at hp
    exact Or.inr hp
  | false =>
    rw [hm] at hp
    cases hp with
    | head => exact Or.inl rfl
    | tail _ htl => exact Or.inr htl

theorem mem_upsertBackoff_topic {topic peer exp : Nat} {bs : List BackoffEntry}
    {e : BackoffEntry} (he : e ∈ upsertBackoff topic peer exp bs) :
    e.topic = topic ∨ e ∈ bs := by
  induction bs with
  | nil =>
    dsimp only [upsertBackoff] at he
    cases he with
    | head => exact Or.inl rfl
    | tail _ hnil => cases hnil
  | cons hd tl ih =>
    dsimp only [upsertBackoff] at he
    cases hcond : (Nat.beq hd.topic topic && Nat.beq hd.peer peer) with
    | true =>
      rw [hcond] at he
      cases he with
      | head =>
        cases ht : Nat.beq hd.topic topic with
        | true => exact Or.inl (Nat.eq_of_beq_eq_true ht)
        | false =>
          rw [ht] at hcond
          exact False.elim (Bool.noConfusion hcond)
      | tail _ htl => exact Or.inr (List.Mem.tail hd htl)
    | false =>
      rw [hcond] at he
      cases he with
      | head => exact Or.inr (List.Mem.head tl)
      | tail _ htl =>
        cases ih htl with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr (List.Mem.tail hd hmem)

/-! ### `S1` (`L1`, `GHSA-vrx6-jcp8-vm7m`): Unknown-Topic `PRUNE` Guard -/

theorem s1_prune_unknown_topic_no_backoff_growth :
    S1_PruneUnknownTopicNoBackoffGrowth handlePrune := by
  intro st peer topic rawBackoff defB now maxI hunknown
  dsimp only [handlePrune]
  rw [hunknown]
  rfl

theorem handlePrune_unknown_topic_state_unchanged
    (st : GossipState) (peer topic : Nat) (rawBackoff : Option Nat)
    (defB now maxI : Nat) (hunknown : memNat topic st.meshTopics = false) :
    handlePrune st peer topic rawBackoff defB now maxI = st := by
  dsimp only [handlePrune]
  rw [hunknown]
  rfl

theorem handlePrune_preserves_meshTopics
    (st : GossipState) (peer topic : Nat) (rawBackoff : Option Nat)
    (defB now maxI : Nat) :
    (handlePrune st peer topic rawBackoff defB now maxI).meshTopics = st.meshTopics := by
  dsimp only [handlePrune]
  cases memNat topic st.meshTopics with
  | false => rfl
  | true =>
    cases checkedInstantAdd now (clampRemoteBackoff rawBackoff defB) maxI <;> rfl

theorem handlePrune_preserves_peerTopics
    (st : GossipState) (peer topic : Nat) (rawBackoff : Option Nat)
    (defB now maxI : Nat) :
    (handlePrune st peer topic rawBackoff defB now maxI).peerTopics = st.peerTopics := by
  dsimp only [handlePrune]
  cases memNat topic st.meshTopics with
  | false => rfl
  | true =>
    cases checkedInstantAdd now (clampRemoteBackoff rawBackoff defB) maxI <;> rfl

/-! ### `S2` (`L2`, `CVE-2026-95859`): Unsubscribed `GRAFT` Guard -/

theorem s2_graft_unsubscribed_no_topic_or_mesh_insert :
    S2_GraftUnsubscribedNoTopicOrMeshInsert handleGraftSingle := by
  intro st peer topic out neg inB doPx mLen mHi hunsub
  dsimp only [handleGraftSingle, handleGraftExplicit]
  cases memNat peer st.explicitPeers with
  | true => exact ⟨rfl, rfl⟩
  | false =>
    cases memNat topic st.meshTopics with
    | false => exact ⟨rfl, rfl⟩
    | true =>
      cases memPair topic peer st.meshPeers with
      | true => exact ⟨rfl, rfl⟩
      | false =>
        cases inB with
        | true => exact ⟨rfl, rfl⟩
        | false =>
          cases neg with
          | true => exact ⟨rfl, rfl⟩
          | false =>
            rw [hunsub]
            exact ⟨rfl, rfl⟩

theorem handleGraftSingle_never_mutates_peerTopics
    (st : GossipState) (peer topic : Nat)
    (out neg inB doPx : Bool) (mLen mHi : Nat) :
    (handleGraftSingle st peer topic out neg inB doPx mLen mHi).state.peerTopics = st.peerTopics := by
  dsimp only [handleGraftSingle, handleGraftExplicit]
  cases memNat peer st.explicitPeers with
  | true => rfl
  | false =>
    cases memNat topic st.meshTopics with
    | false => rfl
    | true =>
      cases memPair topic peer st.meshPeers with
      | true => rfl
      | false =>
        cases inB with
        | true => rfl
        | false =>
          cases neg with
          | true => rfl
          | false =>
            cases memPair peer topic st.peerTopics with
            | false => rfl
            | true =>
              cases (decide (mHi ≤ mLen) && !out) <;> rfl

theorem handleGraftSingle_unsubscribed_disables_px
    (st : GossipState) (peer topic : Nat)
    (out : Bool) (mLen mHi : Nat)
    (hnotExp : memNat peer st.explicitPeers = false)
    (hknown : memNat topic st.meshTopics = true)
    (hnotMesh : memPair topic peer st.meshPeers = false)
    (hunsub : memPair peer topic st.peerTopics = false) :
    (handleGraftSingle st peer topic out false false true mLen mHi).pxAllowed = false ∧
    (handleGraftSingle st peer topic out false false true mLen mHi).prunedTopics = [] := by
  dsimp only [handleGraftSingle]
  rw [hnotExp, hknown, hnotMesh, hunsub]
  exact ⟨rfl, rfl⟩

/-! ### `S3` & `S4` (`L3` `CVE-2026-34219`, `L4` `CVE-2026-33040`): Backoff Clamping & Checked `Instant` -/

theorem s3_heartbeat_backoff_no_instant_overflow :
    S3_HeartbeatBackoffNoInstantOverflow heartbeatRetainChecked := by
  intro expiry slack now maxI
  dsimp only [heartbeatRetainChecked]
  cases checkedInstantAdd expiry slack maxI <;> rfl

theorem heartbeatRetainChecked_drops_on_overflow
    (expiry slack now maxI : Nat) (hovf : maxI < expiry + slack) :
    heartbeatRetainChecked expiry slack now maxI = { value := none, keep := false, panicked := false } := by
  dsimp only [heartbeatRetainChecked, checkedInstantAdd]
  have hfalse : decide (expiry + slack ≤ maxI) = false :=
    decide_eq_false (Nat.not_le_of_gt hovf)
  rw [hfalse]
  rfl

theorem clampRemoteBackoff_le_max (raw defB : Nat) :
    clampRemoteBackoff (some raw) defB ≤ MAX_REMOTE_PRUNE_BACKOFF_SECONDS :=
  Nat.min_le_right raw MAX_REMOTE_PRUNE_BACKOFF_SECONDS

theorem clampRemoteBackoff_le_raw (raw defB : Nat) :
    clampRemoteBackoff (some raw) defB ≤ raw :=
  Nat.min_le_left raw MAX_REMOTE_PRUNE_BACKOFF_SECONDS

theorem clampRemoteBackoff_u64_max (defB : Nat) :
    clampRemoteBackoff (some U64_MAX_NAT) defB = MAX_REMOTE_PRUNE_BACKOFF_SECONDS := rfl

theorem updateBackoffChecked_never_panics (now dur maxI : Nat) :
    (updateBackoffChecked now dur maxI).panicked = false := by
  dsimp only [updateBackoffChecked]
  cases checkedInstantAdd now dur maxI <;> rfl

theorem s4_prune_backoff_duration_bounded_no_panic :
    S4_PruneBackoffDurationBoundedNoPanic clampRemoteBackoff updateBackoffChecked :=
  ⟨clampRemoteBackoff_le_max, updateBackoffChecked_never_panics⟩

theorem remotePruneBackoffChecked_never_panics
    (now : Nat) (raw : Option Nat) (defB maxI : Nat) :
    (remotePruneBackoffChecked now raw defB maxI).panicked = false :=
  updateBackoffChecked_never_panics now (clampRemoteBackoff raw defB) maxI

theorem remotePruneBackoffChecked_bounded_expiry
    (now raw defB maxI exp : Nat)
    (h : (remotePruneBackoffChecked now (some raw) defB maxI).value = some exp) :
    exp ≤ now + MAX_REMOTE_PRUNE_BACKOFF_SECONDS ∧ exp ≤ maxI := by
  dsimp only [remotePruneBackoffChecked, updateBackoffChecked, checkedInstantAdd] at h
  cases hcond : decide (now + clampRemoteBackoff (some raw) defB ≤ maxI) with
  | false =>
    rw [hcond] at h
    cases h
  | true =>
    rw [hcond] at h
    have heq : now + clampRemoteBackoff (some raw) defB = exp := Option.some.inj h
    have hleMax : now + clampRemoteBackoff (some raw) defB ≤ maxI := of_decide_eq_true hcond
    rw [← heq]
    exact ⟨Nat.add_le_add_left (clampRemoteBackoff_le_max raw defB) now, hleMax⟩

theorem graftFloodExtraPenaltyChecked_never_panics
    (backoffExpiry now pruneBackoff graftFloodThreshold : Nat) :
    (graftFloodExtraPenaltyChecked backoffExpiry now pruneBackoff graftFloodThreshold).2 = false := by
  dsimp only [graftFloodExtraPenaltyChecked]
  cases decide (graftFloodThreshold ≤ pruneBackoff) <;> rfl

/-- `ConstellationCoreSingle.lean` reuse: checked `UInt64` addition preserves exact `Nat` sum. -/
theorem checkedAddU64_exact (a b res : UInt64) (h : checkedAddU64 a b = some res) :
    res.toNat = a.toNat + b.toNat ∧ res.toNat < POW64 := by
  dsimp only [checkedAddU64] at h
  cases hok : addNoOverflowU64 a b with
  | false =>
    rw [hok] at h
    cases h
  | true =>
    rw [hok] at h
    have heq : a + b = res := Option.some.inj h
    rw [← heq]
    have hsum : (a + b).toNat = a.toNat + b.toNat := addNoOverflowU64_sound a b hok
    have hlt : a.toNat + b.toNat < POW64 := of_decide_eq_true hok
    rw [hsum]
    exact ⟨rfl, hlt⟩

/-! ### `S8` (`M1`, `#6840`): Explicit-Peer `GRAFT -> PRUNE` Rejection -/

theorem s8_explicit_peer_graft_rejected_with_prune_no_px :
    S8_ExplicitPeerGraftRejectedWithPruneNoPx handleGraftExplicit := by
  intro st peer topics
  dsimp only [handleGraftExplicit]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro t ht hknown
    exact mem_filterKnownTopics_of_mem st.meshTopics topics t ht hknown
  · intro t ht
    exact mem_filterKnownTopics_known st.meshTopics topics t ht

theorem handleGraftSingle_explicit_peer_never_grafts
    (st : GossipState) (peer topic : Nat)
    (out neg inB doPx : Bool) (mLen mHi : Nat)
    (hexp : memNat peer st.explicitPeers = true) :
    let res := handleGraftSingle st peer topic out neg inB doPx mLen mHi
    res.state = st ∧ res.pxAllowed = false ∧ res.grafted = false := by
  dsimp only [handleGraftSingle, handleGraftExplicit]
  rw [hexp]
  exact ⟨rfl, rfl, rfl⟩

theorem handleGraftSingle_explicit_peer_prunes_known_topic
    (st : GossipState) (peer topic : Nat)
    (out neg inB doPx : Bool) (mLen mHi : Nat)
    (hexp : memNat peer st.explicitPeers = true)
    (hknown : memNat topic st.meshTopics = true) :
    (handleGraftSingle st peer topic out neg inB doPx mLen mHi).prunedTopics = [topic] := by
  dsimp only [handleGraftSingle, handleGraftExplicit, filterKnownTopics]
  rw [hexp, hknown]
  rfl

theorem handleGraftSingle_explicit_peer_ignores_unknown_topic
    (st : GossipState) (peer topic : Nat)
    (out neg inB doPx : Bool) (mLen mHi : Nat)
    (hexp : memNat peer st.explicitPeers = true)
    (hunk : memNat topic st.meshTopics = false) :
    (handleGraftSingle st peer topic out neg inB doPx mLen mHi).prunedTopics = [] := by
  dsimp only [handleGraftSingle, handleGraftExplicit, filterKnownTopics]
  rw [hexp, hunk]
  rfl

/-! ### `S9` (`M2`, `#6765` + `#6711`): Per-Type RPC Control Caps & Unsubscribed Cache Guard -/

theorem capControlCounts_bounded (cap : Nat) (c : RpcControlCounts) :
    let r := capControlCounts cap c
    r.ihave ≤ cap ∧ r.iwant ≤ cap ∧ r.graft ≤ cap ∧ r.prune ≤ cap ∧ r.idontwant ≤ cap := by
  dsimp only [capControlCounts]
  exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, Nat.min_le_right _ _,
         Nat.min_le_right _ _, Nat.min_le_right _ _⟩

theorem capControlCounts_total_bounded (cap : Nat) (c : RpcControlCounts) :
    let r := capControlCounts cap c
    r.ihave + r.iwant + r.graft + r.prune + r.idontwant ≤ 5 * cap := by
  have hb := capControlCounts_bounded cap c
  have h12 : (capControlCounts cap c).ihave + (capControlCounts cap c).iwant ≤ cap + cap :=
    Nat.add_le_add hb.1 hb.2.1
  have h123 : (capControlCounts cap c).ihave + (capControlCounts cap c).iwant +
      (capControlCounts cap c).graft ≤ cap + cap + cap :=
    Nat.add_le_add h12 hb.2.2.1
  have h1234 : (capControlCounts cap c).ihave + (capControlCounts cap c).iwant +
      (capControlCounts cap c).graft + (capControlCounts cap c).prune ≤ cap + cap + cap + cap :=
    Nat.add_le_add h123 hb.2.2.2.1
  have h12345 : (capControlCounts cap c).ihave + (capControlCounts cap c).iwant +
      (capControlCounts cap c).graft + (capControlCounts cap c).prune +
      (capControlCounts cap c).idontwant ≤ cap + cap + cap + cap + cap :=
    Nat.add_le_add h1234 hb.2.2.2.2
  have h5 : cap + cap + cap + cap + cap = 5 * cap := by
    rw [Nat.succ_mul 4 cap, Nat.succ_mul 3 cap, Nat.succ_mul 2 cap,
        Nat.succ_mul 1 cap, Nat.one_mul]
  rw [← h5]
  exact h12345

theorem handleReceivedMessage_unsubscribed_uncached
    (st : GossipState) (mid topic : Nat) (valid : Bool)
    (hunsub : memNat topic st.meshTopics = false) :
    (handleReceivedMessage st mid topic valid).mcache = st.mcache ∧
    (handleReceivedMessage st mid topic valid).dupCache = st.dupCache := by
  dsimp only [handleReceivedMessage]
  rw [hunsub]
  cases valid <;> exact ⟨rfl, rfl⟩

theorem handleReceivedMessage_invalid_uncached
    (st : GossipState) (mid topic : Nat) :
    handleReceivedMessage st mid topic false = st := rfl

theorem s9_rpc_control_cap_and_unsubscribed_no_cache :
    S9_RpcControlCapAndUnsubscribedNoCache capControlCounts handleReceivedMessage :=
  ⟨capControlCounts_bounded, handleReceivedMessage_unsubscribed_uncached⟩

/-! ### Multi-Step Reachability Safety via `ConstellationCore.Protocol.inv_holds_all_reachable` -/

theorem gossipSafeInv_preserved (meshTopics explicitPeers : List Nat) :
    InvPreserved (gossipTransSys meshTopics explicitPeers) GossipSafeInv := by
  constructor
  · intro st hinit
    rw [hinit]
    refine ⟨?_, ?_, ?_⟩
    · intro e he; cases he
    · intro mp hmp; cases hmp
    · intro mc hmc; cases hmc
  · intro st st' hinv hstep
    cases hstep with
    | prune peer topic rawBackoff defB now maxI =>
      dsimp only [handlePrune]
      cases hknown : memNat topic st.meshTopics with
      | false => exact hinv
      | true =>
        cases checkedInstantAdd now (clampRemoteBackoff rawBackoff defB) maxI with
        | none =>
          refine ⟨hinv.1, ?_, hinv.2.2⟩
          intro mp hmp
          exact hinv.2.1 mp (mem_removePair_subset hmp)
        | some exp =>
          refine ⟨?_, ?_, hinv.2.2⟩
          · intro e he
            cases mem_upsertBackoff_topic he with
            | inl heq => rw [heq]; exact hknown
            | inr hmem => exact hinv.1 e hmem
          · intro mp hmp
            exact hinv.2.1 mp (mem_removePair_subset hmp)
    | graft peer topic out neg inB doPx mLen mHi =>
      dsimp only [handleGraftSingle, handleGraftExplicit]
      cases hexp : memNat peer st.explicitPeers with
      | true => exact hinv
      | false =>
        cases hknown : memNat topic st.meshTopics with
        | false => exact hinv
        | true =>
          cases memPair topic peer st.meshPeers with
          | true => exact hinv
          | false =>
            cases inB with
            | true => exact hinv
            | false =>
              cases neg with
              | true => exact hinv
              | false =>
                cases memPair peer topic st.peerTopics with
                | false => exact hinv
                | true =>
                  cases (decide (mHi ≤ mLen) && !out) with
                  | true => exact hinv
                  | false =>
                    refine ⟨hinv.1, ?_, hinv.2.2⟩
                    intro mp hmp
                    cases mem_insertPairUnique_cases hmp with
                    | inl heq => rw [heq]; exact ⟨hknown, hexp⟩
                    | inr hmem => exact hinv.2.1 mp hmem
    | recvMsg mid topic valid =>
      dsimp only [handleReceivedMessage]
      cases valid with
      | false => exact hinv
      | true =>
        cases hknown : memNat topic st.meshTopics with
        | false => exact hinv
        | true =>
          cases memNat mid st.dupCache with
          | true => exact hinv
          | false =>
            refine ⟨hinv.1, hinv.2.1, ?_⟩
            intro mc hmc
            cases hmc with
            | head => exact hknown
            | tail _ htl => exact hinv.2.2 mc htl

/-- Multi-step safety theorem reusing `ConstellationCore.Protocol.inv_holds_all_reachable`. -/
theorem gossip_all_reachable_safe (meshTopics explicitPeers : List Nat) :
    ∀ st, Reachable (gossipTransSys meshTopics explicitPeers) st → GossipSafeInv st :=
  inv_holds_all_reachable (gossipTransSys meshTopics explicitPeers) GossipSafeInv
    (gossipSafeInv_preserved meshTopics explicitPeers)

/-- Certificate combinator bridge reusing `ConstellationCore.CertComb.checkAll_sound`. -/
theorem gossip_backoff_batch_cert_sound (batch : List (Nat × Nat)) (cap : Nat)
    (h : checkAll (fun pr => decide (clampRemoteBackoff (some pr.1) pr.2 ≤ cap)) batch = true) :
    ∀ pr, pr ∈ batch → clampRemoteBackoff (some pr.1) pr.2 ≤ cap := by
  intro pr hmem
  exact of_decide_eq_true (checkAll_sound _ batch h pr hmem)

end Libp2pCodeCert.Proofs
