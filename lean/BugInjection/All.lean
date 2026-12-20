import BugInjection.L1
import BugInjection.L2
import BugInjection.L3
import BugInjection.L4
import BugInjection.L5
import BugInjection.L6
import BugInjection.L7
import BugInjection.M1
import BugInjection.M2

/-!
# BugInjection.All — Unified 9/9 Machine-Checked Disproof Bundle (`L1`–`L7`, `M1`–`M2`)

Re-exported by root `Libp2pCodeCert.lean` so Palomar `leanexport` resolves all 9 real-code
refutation theorems plus combined historical/hardening bundles in one pass.
-/

namespace BugInjection.All

open Libp2pCodeCert.Spec

/-- Combined refutation of all 7 real 2026 HIGH-severity `rust-libp2p` GHSAs (`L1`–`L7`). -/
theorem all_ghsa_disproofs :
    ¬ S1_PruneUnknownTopicNoBackoffGrowth BugInjection.L1.handlePruneMutant ∧
    ¬ S2_GraftUnsubscribedNoTopicOrMeshInsert BugInjection.L2.handleGraftMutant ∧
    ¬ S3_HeartbeatBackoffNoInstantOverflow BugInjection.L3.heartbeatRetainMutant ∧
    ¬ S4_PruneBackoffDurationBoundedNoPanic
        BugInjection.L4.clampRemoteBackoffMutant BugInjection.L4.updateBackoffMutant ∧
    ¬ S5_RendezvousPeerAndTotalRegBounded BugInjection.L5.addRegistrationMutant ∧
    ¬ S6_RendezvousDiscoverCookieCacheBounded BugInjection.L6.discoverInsertCookieMutant ∧
    ¬ S7_QuicPostHandshakeCertExpiryNoPanic BugInjection.L7.remotePeerIdMutant :=
  ⟨BugInjection.L1.disproof,
   BugInjection.L2.disproof,
   BugInjection.L3.disproof,
   BugInjection.L4.disproof,
   BugInjection.L5.disproof,
   BugInjection.L6.disproof,
   BugInjection.L7.disproof⟩

/-- Combined refutation of both late-2026 security hardening fixes (`M1` `#6840` + `M2` `#6765`/`#6711`). -/
theorem all_hardening_disproofs :
    ¬ S8_ExplicitPeerGraftRejectedWithPruneNoPx BugInjection.M1.handleGraftExplicitMutant ∧
    ¬ S9_RpcControlCapAndUnsubscribedNoCache
        BugInjection.M2.capControlCountsMutant BugInjection.M2.handleReceivedMessageMutant ∧
    ¬ S9_RpcControlCapAndUnsubscribedNoCache
        BugInjection.M2.capControlCountsMutant Libp2pCodeCert.Gossipsub.handleReceivedMessage ∧
    ¬ S9_RpcControlCapAndUnsubscribedNoCache
        Libp2pCodeCert.Gossipsub.capControlCounts BugInjection.M2.handleReceivedMessageMutant :=
  ⟨BugInjection.M1.disproof,
   BugInjection.M2.disproof,
   BugInjection.M2.disproof_control_cap_hunk,
   BugInjection.M2.disproof_unsubscribed_cache_hunk⟩

end BugInjection.All
