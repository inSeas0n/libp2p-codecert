import Libp2pCodeCert

/-!
# VerifyAxioms — Exhaustive Pure-`Init` `#guard_msgs` Axiom Audit (`85/85` Theorems)

Pins every single public theorem across `Libp2pCodeCert.Proofs` (`70` positive) and
`BugInjection` (`15` disproofs + bundles) strictly within `{propext}` (`69` zero-axiom `[]`,
`16` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
-/

/-- info: 'Libp2pCodeCert.Proofs.memNat_insertNatUnique_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.memNat_insertNatUnique_self

/-- info: 'Libp2pCodeCert.Proofs.mem_insertNatUnique_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.mem_insertNatUnique_self

/-- info: 'Libp2pCodeCert.Proofs.memNat_iff_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.memNat_iff_mem

/-- info: 'Libp2pCodeCert.Proofs.mem_insertNatUnique_of_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.mem_insertNatUnique_of_mem

/-- info: 'Libp2pCodeCert.Proofs.mem_of_mem_insertNatUnique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.mem_of_mem_insertNatUnique

/-- info: 'Libp2pCodeCert.Proofs.mem_filterKnownTopics_of_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.mem_filterKnownTopics_of_mem

/-- info: 'Libp2pCodeCert.Proofs.mem_filterKnownTopics_known' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.mem_filterKnownTopics_known

/-- info: 'Libp2pCodeCert.Proofs.mem_removePair_subset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.mem_removePair_subset

/-- info: 'Libp2pCodeCert.Proofs.mem_insertPairUnique_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.mem_insertPairUnique_cases

/-- info: 'Libp2pCodeCert.Proofs.mem_upsertBackoff_topic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.mem_upsertBackoff_topic

/-- info: 'Libp2pCodeCert.Proofs.s1_prune_unknown_topic_no_backoff_growth' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s1_prune_unknown_topic_no_backoff_growth

/-- info: 'Libp2pCodeCert.Proofs.handlePrune_unknown_topic_state_unchanged' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handlePrune_unknown_topic_state_unchanged

/-- info: 'Libp2pCodeCert.Proofs.handlePrune_preserves_meshTopics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handlePrune_preserves_meshTopics

/-- info: 'Libp2pCodeCert.Proofs.handlePrune_preserves_peerTopics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handlePrune_preserves_peerTopics

/-- info: 'Libp2pCodeCert.Proofs.s2_graft_unsubscribed_no_topic_or_mesh_insert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s2_graft_unsubscribed_no_topic_or_mesh_insert

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_never_mutates_peerTopics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_never_mutates_peerTopics

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_unsubscribed_disables_px' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_unsubscribed_disables_px

/-- info: 'Libp2pCodeCert.Proofs.s3_heartbeat_backoff_no_instant_overflow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s3_heartbeat_backoff_no_instant_overflow

/-- info: 'Libp2pCodeCert.Proofs.heartbeatRetainChecked_drops_on_overflow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.heartbeatRetainChecked_drops_on_overflow

/-- info: 'Libp2pCodeCert.Proofs.clampRemoteBackoff_le_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.clampRemoteBackoff_le_max

/-- info: 'Libp2pCodeCert.Proofs.clampRemoteBackoff_le_raw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.clampRemoteBackoff_le_raw

/-- info: 'Libp2pCodeCert.Proofs.clampRemoteBackoff_u64_max' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.clampRemoteBackoff_u64_max

/-- info: 'Libp2pCodeCert.Proofs.updateBackoffChecked_never_panics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.updateBackoffChecked_never_panics

/-- info: 'Libp2pCodeCert.Proofs.s4_prune_backoff_duration_bounded_no_panic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s4_prune_backoff_duration_bounded_no_panic

/-- info: 'Libp2pCodeCert.Proofs.remotePruneBackoffChecked_never_panics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePruneBackoffChecked_never_panics

/-- info: 'Libp2pCodeCert.Proofs.remotePruneBackoffChecked_bounded_expiry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePruneBackoffChecked_bounded_expiry

/-- info: 'Libp2pCodeCert.Proofs.graftFloodExtraPenaltyChecked_never_panics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.graftFloodExtraPenaltyChecked_never_panics

/-- info: 'Libp2pCodeCert.Proofs.checkedAddU64_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.checkedAddU64_exact

/-- info: 'Libp2pCodeCert.Proofs.s8_explicit_peer_graft_rejected_with_prune_no_px' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s8_explicit_peer_graft_rejected_with_prune_no_px

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_never_grafts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_never_grafts

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_prunes_known_topic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_prunes_known_topic

/-- info: 'Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_ignores_unknown_topic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleGraftSingle_explicit_peer_ignores_unknown_topic

/-- info: 'Libp2pCodeCert.Proofs.capControlCounts_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.capControlCounts_bounded

/-- info: 'Libp2pCodeCert.Proofs.capControlCounts_total_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.capControlCounts_total_bounded

/-- info: 'Libp2pCodeCert.Proofs.handleReceivedMessage_unsubscribed_uncached' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleReceivedMessage_unsubscribed_uncached

/-- info: 'Libp2pCodeCert.Proofs.handleReceivedMessage_invalid_uncached' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.handleReceivedMessage_invalid_uncached

/-- info: 'Libp2pCodeCert.Proofs.s9_rpc_control_cap_and_unsubscribed_no_cache' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s9_rpc_control_cap_and_unsubscribed_no_cache

/-- info: 'Libp2pCodeCert.Proofs.gossipSafeInv_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.gossipSafeInv_preserved

/-- info: 'Libp2pCodeCert.Proofs.gossip_all_reachable_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.gossip_all_reachable_safe

/-- info: 'Libp2pCodeCert.Proofs.gossip_backoff_batch_cert_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.gossip_backoff_batch_cert_sound

/-- info: 'Libp2pCodeCert.Proofs.removeReg_length_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.removeReg_length_le

/-- info: 'Libp2pCodeCert.Proofs.removeReg_length_lt_of_findRegId' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.removeReg_length_lt_of_findRegId

/-- info: 'Libp2pCodeCert.Proofs.countPeerRegs_removeReg_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.countPeerRegs_removeReg_le

/-- info: 'Libp2pCodeCert.Proofs.countPeerRegs_removeReg_lt_of_findRegId' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.countPeerRegs_removeReg_lt_of_findRegId

/-- info: 'Libp2pCodeCert.Proofs.mem_removeReg_subset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.mem_removeReg_subset

/-- info: 'Libp2pCodeCert.Proofs.pruneRegFromCookies_length_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.pruneRegFromCookies_length_le

/-- info: 'Libp2pCodeCert.Proofs.list_take_length_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.list_take_length_le

/-- info: 'Libp2pCodeCert.Proofs.s5_rendezvous_peer_and_total_reg_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s5_rendezvous_peer_and_total_reg_bounded

/-- info: 'Libp2pCodeCert.Proofs.addRegistration_rejects_new_ns_at_peer_cap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.addRegistration_rejects_new_ns_at_peer_cap

/-- info: 'Libp2pCodeCert.Proofs.addRegistration_allows_renewal_at_peer_cap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.addRegistration_allows_renewal_at_peer_cap

/-- info: 'Libp2pCodeCert.Proofs.addRegistration_rejects_invalid_ttl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.addRegistration_rejects_invalid_ttl

/-- info: 'Libp2pCodeCert.Proofs.s6_rendezvous_discover_cookie_cache_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s6_rendezvous_discover_cookie_cache_bounded

/-- info: 'Libp2pCodeCert.Proofs.discoverInsertCookie_preserves_regs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.discoverInsertCookie_preserves_regs

/-- info: 'Libp2pCodeCert.Proofs.discoverInsertCookie_zero_cap_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.discoverInsertCookie_zero_cap_empty

/-- info: 'Libp2pCodeCert.Proofs.rendezvousSafeInv_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.rendezvousSafeInv_preserved

/-- info: 'Libp2pCodeCert.Proofs.rendezvous_all_reachable_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.rendezvous_all_reachable_safe

/-- info: 'Libp2pCodeCert.Proofs.parseCertAt_none_of_expired' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.parseCertAt_none_of_expired

/-- info: 'Libp2pCodeCert.Proofs.parseCertAt_none_of_not_yet_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.parseCertAt_none_of_not_yet_valid

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_never_panics' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_never_panics

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_rejects_expired' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_rejects_expired

/-- info: 'Libp2pCodeCert.Proofs.s7_quic_post_handshake_cert_expiry_no_panic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.s7_quic_post_handshake_cert_expiry_no_panic

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_expired_returns_parse_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_expired_returns_parse_err

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_valid_returns_peer_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_valid_returns_peer_id

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_identity_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_identity_err

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_downcast_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_downcast_err

/-- info: 'Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_cert_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.remotePeerIdChecked_missing_cert_err

/-- info: 'Libp2pCodeCert.Proofs.quicConn_clock_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.quicConn_clock_mono

/-- info: 'Libp2pCodeCert.Proofs.quicConn_clock_never_rolls_back' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.quicConn_clock_never_rolls_back

/-- info: 'Libp2pCodeCert.Proofs.quicConn_no_panic_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.quicConn_no_panic_preserved

/-- info: 'Libp2pCodeCert.Proofs.quicConn_all_reachable_no_panic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Libp2pCodeCert.Proofs.quicConn_all_reachable_no_panic

/-- info: 'BugInjection.L1.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L1.disproof

/-- info: 'BugInjection.L2.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L2.disproof

/-- info: 'BugInjection.L2.disproof_peerTopics_pollution' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L2.disproof_peerTopics_pollution

/-- info: 'BugInjection.L3.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L3.disproof

/-- info: 'BugInjection.L4.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L4.disproof

/-- info: 'BugInjection.L4.disproof_unclamped_duration' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L4.disproof_unclamped_duration

/-- info: 'BugInjection.L5.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L5.disproof

/-- info: 'BugInjection.L6.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L6.disproof

/-- info: 'BugInjection.L7.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.L7.disproof

/-- info: 'BugInjection.M1.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.M1.disproof

/-- info: 'BugInjection.M2.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.M2.disproof

/-- info: 'BugInjection.M2.disproof_control_cap_hunk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.M2.disproof_control_cap_hunk

/-- info: 'BugInjection.M2.disproof_unsubscribed_cache_hunk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.M2.disproof_unsubscribed_cache_hunk

/-- info: 'BugInjection.All.all_ghsa_disproofs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.All.all_ghsa_disproofs

/-- info: 'BugInjection.All.all_hardening_disproofs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.All.all_hardening_disproofs
