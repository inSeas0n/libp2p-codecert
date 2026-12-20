# Negative Controls (`lean/neg/`, `12 / 12` Must Fail)

Every file in `lean/neg/` is an intentionally false or disallowed-axiom probe that MUST exit non-zero under `lake env lean -DwarningAsError=true -Dwarn.sorry=true` (enforced live by `tests/test_libp2p_codecert.py`):

| File | Target | Expected Kernel Rejection |
| :--- | :--- | :--- |
| `neg_01_l1_unknown_topic_prune_false.lean` | `L1` (`S1`) | Type mismatch: mutant grows `backoffs` on unknown topic |
| `neg_02_l2_unsubscribed_graft_false.lean` | `L2` (`S2`) | Type mismatch: mutant mutates `peerTopics` and grafts |
| `neg_03_l3_heartbeat_overflow_false.lean` | `L3` (`S3`) | Type mismatch: mutant panics on near-max `Instant` + `slack` |
| `neg_04_l4_u64max_unclamped_false.lean` | `L4` (`S4`) | `decide` refutes `u64::MAX <= 3600` |
| `neg_05_l5_rendezvous_peer_cap_false.lean` | `L5` (`S5`) | Type mismatch: mutant exceeds `maxRegPerPeer` |
| `neg_06_l6_rendezvous_cookie_cap_false.lean` | `L6` (`S6`) | Type mismatch: mutant exceeds `maxCookies` |
| `neg_07_l7_quic_expired_cert_ok_false.lean` | `L7` (`S7`) | `rfl` fails: expired cert returns `.err .parseOrExpired` |
| `neg_08_m1_explicit_peer_no_prune_false.lean` | `M1` (`S8`) | Type mismatch: mutant emits `0` `PRUNE`s for known topics |
| `neg_09_m2_uncapped_rpc_control_false.lean` | `M2` (`S9` `#6765`) | `decide` refutes `600 <= 500` |
| `neg_10_m2_unsubscribed_cache_false.lean` | `M2` (`S9` `#6711`) | `rfl` fails: mutant inserts unsubscribed msg into `mcache` |
| `neg_11_sorry_rejected.lean` | Hygiene | `-DwarningAsError=true -Dwarn.sorry=true` rejects `sorry` |
| `neg_12_t2_hn1_tampered_axiom_guard.lean` | `T2-HN1` | `#guard_msgs` rejects `t2_hn1_injected` axiom |
