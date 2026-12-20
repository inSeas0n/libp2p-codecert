#![forbid(unsafe_code)]

//! Live 9/9 `BugInjection/` witnesses against REAL upstream `libp2p-gossipsub` &
//! `libp2p-rendezvous` (`L1`–`L6`, `M1`, `M2`) + verbatim extracted `post_handshake_cert_expiry`
//! kernel (`L7`, `e8f35e12c2`). Every test wraps execution in `catch_unwind` to guarantee
//! canonical `WITNESS_*` tokens even on mutant-triggered arithmetic/expect panics.

use std::{
    panic::{AssertUnwindSafe, catch_unwind},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

use futures::StreamExt;
use libp2p_core::Multiaddr;
use libp2p_gossipsub::{
    self as gossipsub, ConfigBuilder, IdentTopic, MessageAuthenticity, ValidationMode,
};
use libp2p_identity::Keypair;
use libp2p_rendezvous as rendezvous;
use libp2p_swarm::SwarmEvent;

use libp2p_codecert_harness::{
    quic_cert_expiry_kernel::{CertWindow, QuicPeerError, parse_cert_at, remote_peer_id},
    raw_gossipsub_peer::{
        RawGossipPeer, build_memory_swarm, drive_swarm_for, encode_rpc_grafts, encode_rpc_iwant,
        encode_rpc_prune, encode_rpc_publish_anonymous, encode_rpc_subscribe,
    },
};

static NEXT_MEM_PORT: AtomicU64 = AtomicU64::new(41_000);

fn next_mem_addr() -> Multiaddr {
    let p = NEXT_MEM_PORT.fetch_add(1, Ordering::Relaxed);
    format!("/memory/{p}").parse().expect("valid memory addr")
}

fn run_with_witness_token<F>(token: &'static str, f: F)
where
    F: FnOnce(),
{
    let res = catch_unwind(AssertUnwindSafe(f));
    if let Err(payload) = res {
        let msg = if let Some(s) = payload.downcast_ref::<&str>() {
            (*s).to_string()
        } else if let Some(s) = payload.downcast_ref::<String>() {
            s.clone()
        } else {
            "non-string panic".to_string()
        };
        if msg.contains(token) {
            panic!("{msg}");
        } else {
            panic!("{token}: inner panic: {msg}");
        }
    }
}

fn block_on_local<F: std::future::Future<Output = ()>>(fut: F) {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("tokio runtime");
    rt.block_on(fut);
}

async fn connect_gossip_pair(
    cfg: gossipsub::Config,
    explicit_peer: bool,
) -> (libp2p_swarm::Swarm<gossipsub::Behaviour>, RawGossipPeer) {
    let server_kp = Keypair::generate_ed25519();
    let peer_kp = Keypair::generate_ed25519();
    let peer_id = peer_kp.public().to_peer_id();
    let mut behaviour =
        gossipsub::Behaviour::new(MessageAuthenticity::Anonymous, cfg).expect("gossipsub");
    if explicit_peer {
        behaviour.add_explicit_peer(&peer_id);
    }
    let mut swarm = build_memory_swarm(server_kp, behaviour);
    let addr = next_mem_addr();
    swarm.listen_on(addr.clone()).expect("listen_on");
    drive_swarm_for(&mut swarm, Duration::from_millis(30)).await;

    let connect_fut = RawGossipPeer::connect(peer_kp, addr);
    let drive_fut = async {
        drive_swarm_for(&mut swarm, Duration::from_millis(120)).await;
    };
    let (raw_peer, ()) = tokio::join!(connect_fut, drive_fut);
    drive_swarm_for(&mut swarm, Duration::from_millis(80)).await;
    (swarm, raw_peer)
}

/// Binary-search the largest whole-second `Duration` that `Instant::now().checked_add` accepts
/// on the current host OS (Windows QPC `~9.22e11` s), so `near_max + 2s` overflows `Instant`.
fn find_max_fit_instant_secs() -> u64 {
    let now = Instant::now();
    let mut lo: u64 = 0;
    let mut hi: u64 = u64::MAX / 2;
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if now.checked_add(Duration::from_secs(mid)).is_some() {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

/// `L1` (`GHSA-vrx6-jcp8-vm7m`, `6c5a10b410`): `PRUNE` for unknown topic MUST NOT store backoff.
#[test]
fn test_witness_l1_gossipsub_prune_unknown_topic_backoff() {
    run_with_witness_token("WITNESS_L1_GOSSIPSUB_PRUNE_UNKNOWN_TOPIC_BACKOFF", || {
        block_on_local(async {
            let cfg = ConfigBuilder::default()
                .validation_mode(ValidationMode::Anonymous)
                .prune_backoff(Duration::from_secs(60))
                .build()
                .expect("config");
            let (mut swarm, raw_peer) = connect_gossip_pair(cfg, false).await;
            let known = IdentTopic::new("l1-known");
            let unknown = IdentTopic::new("l1-unknown-attacker");
            swarm.behaviour_mut().subscribe(&known).expect("subscribe");
            drive_swarm_for(&mut swarm, Duration::from_millis(50)).await;

            // Remote peer sends PRUNE for a topic we have NOT joined.
            raw_peer.send_rpc(encode_rpc_prune("l1-unknown-attacker", Some(60)));
            drive_swarm_for(&mut swarm, Duration::from_millis(120)).await;

            // Later we join the topic, and the peer subscribes + grafts cleanly.
            // If L1 mutant stored a backoff entry on the earlier unknown-topic PRUNE,
            // handle_graft rejects the peer with backoff penalty and refuses mesh entry!
            swarm.behaviour_mut().subscribe(&unknown).expect("subscribe");
            raw_peer.send_rpc(encode_rpc_subscribe(&["l1-unknown-attacker"]));
            drive_swarm_for(&mut swarm, Duration::from_millis(120)).await;
            raw_peer.send_rpc(encode_rpc_grafts(&["l1-unknown-attacker"]));
            drive_swarm_for(&mut swarm, Duration::from_millis(120)).await;

            let in_mesh = swarm
                .behaviour()
                .mesh_peers(&unknown.hash())
                .any(|p| p == &raw_peer.peer_id);
            assert!(
                in_mesh,
                "WITNESS_L1_GOSSIPSUB_PRUNE_UNKNOWN_TOPIC_BACKOFF: unknown-topic PRUNE polluted backoffs and blocked clean GRAFT"
            );
        });
    });
}

/// `L2` (`CVE-2026-95859`, `7cacf1397e`): `GRAFT` without prior `SUBSCRIBE` MUST NOT insert into
/// `peer.topics` or `self.mesh`.
#[test]
fn test_witness_l2_gossipsub_graft_unsubscribed() {
    run_with_witness_token("WITNESS_L2_GOSSIPSUB_GRAFT_UNSUBSCRIBED", || {
        block_on_local(async {
            let cfg = ConfigBuilder::default()
                .validation_mode(ValidationMode::Anonymous)
                .build()
                .expect("config");
            let (mut swarm, raw_peer) = connect_gossip_pair(cfg, false).await;
            let topic = IdentTopic::new("l2-topic");
            swarm.behaviour_mut().subscribe(&topic).expect("subscribe");
            drive_swarm_for(&mut swarm, Duration::from_millis(50)).await;

            // Peer sends GRAFT WITHOUT sending SUBSCRIBE first.
            raw_peer.send_rpc(encode_rpc_grafts(&["l2-topic"]));
            drive_swarm_for(&mut swarm, Duration::from_millis(150)).await;

            let in_mesh = swarm
                .behaviour()
                .mesh_peers(&topic.hash())
                .any(|p| p == &raw_peer.peer_id);
            let recorded_topics: usize = swarm
                .behaviour()
                .all_peers()
                .find(|(p, _)| *p == &raw_peer.peer_id)
                .map(|(_, ts)| ts.len())
                .unwrap_or(0);
            assert!(
                !in_mesh && recorded_topics == 0,
                "WITNESS_L2_GOSSIPSUB_GRAFT_UNSUBSCRIBED: unsubscribed GRAFT mutated mesh={in_mesh} peer_topics={recorded_topics}"
            );
        });
    });
}

/// `L3` (`CVE-2026-34219`, `5d47d9d`): Near-max `PRUNE.backoff` MUST NOT overflow `Instant`
/// when `heartbeat()` adds `slack` to `backoff_time`.
#[test]
fn test_witness_l3_gossipsub_heartbeat_instant_overflow() {
    run_with_witness_token("WITNESS_L3_GOSSIPSUB_HEARTBEAT_INSTANT_OVERFLOW", || {
        block_on_local(async {
            // heartbeat_interval = 25ms, prune_backoff = 25ms, backoff_slack = 45 =>
            // slack = 1.125s (> 1s!), backoffs_by_heartbeat.len() = 1 + 45 + 1 = 47 slots.
            // 50 heartbeats take ~1.25s, guaranteed to sweep every cyclic slot and hit backoff_time + slack.
            let cfg = ConfigBuilder::default()
                .validation_mode(ValidationMode::Anonymous)
                .heartbeat_initial_delay(Duration::from_millis(10))
                .heartbeat_interval(Duration::from_millis(20))
                .prune_backoff(Duration::from_millis(20))
                .backoff_slack(55)
                .build()
                .expect("config");
            let (mut swarm, raw_peer) = connect_gossip_pair(cfg, false).await;
            let topic = IdentTopic::new("l3-topic");
            swarm.behaviour_mut().subscribe(&topic).expect("subscribe");
            drive_swarm_for(&mut swarm, Duration::from_millis(40)).await;

            // Choose backoff just small enough that `Instant::now() + time` fits,
            // while `backoff_time + slack (1.1s)` overflows `Instant` if unclamped & unchecked.
            let fit_max = find_max_fit_instant_secs();
            let near_max = fit_max.saturating_sub(0);
            raw_peer.send_rpc(encode_rpc_prune("l3-topic", Some(near_max)));
            drive_swarm_for(&mut swarm, Duration::from_millis(1600)).await;
        });
    });
}

/// `L4` (`CVE-2026-33040`, `a7d59cbf91` + `5d47d9d`): `PRUNE.backoff = u64::MAX` MUST NOT panic.
#[test]
fn test_witness_l4_gossipsub_prune_backoff_duration_overflow() {
    run_with_witness_token("WITNESS_L4_GOSSIPSUB_PRUNE_BACKOFF_DURATION_OVERFLOW", || {
        block_on_local(async {
            let cfg = ConfigBuilder::default()
                .validation_mode(ValidationMode::Anonymous)
                .build()
                .expect("config");
            let (mut swarm, raw_peer) = connect_gossip_pair(cfg, false).await;
            let topic = IdentTopic::new("l4-topic");
            swarm.behaviour_mut().subscribe(&topic).expect("subscribe");
            drive_swarm_for(&mut swarm, Duration::from_millis(40)).await;

            raw_peer.send_rpc(encode_rpc_prune("l4-topic", Some(u64::MAX)));
            drive_swarm_for(&mut swarm, Duration::from_millis(200)).await;
        });
    });
}

/// `M1` (`#6840`, `9f87b6c305`): Explicit-peer `GRAFT` MUST be rejected with `PRUNE` (no PX)
/// and without mesh insertion.
#[test]
fn test_witness_m1_gossipsub_explicit_peer_no_prune() {
    run_with_witness_token("WITNESS_M1_GOSSIPSUB_EXPLICIT_PEER_NO_PRUNE", || {
        block_on_local(async {
            let cfg = ConfigBuilder::default()
                .validation_mode(ValidationMode::Anonymous)
                .build()
                .expect("config");
            let (mut swarm, mut raw_peer) = connect_gossip_pair(cfg, true).await;
            let topic = IdentTopic::new("m1-explicit-topic");
            swarm.behaviour_mut().subscribe(&topic).expect("subscribe");
            drive_swarm_for(&mut swarm, Duration::from_millis(50)).await;
            let _ = raw_peer.drain_received();

            raw_peer.send_rpc(encode_rpc_grafts(&["m1-explicit-topic", "m1-unknown"]));
            drive_swarm_for(&mut swarm, Duration::from_millis(250)).await;

            let in_mesh = swarm
                .behaviour()
                .mesh_peers(&topic.hash())
                .any(|p| p == &raw_peer.peer_id);
            let rpcs = raw_peer.drain_received();
            let prunes_for_known: usize = rpcs
                .iter()
                .flat_map(|r| r.prune_topics.iter())
                .filter(|t| t.as_str() == "m1-explicit-topic")
                .count();
            let px_total: usize = rpcs.iter().map(|r| r.prune_px_count).sum();
            assert!(
                !in_mesh && prunes_for_known == 1 && px_total == 0,
                "WITNESS_M1_GOSSIPSUB_EXPLICIT_PEER_NO_PRUNE: in_mesh={in_mesh} prunes={prunes_for_known} px={px_total}"
            );
        });
    });
}

/// `M2` (`#6765` `07a11fb4d5` + `#6711` `7a9dac35d1`): Enforce BOTH per-type RPC control cap
/// AND zero caching of messages for unsubscribed topics.
#[test]
fn test_witness_m2_gossipsub_rpc_cap_and_unsub_cache() {
    run_with_witness_token("WITNESS_M2_GOSSIPSUB_RPC_CAP_AND_UNSUB_CACHE", || {
        block_on_local(async {
            // Hunk A (#6765): max_control_messages = 2, send 5 GRAFTs in one RPC.
            let names = ["m2-t0", "m2-t1", "m2-t2", "m2-t3", "m2-t4"];
            let cfg2 = ConfigBuilder::default()
                .validation_mode(ValidationMode::Anonymous)
                .mesh_outbound_min(0)
                .mesh_n_low(0)
                .mesh_n(6)
                .mesh_n_high(12)
                .max_control_messages(2)
                .build()
                .expect("config2");
            let (mut swarm, raw_peer) = connect_gossip_pair(cfg2, false).await;
            for t in &names {
                swarm
                    .behaviour_mut()
                    .subscribe(&IdentTopic::new(*t))
                    .expect("sub");
            }
            drive_swarm_for(&mut swarm, Duration::from_millis(50)).await;
            raw_peer.send_rpc(encode_rpc_subscribe(&names));
            drive_swarm_for(&mut swarm, Duration::from_millis(120)).await;

            // Send 5 GRAFTs in a single RPC: codec must truncate to <= 2.
            raw_peer.send_rpc(encode_rpc_grafts(&names));
            drive_swarm_for(&mut swarm, Duration::from_millis(150)).await;

            let grafted_count = names
                .iter()
                .filter(|t| {
                    swarm
                        .behaviour()
                        .mesh_peers(&IdentTopic::new(**t).hash())
                        .any(|p| p == &raw_peer.peer_id)
                })
                .count();
            assert!(
                grafted_count <= 2,
                "WITNESS_M2_GOSSIPSUB_RPC_CAP_AND_UNSUB_CACHE: expected <= 2 grafted under max_control_messages=2, got {grafted_count}"
            );

            // Hunk B (#6711): publish message on UNSUBSCRIBED topic, then send IWANT for its msg_id.
            // Default anonymous message_id is `DefaultHasher(data)` -> no, wait: default_message_id_fn
            // hashes `source + seqno`, or for Anonymous `data`! Let's use explicit message_id_fn = data!
            drop(swarm);
            drop(raw_peer);

            let cfg3 = ConfigBuilder::default()
                .validation_mode(ValidationMode::Anonymous)
                .message_id_fn(|m: &gossipsub::Message| gossipsub::MessageId::from(m.data.clone()))
                .build()
                .expect("config3");
            let (mut swarm, mut raw_peer) = connect_gossip_pair(cfg3, false).await;
            swarm
                .behaviour_mut()
                .subscribe(&IdentTopic::new("m2-subscribed"))
                .expect("sub");
            drive_swarm_for(&mut swarm, Duration::from_millis(50)).await;
            let _ = raw_peer.drain_received();

            let payload = b"unsub-cache-probe-msg-id";
            raw_peer.send_rpc(encode_rpc_publish_anonymous("m2-unsubscribed-topic", payload));
            drive_swarm_for(&mut swarm, Duration::from_millis(120)).await;
            raw_peer.send_rpc(encode_rpc_iwant(&[payload.as_slice()]));
            drive_swarm_for(&mut swarm, Duration::from_millis(180)).await;

            let echoed_unsub = raw_peer
                .drain_received()
                .iter()
                .flat_map(|r| r.publish_topics.iter())
                .any(|t| t == "m2-unsubscribed-topic");
            assert!(
                !echoed_unsub,
                "WITNESS_M2_GOSSIPSUB_RPC_CAP_AND_UNSUB_CACHE: unsubscribed message was cached in mcache and served to IWANT"
            );
        });
    });
}

async fn connect_rendezvous_pair(
    server_cfg: rendezvous::server::Config,
) -> (
    libp2p_swarm::Swarm<rendezvous::server::Behaviour>,
    libp2p_swarm::Swarm<rendezvous::client::Behaviour>,
) {
    let server_kp = Keypair::generate_ed25519();
    let client_kp = Keypair::generate_ed25519();
    let mut server = build_memory_swarm(server_kp, rendezvous::server::Behaviour::new(server_cfg));
    let mut client = build_memory_swarm(
        client_kp.clone(),
        rendezvous::client::Behaviour::new(client_kp),
    );
    let srv_addr = next_mem_addr();
    let cli_ext: Multiaddr = "/ip4/127.0.0.1/tcp/12345".parse().expect("ext addr");
    server.listen_on(srv_addr.clone()).expect("server listen");
    client.add_external_address(cli_ext);

    let drive_init = async {
        drive_swarm_for(&mut server, Duration::from_millis(30)).await;
    };
    drive_init.await;

    client.dial(srv_addr).expect("client dial");
    let deadline = tokio::time::Instant::now() + Duration::from_secs(2);
    let mut srv_conn = false;
    let mut cli_conn = false;
    while !(srv_conn && cli_conn) && tokio::time::Instant::now() < deadline {
        tokio::select! {
            ev = server.select_next_some() => {
                if matches!(ev, SwarmEvent::ConnectionEstablished { .. }) {
                    srv_conn = true;
                }
            }
            ev = client.select_next_some() => {
                if matches!(ev, SwarmEvent::ConnectionEstablished { .. }) {
                    cli_conn = true;
                }
            }
            _ = tokio::time::sleep(Duration::from_millis(20)) => {}
        }
    }
    assert!(srv_conn && cli_conn, "rendezvous memory connection failed");
    (server, client)
}

async fn drive_pair_until_client_event<P, T>(
    server: &mut libp2p_swarm::Swarm<rendezvous::server::Behaviour>,
    client: &mut libp2p_swarm::Swarm<rendezvous::client::Behaviour>,
    mut extract: P,
) -> T
where
    P: FnMut(rendezvous::client::Event) -> Option<T>,
{
    let deadline = tokio::time::Instant::now() + Duration::from_secs(3);
    loop {
        assert!(
            tokio::time::Instant::now() < deadline,
            "timed out waiting for rendezvous client event"
        );
        tokio::select! {
            _ = server.select_next_some() => {}
            ev = client.select_next_some() => {
                if let SwarmEvent::Behaviour(bev) = ev
                    && let Some(val) = extract(bev)
                {
                    return val;
                }
            }
            _ = tokio::time::sleep(Duration::from_millis(25)) => {}
        }
    }
}

/// `L5` (`CVE-2026-35405`, `3f88b30977` + `#6738`): Rendezvous server MUST enforce
/// `max_registrations_per_peer` (while permitting renewal of existing namespace at cap).
#[test]
fn test_witness_l5_rendezvous_unbounded_peer_reg() {
    run_with_witness_token("WITNESS_L5_RENDEZVOUS_UNBOUNDED_PEER_REG", || {
        block_on_local(async {
            let cfg = rendezvous::server::Config::default()
                .with_max_registration_per_peer(2)
                .with_max_registration_total(10);
            let (mut server, mut client) = connect_rendezvous_pair(cfg).await;
            let server_id = *server.local_peer_id();

            for ns in ["ns-0", "ns-1"] {
                client
                    .behaviour_mut()
                    .register(rendezvous::Namespace::from_static(ns), server_id, None)
                    .expect("register");
                let ok = drive_pair_until_client_event(&mut server, &mut client, |ev| match ev {
                    rendezvous::client::Event::Registered { .. } => Some(true),
                    rendezvous::client::Event::RegisterFailed { .. } => Some(false),
                    _ => None,
                })
                .await;
                assert!(ok, "initial registration {ns} must succeed");
            }

            // Renewal of existing ns-0 at cap must succeed (#6738).
            client
                .behaviour_mut()
                .register(rendezvous::Namespace::from_static("ns-0"), server_id, None)
                .expect("renew");
            let renew_ok = drive_pair_until_client_event(&mut server, &mut client, |ev| match ev {
                rendezvous::client::Event::Registered { .. } => Some(true),
                rendezvous::client::Event::RegisterFailed { .. } => Some(false),
                _ => None,
            })
            .await;
            assert!(renew_ok, "renewal at cap must succeed");

            // 3rd distinct namespace MUST be rejected with ErrorCode::Unavailable.
            client
                .behaviour_mut()
                .register(rendezvous::Namespace::from_static("ns-2"), server_id, None)
                .expect("register 3rd");
            let third_err =
                drive_pair_until_client_event(&mut server, &mut client, |ev| match ev {
                    rendezvous::client::Event::Registered { .. } => Some(None),
                    rendezvous::client::Event::RegisterFailed { error, .. } => Some(Some(error)),
                    _ => None,
                })
                .await;
            assert_eq!(
                third_err,
                Some(rendezvous::ErrorCode::Unavailable),
                "WITNESS_L5_RENDEZVOUS_UNBOUNDED_PEER_REG: 3rd namespace bypassed max_registrations_per_peer=2"
            );
        });
    });
}

/// `L6` (`CVE-2026-35457`, `3f88b30977`): Rendezvous server MUST evict oldest `DISCOVER`
/// pagination cookies once `max_stored_cookies` is exceeded.
#[test]
fn test_witness_l6_rendezvous_unbounded_cookies() {
    run_with_witness_token("WITNESS_L6_RENDEZVOUS_UNBOUNDED_COOKIES", || {
        block_on_local(async {
            let cfg = rendezvous::server::Config::default().with_max_stored_cookies(2);
            let (mut server, mut client) = connect_rendezvous_pair(cfg).await;
            let server_id = *server.local_peer_id();
            let ns = rendezvous::Namespace::from_static("l6-ns");

            client
                .behaviour_mut()
                .register(ns.clone(), server_id, None)
                .expect("register");
            let _ = drive_pair_until_client_event(&mut server, &mut client, |ev| match ev {
                rendezvous::client::Event::Registered { .. } => Some(()),
                _ => None,
            })
            .await;

            // 1st discover yields cookie1 recording our peer as already seen.
            client
                .behaviour_mut()
                .discover(Some(ns.clone()), None, None, server_id);
            let (n1, cookie1) =
                drive_pair_until_client_event(&mut server, &mut client, |ev| match ev {
                    rendezvous::client::Event::Discovered {
                        registrations,
                        cookie,
                        ..
                    } => Some((registrations.len(), cookie)),
                    _ => None,
                })
                .await;
            assert_eq!(n1, 1);

            // Two more fresh discovers allocate cookie2 and cookie3, evicting cookie1 from LruCache(2).
            for _ in 0..2 {
                client
                    .behaviour_mut()
                    .discover(Some(ns.clone()), None, None, server_id);
                let _ = drive_pair_until_client_event(&mut server, &mut client, |ev| match ev {
                    rendezvous::client::Event::Discovered { .. } => Some(()),
                    _ => None,
                })
                .await;
            }

            // Replaying evicted cookie1 must behave as unknown (returning 1 registration).
            // Under unbounded HashMap mutant, cookie1 is never evicted so it returns 0!
            client
                .behaviour_mut()
                .discover(Some(ns), Some(cookie1), None, server_id);
            let replayed_count =
                drive_pair_until_client_event(&mut server, &mut client, |ev| match ev {
                    rendezvous::client::Event::Discovered { registrations, .. } => {
                        Some(registrations.len())
                    }
                    _ => None,
                })
                .await;
            assert_eq!(
                replayed_count, 1,
                "WITNESS_L6_RENDEZVOUS_UNBOUNDED_COOKIES: cookie1 was NOT evicted past max_stored_cookies=2"
            );
        });
    });
}

/// `L7` (`CVE-2026-61544`, `e8f35e12c2`): Post-handshake expired cert MUST return structured
/// `Err(QuicPeerError::ParseOrExpired)` instead of panicking.
#[test]
fn test_witness_l7_quic_post_handshake_cert_expiry_panic() {
    run_with_witness_token("WITNESS_L7_QUIC_POST_HANDSHAKE_CERT_EXPIRY_PANIC", || {
        let short_lived_cert = CertWindow {
            not_before: 50,
            not_after: 100,
            peer_id: 777,
            has_identity: true,
            downcast_ok: true,
            has_cert: true,
            sig_valid: true,
            has_libp2p_ext: true,
        };
        // Valid at TLS handshake verification time t_verify = 100.
        assert_eq!(parse_cert_at(&short_lived_cert, 100), Ok(777));
        // Expired by post-handshake remote_peer_id() time t_finish = 200 -> MUST return Err, 0 panic.
        let res = remote_peer_id(&short_lived_cert, 200);
        assert_eq!(
            res,
            Err(QuicPeerError::ParseOrExpired),
            "WITNESS_L7_QUIC_POST_HANDSHAKE_CERT_EXPIRY_PANIC: expected structured Err on expired cert"
        );
    });
}
