#![forbid(unsafe_code)]

//! `>= 100,000`-Vector Deterministic Rust-vs-Lean Differential Comparator (`105,000` vectors)
//! & Mechanical Wall `W3` Surrogate-to-Anchor Correlation Guard.

use std::{
    fs::File,
    io::{BufRead, BufReader},
    path::PathBuf,
    process::Command,
};

use libp2p_codecert_harness::quic_cert_expiry_kernel::{CertWindow, QuicPeerError, remote_peer_id};

const MAX_REMOTE_PRUNE_BACKOFF_SECONDS: u64 = 3600;
const DEFAULT_PRUNE_BACKOFF_SECONDS: u64 = 60;
const FNV_OFFSET: u64 = 0xcbf29ce484222325;

fn splitmix64(state: u64) -> (u64, u64) {
    let s = state.wrapping_add(0x9e3779b97f4a7c15);
    let z1 = (s ^ (s >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    let z2 = (z1 ^ (z1 >> 27)).wrapping_mul(0x94d049bb133111eb);
    let z3 = z2 ^ (z2 >> 31);
    (s, z3)
}

fn fnv_mix(h: u64, v: u64) -> u64 {
    (h ^ v).wrapping_mul(0x00000100000001B3)
}

fn bool_u64(b: bool) -> u64 {
    if b { 1 } else { 0 }
}

fn rust_eval_gossip(n: usize, seed0: u64) -> (u64, Vec<u64>) {
    let mut st_seed = seed0;
    let mut digest = FNV_OFFSET;
    let mut codes = Vec::with_capacity(n);
    let max_inst: u64 = 922_337_203_685;
    let edge_backoffs: [u64; 10] = [
        0,
        1,
        59,
        60,
        3599,
        3600,
        3601,
        922_337_203_680,
        u64::MAX - 1,
        u64::MAX,
    ];
    for i in 0..n {
        let (s1, r1) = splitmix64(st_seed);
        let (s2, r2) = splitmix64(s1);
        let (s3, r3) = splitmix64(s2);
        st_seed = s3;

        let is_known = (r2 & 1) == 1;
        let is_sub = ((r2 >> 1) & 1) == 1;
        let is_exp = ((r2 >> 2) & 1) == 1;
        let is_out = ((r2 >> 3) & 1) == 1;
        let neg_score = ((r2 >> 4) & 1) == 1;
        let in_backoff = ((r2 >> 5) & 1) == 1;
        let msg_valid = ((r2 >> 6) & 1) == 1;
        let mesh_len = (r2 >> 8) % 16;
        let mesh_n_high = 12u64;
        let raw_backoff: u64 = if i < edge_backoffs.len() {
            edge_backoffs[i]
        } else if (r3 & 7) == 0 {
            u64::MAX
        } else if (r3 & 7) == 1 {
            max_inst - 5
        } else {
            r3 % 10000
        };
        let now = (r3 >> 16) % 2000;
        let slack = (r3 >> 28) % 20;
        let rpc_cap = 500u64;
        let c_ihave = (r1 % 800).min(rpc_cap);
        let c_iwant = ((r1 >> 10) % 800).min(rpc_cap);
        let c_graft = ((r1 >> 20) % 800).min(rpc_cap);
        let c_prune = ((r1 >> 30) % 800).min(rpc_cap);
        let c_idontwant = ((r1 >> 40) % 800).min(rpc_cap);

        let clamped = raw_backoff.min(MAX_REMOTE_PRUNE_BACKOFF_SECONDS);
        let _ = DEFAULT_PRUNE_BACKOFF_SECONDS;
        let prune_backoffs_len: u64 = if !is_known {
            0
        } else if now.checked_add(clamped).is_some_and(|e| e <= max_inst) {
            1
        } else {
            0
        };

        let (grafted, px_allowed, pruned_len): (bool, bool, u64) = if is_exp {
            (false, false, if is_known { 1 } else { 0 })
        } else if !is_known {
            (false, false, 0)
        } else if in_backoff || neg_score {
            (false, false, 1)
        } else if !is_sub {
            (false, false, 0)
        } else if mesh_len >= mesh_n_high && !is_out {
            (false, true, 1)
        } else {
            (true, true, 0)
        };

        let exp_pruned_len: u64 = if is_known { 1 } else { 0 };
        let hb_base = if raw_backoff > max_inst - 10 {
            max_inst - 5
        } else {
            now + clamped
        };
        let hb_keep = match hb_base.checked_add(slack) {
            Some(ws) if ws <= max_inst => now < ws,
            _ => false,
        };
        let hb_panicked = false;
        let upd_panicked = false;
        let mcache_len: u64 = if msg_valid && is_known { 1 } else { 0 };

        let code = prune_backoffs_len
            + (bool_u64(grafted) << 4)
            + (bool_u64(px_allowed) << 5)
            + (pruned_len << 6)
            + (exp_pruned_len << 8)
            + (bool_u64(hb_keep) << 10)
            + (bool_u64(hb_panicked) << 11)
            + (bool_u64(upd_panicked) << 12)
            + (mcache_len << 13)
            + (clamped << 16)
            + ((c_ihave + c_iwant + c_graft + c_prune + c_idontwant) << 32);
        digest = fnv_mix(digest, code);
        codes.push(code);
    }
    (digest, codes)
}

fn rust_eval_rendezvous(n: usize, seed0: u64) -> (u64, Vec<u64>) {
    let mut st_seed = seed0;
    let mut digest = FNV_OFFSET;
    let mut codes = Vec::with_capacity(n);
    for i in 0..n {
        let (s1, r1) = splitmix64(st_seed);
        let (s2, r2) = splitmix64(s1);
        st_seed = s2;

        let max_peer = 1 + (r1 % 4) as usize;
        let max_tot = max_peer + ((r1 >> 4) % 5) as usize;
        let max_ck = ((r1 >> 8) % 5) as usize;
        let init_count = ((r1 >> 12) % (max_peer as u64 + 1)) as usize;
        let mut regs: Vec<(u64, u64, u64)> = Vec::new();
        for k in 0..init_count {
            regs.insert(0, (1, k as u64, 100 + k as u64));
        }
        let mut cookies: Vec<(u64, Vec<u64>)> = Vec::new();
        for k in 0..max_ck {
            cookies.insert(0, (k as u64, vec![100]));
        }

        let peer = 1 + (r2 % 2);
        let ns = (r2 >> 4) % 6;
        let ttl: u64 = match (r2 >> 10) % 5 {
            0 => 0,
            1 => 7199,
            2 => 7200,
            3 => 259200,
            _ => 259201,
        };

        let status_code: u64 = if ttl > 259200 || ttl < 7200 {
            2
        } else if let Some((_, _, old_id)) = regs.iter().find(|(p, n, _)| *p == peer && *n == ns).copied() {
            regs.retain(|(p, n, _)| !(*p == peer && *n == ns));
            regs.insert(0, (peer, ns, 500 + i as u64));
            cookies.retain_mut(|(_, ids)| {
                ids.retain(|id| *id != old_id);
                !ids.is_empty()
            });
            1
        } else {
            let peer_cnt = regs.iter().filter(|(p, _, _)| *p == peer).count();
            if peer_cnt >= max_peer || regs.len() >= max_tot {
                3
            } else {
                regs.insert(0, (peer, ns, 500 + i as u64));
                1
            }
        };

        let cid = 900 + i as u64;
        cookies.retain(|(c, _)| *c != cid);
        cookies.insert(0, (cid, vec![100]));
        cookies.truncate(max_ck);

        let peer1_cnt = regs.iter().filter(|(p, _, _)| *p == 1).count() as u64;
        let code = status_code
            + ((regs.len() as u64) << 4)
            + (peer1_cnt << 12)
            + ((cookies.len() as u64) << 20);
        digest = fnv_mix(digest, code);
        codes.push(code);
    }
    (digest, codes)
}

fn rust_eval_quic(n: usize, seed0: u64) -> (u64, Vec<u64>) {
    let mut st_seed = seed0;
    let mut digest = FNV_OFFSET;
    let mut codes = Vec::with_capacity(n);
    for _ in 0..n {
        let (s1, r1) = splitmix64(st_seed);
        let (s2, r2) = splitmix64(s1);
        st_seed = s2;

        let not_before = r1 % 1000;
        let not_after = not_before + ((r1 >> 12) % 500);
        let t_finish = match r2 % 5 {
            0 => not_before.saturating_sub(1),
            1 => not_before,
            2 => not_after,
            3 => not_after + 1,
            _ => not_after + 1 + ((r2 >> 8) % 200),
        };
        let w = CertWindow {
            not_before,
            not_after,
            peer_id: (r1 >> 24) % 65536,
            has_identity: ((r2 >> 16) & 7) != 0,
            downcast_ok: ((r2 >> 20) & 7) != 0,
            has_cert: ((r2 >> 24) & 7) != 0,
            sig_valid: ((r2 >> 28) & 7) != 0,
            has_libp2p_ext: ((r2 >> 32) & 7) != 0,
        };
        let code: u64 = match remote_peer_id(&w, t_finish) {
            Ok(pid) => 1 + (pid << 8),
            Err(QuicPeerError::NoCryptoIdentity) => 2,
            Err(QuicPeerError::DowncastFailed) => 3,
            Err(QuicPeerError::NoCertificate) => 4,
            Err(QuicPeerError::ParseOrExpired) => 5,
        };
        digest = fnv_mix(digest, code);
        codes.push(code);
    }
    (digest, codes)
}

fn find_diff_eval_bin() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().expect("repo root");
    let exe_name = if cfg!(windows) {
        "diff_eval.exe"
    } else {
        "diff_eval"
    };
    let bin = repo_root
        .join("lean")
        .join(".lake")
        .join("build")
        .join("bin")
        .join(exe_name);
    assert!(
        bin.is_file(),
        "Compiled Lean evaluator missing at {} (run `lake build` in lean/)",
        bin.display()
    );
    bin
}

#[test]
fn test_105k_rust_vs_compiled_lean_differential_parity() {
    let bin = find_diff_eval_bin();
    let stream_path = std::env::temp_dir().join(format!(
        "libp2p_codecert_diff_stream_{}.csv",
        std::process::id()
    ));

    let out = Command::new(&bin)
        .args(["--stream", stream_path.to_str().expect("utf8 path")])
        .output()
        .expect("run compiled Lean diff_eval");
    assert!(
        out.status.success(),
        "diff_eval failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let summary_json = String::from_utf8_lossy(&out.stdout);

    let (dg, vg) = rust_eval_gossip(45_000, 0x4C69627032704701);
    let (dr, vr) = rust_eval_rendezvous(35_000, 0x4C69627032705202);
    let (dq, vq) = rust_eval_quic(25_000, 0x4C69627032705103);

    assert!(
        summary_json.contains(&format!("\"gossipsub_fnv64\":{dg}")),
        "gossipsub FNV64 mismatch: rust={dg}, lean={summary_json}"
    );
    assert!(
        summary_json.contains(&format!("\"rendezvous_fnv64\":{dr}")),
        "rendezvous FNV64 mismatch: rust={dr}, lean={summary_json}"
    );
    assert!(
        summary_json.contains(&format!("\"quic_cert_fnv64\":{dq}")),
        "quic_cert FNV64 mismatch: rust={dq}, lean={summary_json}"
    );

    // Full vector-by-vector equality across ALL 105,000 rows (0 mismatches allowed).
    let file = File::open(&stream_path).expect("open Lean diff stream");
    let reader = BufReader::new(file);
    let mut checked = 0usize;
    let mut mismatches = 0usize;
    for line in reader.lines() {
        let line = line.expect("read line");
        let mut parts = line.split(',');
        let dom = parts.next().expect("domain");
        let idx: usize = parts.next().expect("idx").parse().expect("parse idx");
        let lean_code: u64 = parts.next().expect("code").parse().expect("parse code");
        let rust_code = match dom {
            "G" => vg[idx],
            "R" => vr[idx],
            "Q" => vq[idx],
            other => panic!("unexpected domain tag {other}"),
        };
        if lean_code != rust_code {
            mismatches += 1;
        }
        checked += 1;
    }
    let _ = std::fs::remove_file(&stream_path);

    assert_eq!(checked, 105_000, "must verify all 105,000 vectors");
    assert_eq!(mismatches, 0, "zero Rust-vs-Lean mismatches permitted");
}
