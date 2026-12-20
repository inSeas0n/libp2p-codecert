"""End-to-end verification test suite for Libp2pCodeCert (Wave 7, T2 Real-Code FV #7)."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import tomllib
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
HARNESS_DIR = REPO_ROOT / "harness"
ARTIFACTS_DIR = REPO_ROOT / "artifacts"

EXPECTED_CONSTELLATION_CORE_SHA256 = (
    "b17074225f7f1801c95fa673a6e5383490ef1e4df7ee68d5443efc2cff6737d0"
)
EXPECTED_UPSTREAM_COMMIT = "7d4a2f52f199c4d4d4b7f75a5e08d85a61aac2a4"
ALLOWED_CODECERT_REPOS = frozenset(
    {"libp2p-codecert", "libcrux-codecert", "wasmtime-codecert"}
)
CODECERT_NAME_RE = re.compile(r"\b[a-z0-9_-]+-codecert\b")
WORKSTATION_PATH_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]{1,2}(?:Users|Antigravity)|AppData[/\\]Local[/\\]Temp)",
    re.IGNORECASE,
)


def _clean_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_constellation_core_vendored_pin() -> None:
    cc_path = LEAN_DIR / "Libp2pCodeCert" / "ConstellationCoreSingle.lean"
    assert cc_path.is_file()
    actual = _sha256(cc_path)
    assert actual == EXPECTED_CONSTELLATION_CORE_SHA256

    pin = json.loads((ARTIFACTS_DIR / "constellation_core_pin.json").read_text("utf-8"))
    assert pin["sha256"] == EXPECTED_CONSTELLATION_CORE_SHA256
    assert pin["source_commit"] == "08a1612"
    assert pin["size_bytes"] == cc_path.stat().st_size


def test_upstream_pin_live_digests() -> None:
    pin = json.loads((ARTIFACTS_DIR / "upstream_pin.json").read_text("utf-8"))
    assert pin["upstream_commit"] == EXPECTED_UPSTREAM_COMMIT
    up_root = REPO_ROOT / "third_party" / "rust-libp2p"
    pinned_files = pin["pinned_files"]
    assert len(pinned_files) >= 10
    for rel, meta in pinned_files.items():
        digest = meta["sha256"]
        assert len(digest) == 64
        if up_root.is_dir():
            fpath = up_root / rel
            assert fpath.is_file(), f"Missing upstream file {rel}"
            assert _sha256(fpath) == digest, f"SHA-256 mismatch on {rel}"


def test_lean_axioms_zero_choice_and_theorem_count() -> None:
    verify_text = (LEAN_DIR / "VerifyAxioms.lean").read_text("utf-8")
    challenge_text = (LEAN_DIR / "Challenge.lean").read_text("utf-8")

    verify_pins = [
        ln for ln in verify_text.splitlines() if ln.strip().startswith("/-- info:")
    ]
    challenge_pins = [
        ln for ln in challenge_text.splitlines() if ln.strip().startswith("/-- info:")
    ]
    assert len(verify_pins) >= 45
    assert len(challenge_pins) >= 45

    for ln in verify_pins + challenge_pins:
        assert "Classical.choice" not in ln, f"Disallowed Classical.choice: {ln}"
        assert "Quot.sound" not in ln, f"Disallowed Quot.sound: {ln}"
        assert "sorryAx" not in ln, f"Disallowed sorryAx: {ln}"
        assert "ofReduceBool" not in ln, f"Disallowed ofReduceBool: {ln}"
        assert (
            "does not depend on any axioms" in ln
            or "depends on axioms: [propext]" in ln
        ), f"Unexpected axiom footprint: {ln}"


def test_negative_controls_all_rejected() -> None:
    neg_files = sorted((LEAN_DIR / "neg").glob("*.lean"))
    assert len(neg_files) >= 10
    for nf in neg_files:
        proc = subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-DwarningAsError=true",
                "-Dwarn.sorry=true",
                str(nf),
            ],
            cwd=str(LEAN_DIR),
            env=_clean_env(),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
        )
        assert proc.returncode != 0, f"Negative control unexpectedly passed: {nf.name}"


def test_t2_hn1_tampered_axiom_rejected_by_challenge() -> None:
    """T2-HN1: Injecting a custom axiom into an imported proof module MUST break Challenge.lean."""
    with tempfile.TemporaryDirectory(prefix="libp2p_t2_hn1_") as td:
        tmp_lean = Path(td) / "lean"
        shutil.copytree(
            LEAN_DIR,
            tmp_lean,
            ignore=shutil.ignore_patterns(".lake", "neg"),
        )
        target = tmp_lean / "Libp2pCodeCert" / "GossipsubProofs.lean"
        orig = target.read_text("utf-8")
        needle = "theorem s1_prune_unknown_topic_no_backoff_growth :"
        assert needle in orig
        injected = (
            "axiom t2_hn1_injected : False\n\n"
            "theorem s1_prune_unknown_topic_no_backoff_growth :\n"
            "    S1_PruneUnknownTopicNoBackoffGrowth handlePrune := by\n"
            "  have _ := t2_hn1_injected\n"
            "  intro st peer topic rawBackoff defB now maxI hunknown\n"
            "  dsimp only [handlePrune]\n"
            "  rw [hunknown]\n"
            "  rfl\n"
        )
        old_block = (
            "theorem s1_prune_unknown_topic_no_backoff_growth :\n"
            "    S1_PruneUnknownTopicNoBackoffGrowth handlePrune := by\n"
            "  intro st peer topic rawBackoff defB now maxI hunknown\n"
            "  dsimp only [handlePrune]\n"
            "  rw [hunknown]\n"
            "  rfl\n"
        )
        assert old_block in orig
        mutated = orig.replace(old_block, injected, 1)
        assert mutated != orig
        target.write_text(mutated, encoding="utf-8", newline="\n")

        # Relax -DwarningAsError on lakefile only for the tampered scratch check? No: Challenge
        # itself rejects the tampered axiom via #guard_msgs even with strict flags!
        proc = subprocess.run(
            ["lake", "build", "Challenge"],
            cwd=str(tmp_lean),
            env=_clean_env(),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )
        combined = proc.stdout + "\n" + proc.stderr
        assert proc.returncode != 0, "Challenge build MUST fail on injected t2_hn1_injected axiom"
        assert "t2_hn1_injected" in combined, f"Expected t2_hn1_injected in error:\n{combined[-800:]}"


def test_dual_tcb_boundary_and_self_test() -> None:
    proc_b = subprocess.run(
        [
            "python",
            str(REPO_ROOT / "scripts" / "trust_audit.py"),
            "boundary",
            str(REPO_ROOT),
            "--max-unverified-ratio",
            "0.05",
        ],
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
    )
    assert proc_b.returncode == 0, proc_b.stdout + proc_b.stderr
    rep = json.loads(proc_b.stdout)
    assert rep["ok"] is True
    assert rep["verdict"] == "PASS_TRUST_BOUNDARY"
    assert rep["beta_audit_percent"] <= 5.0
    assert rep["tier1_over_project_lean_percent"] <= 5.0
    assert rep["counts"]["rust_unsafe_loc"] == 0
    assert rep["counts"]["lean_forbidden_loc"] == 0
    assert rep["counts"]["c_ffi_loc"] == 0
    assert rep["counts"]["stratum5_vendored_canon_loc"] == 1638
    assert rep["packet_utf8_bytes"] <= 8192

    proc_st = subprocess.run(
        [
            "python",
            str(REPO_ROOT / "scripts" / "trust_audit.py"),
            "self-test",
            str(REPO_ROOT),
            "--json",
        ],
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
    )
    assert proc_st.returncode == 0, proc_st.stdout + proc_st.stderr
    st_rep = json.loads(proc_st.stdout)
    assert st_rep["ok"] is True
    names = {c["name"] for c in st_rep["checks"]}
    assert "anti_goodhart_vendor_excluded" in names


def test_rust_harness_forbid_unsafe_zero_aws_lc_and_105k_parity() -> None:
    rs_files = sorted(HARNESS_DIR.rglob("*.rs"))
    rs_files = [p for p in rs_files if "target" not in p.parts]
    assert len(rs_files) >= 5
    for p in rs_files:
        txt = p.read_text("utf-8")
        assert "#![forbid(unsafe_code)]" in txt, f"Missing #![forbid(unsafe_code)] in {p}"

    proc_tree = subprocess.run(
        ["cargo", "tree", "--offline"],
        cwd=str(HARNESS_DIR),
        env=_clean_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
    )
    assert proc_tree.returncode == 0, proc_tree.stderr
    for forbidden in ("aws-lc", "ring v", "openssl", "nasm", "cmake", "bindgen", "cc v"):
        assert forbidden not in proc_tree.stdout.lower(), f"Forbidden dep {forbidden} in cargo tree"

    proc_test = subprocess.run(
        ["cargo", "test", "--offline", "--tests"],
        cwd=str(HARNESS_DIR),
        env=_clean_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=180,
    )
    assert proc_test.returncode == 0, proc_test.stdout + proc_test.stderr
    assert "test_105k_rust_vs_compiled_lean_differential_parity ... ok" in proc_test.stdout


def test_bug_injection_registry_and_cve_reintro_spec_parity() -> None:
    bugs_toml = tomllib.loads((LEAN_DIR / "BugInjection" / "bugs.toml").read_text("utf-8"))
    spec = json.loads((ARTIFACTS_DIR / "cve_reintro_spec.json").read_text("utf-8"))
    assert len(bugs_toml["bug"]) == 9
    assert len(spec["bugs"]) == 9

    for b_toml, b_spec in zip(bugs_toml["bug"], spec["bugs"]):
        assert b_toml["id"] == b_spec["id"]
        assert b_toml["patch"] == b_spec["patch"]
        assert b_toml["lean_disproof_theorem"] == b_spec["lean_disproof_theorem"]
        assert b_toml["witness_token"] == b_spec["expected_witness_token"]
        patch_path = REPO_ROOT / b_spec["patch"]
        assert patch_path.is_file()
        assert _sha256(patch_path) == b_spec["patch_sha256"]


def test_live_audit_seeds_and_hf_rows_contracts() -> None:
    live = json.loads((ARTIFACTS_DIR / "live_audit_report.json").read_text("utf-8"))
    assert live["upstream_commit"] == EXPECTED_UPSTREAM_COMMIT
    assert live["unpatched_live_vulns"] == 0
    assert live["status"] == "CLEAR FOR MANUAL PUBLIC RELEASE"
    assert live["auto_embargo_latched"] is False

    seeds = json.loads((ARTIFACTS_DIR / "codecert_bench_seeds.json").read_text("utf-8"))
    assert seeds["schema_version"] == "1.3"
    assert seeds["network_mode"] == "no-network"
    assert len(seeds["seeds"]) == 4
    seed_rungs = [s["rung"] for s in seeds["seeds"]]
    assert seed_rungs == ["R1", "R2", "R3", "R4"]

    hf_rows = json.loads((ARTIFACTS_DIR / "hf_bug_injection_rows.json").read_text("utf-8"))
    assert len(hf_rows["rows"]) == 9
    required_cols = {
        "bug_id",
        "repo",
        "domain",
        "category",
        "advisory_id",
        "upstream_repo",
        "upstream_commit",
        "rust_target_files",
        "patch_diff",
        "lean_disproof_theorem",
        "lean_file",
        "github_permalink",
        "witness_token",
        "rust_cve_reintro_status",
        "version_doi",
        "license",
    }
    for row in hf_rows["rows"]:
        assert required_cols.issubset(row.keys())
        assert row["repo"] == "libp2p-codecert"
        assert row["rust_cve_reintro_status"] == "PASS_BUG_CAUGHT"


def test_no_machine_paths_or_embargo_leaks() -> None:
    skip_dirs = {".git", ".lake", "target", "third_party", "__pycache__", ".pytest_cache"}
    for root, dirs, files in os.walk(REPO_ROOT):
        dirs[:] = [d for d in dirs if d not in skip_dirs]
        for fn in files:
            p = Path(root) / fn
            if p.suffix.lower() not in {
                ".md",
                ".json",
                ".yaml",
                ".yml",
                ".toml",
                ".cff",
                ".txt",
                ".svg",
                ".lean",
                ".rs",
                ".py",
                ".diff",
            }:
                continue
            rel = p.relative_to(REPO_ROOT).as_posix()
            text = p.read_text("utf-8", errors="replace")
            if rel != "tests/test_libp2p_codecert.py":
                assert not WORKSTATION_PATH_RE.search(text), f"Machine path leak in {rel}"
            found_repos = set(CODECERT_NAME_RE.findall(text.lower()))
            disallowed = found_repos - ALLOWED_CODECERT_REPOS
            assert not disallowed, f"Unauthorized codecert repo mention {disallowed} in {rel}"
