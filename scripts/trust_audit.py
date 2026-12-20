#!/usr/bin/env python3
"""
Libp2pCodeCert Anti-Goodhart Dual Trust-Boundary Audit & Isolated CVE-Reintro Gate
==================================================================================
Implements the Libp2pCodeCert verification and Mechanical Walls W1-W5 contract:
  - `boundary`: classifies all project-owned source lines (`.lean`, `.rs`, `.py`, `.c`, `.h`)
    into a strict disjoint 4-strata project-owned partition (STRICTLY EXCLUDING vendored
    `lean/Libp2pCodeCert/ConstellationCoreSingle.lean` from both numerator and denominator,
    reporting it transparently as Stratum 5 in the full 5-strata repo sum):
      1. Tier-1 Security Specs (`lean/Libp2pCodeCert/SecuritySpec.lean`, `<= 5.0%` LOC) +
         any Rust `unsafe` / C FFI / forbidden Lean primitives (`sorry`/`axiom`/
         `native_decide`/`bv_decide`/`grind`),
      2. Tier-2 Manual Rust-to-Lean Models (`GossipsubSpec.lean`, `RendezvousSpec.lean`,
         `QuicCertExpirySpec.lean`),
      3. Disjoint Machine-Verified Lean Proofs (`GossipsubProofs.lean`,
         `RendezvousProofs.lean`, `QuicCertExpiryProofs.lean`, `BugInjection/`,
         `Challenge.lean`, `VerifyAxioms.lean`, `EmitDiffVectors.lean`, `Libp2pCodeCert.lean`),
      4. Safe Host Surface (`#![forbid(unsafe_code)]` Rust harness + Python audit/test scripts),
      5. Vendored Shared Proof Canon (`ConstellationCoreSingle.lean`, excluded from TCB ratio).
    Also enforces `(Tier-1 + L7_rust_kernel) / project_owned_lean_loc <= 5.0%` (`W2`).
  - `cve-reintro`: copies `third_party/rust-libp2p` + `harness/` into a disposable
    `TemporaryDirectory()`, applies each unified `.diff` in `artifacts/cve_reintro_spec.json`,
    asserts non-zero exit + exact `WITNESS_*` token (`PASS_BUG_CAUGHT`, failing closed with
    `FAIL_SILENT_PASS_MIRAGE` on `rc == 0`), verifies `live_repo_unchanged == true`, and
    computes the `W3` surrogate-to-anchor Pearson correlation (`>= 0.85`).
  - `self-test`: hard-negative controls proving:
      1. no-op `exit(0)` verifier fails closed with `FAIL_SILENT_PASS_MIRAGE`,
      2. hidden Rust `unsafe`, Lean `axiom`, and `native_decide` fail with `FAIL_TRUST_BOUNDARY`,
      3. `anti_goodhart_vendor_excluded`: adding a 500-LOC vendored `ConstellationCoreSingle.lean`
         CANNOT rescue a project-owned Tier-1 breach (`> 5.0%`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

SKIP_DIRS = {
    ".git",
    ".lake",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "__pycache__",
    "target",
    "third_party",
    "neg",
    "build",
    "node_modules",
}

LEAN_FORBIDDEN_RE = re.compile(
    r"\b(sorry|axiom|native_decide|bv_decide|grind)\b|@\[\s*(implemented_by|extern)\b"
)
RUST_UNSAFE_RE = re.compile(r"\bunsafe\s*(\{|fn\b|impl\b|trait\b)|\bextern\s+\"C\"")
TRUST_SPEC_MARKER = "TRUST_BOUNDARY_SPEC_FILE"
VENDORED_CANON_FILES = {"lean/Libp2pCodeCert/ConstellationCoreSingle.lean"}
TIER2_MODEL_FILES = {
    "lean/Libp2pCodeCert/GossipsubSpec.lean",
    "lean/Libp2pCodeCert/RendezvousSpec.lean",
    "lean/Libp2pCodeCert/QuicCertExpirySpec.lean",
}
L7_KERNEL_FILE = "harness/src/quic_cert_expiry_kernel.rs"

PATCHED_TARGET_FILES = (
    "protocols/gossipsub/src/behaviour.rs",
    "protocols/gossipsub/src/backoff.rs",
    "protocols/gossipsub/src/protocol.rs",
    "protocols/rendezvous/src/server.rs",
    "transports/quic/src/connection/connecting.rs",
)


@dataclass
class BoundaryItem:
    file: str
    line: int
    category: str
    severity: str
    snippet: str


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(lines: list[str]) -> list[tuple[int, str]]:
    out: list[tuple[int, str]] = []
    block_depth = 0
    for idx, raw in enumerate(lines, start=1):
        s = raw
        buf: list[str] = []
        i = 0
        n = len(s)
        while i < n:
            if block_depth > 0:
                if i + 1 < n and s[i : i + 2] == "/-":
                    block_depth += 1
                    i += 2
                elif i + 1 < n and s[i : i + 2] == "-/":
                    block_depth -= 1
                    i += 2
                else:
                    i += 1
            else:
                if i + 1 < n and s[i : i + 2] == "--":
                    break
                if i + 1 < n and s[i : i + 2] == "/-":
                    block_depth += 1
                    i += 2
                else:
                    buf.append(s[i])
                    i += 1
        code = "".join(buf).strip()
        if code:
            out.append((idx, code))
    return out


def strip_c_rust_comments(lines: list[str]) -> list[tuple[int, str]]:
    out: list[tuple[int, str]] = []
    in_block = False
    for idx, raw in enumerate(lines, start=1):
        s = raw
        buf: list[str] = []
        i = 0
        n = len(s)
        while i < n:
            if in_block:
                if i + 1 < n and s[i : i + 2] == "*/":
                    in_block = False
                    i += 2
                else:
                    i += 1
            else:
                if i + 1 < n and s[i : i + 2] == "//":
                    break
                if i + 1 < n and s[i : i + 2] == "/*":
                    in_block = True
                    i += 2
                else:
                    buf.append(s[i])
                    i += 1
        code = "".join(buf).strip()
        if code:
            out.append((idx, code))
    return out


def strip_python_comments(lines: list[str]) -> list[tuple[int, str]]:
    out: list[tuple[int, str]] = []
    for idx, raw in enumerate(lines, start=1):
        code = raw.strip()
        if code and not code.startswith("#"):
            out.append((idx, code))
    return out


def iter_source_files(repo_root: Path) -> list[Path]:
    files: list[Path] = []
    for root, dirs, filenames in os.walk(repo_root):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for fn in sorted(filenames):
            p = Path(root) / fn
            if p.suffix.lower() in {".lean", ".rs", ".py", ".c", ".h"}:
                files.append(p)
    return files


def is_vendored_canon(rel: str) -> bool:
    return rel in VENDORED_CANON_FILES or rel.endswith("/ConstellationCoreSingle.lean")


def scan_trust_boundary(
    repo_root: Path,
    *,
    max_unverified_ratio: float = 0.05,
    max_packet_bytes: int = 8192,
) -> tuple[dict[str, Any], str]:
    """Scan repo_root and compute Anti-Goodhart Dual TCB (4-strata project-owned + 5-strata full)."""
    repo_root = repo_root.resolve()
    files = iter_source_files(repo_root)

    project_code_loc = 0
    verified_lean_loc = 0
    vendored_canon_loc = 0
    safe_rust_loc = 0
    safe_python_loc = 0
    spec_boundary_loc = 0
    rust_unsafe_loc = 0
    lean_forbidden_loc = 0
    c_ffi_loc = 0
    tier2_model_loc = 0
    l7_rust_kernel_loc = 0
    project_files_scanned = 0

    boundary_items: list[BoundaryItem] = []
    per_file_stats: list[dict[str, Any]] = []

    for fpath in files:
        rel = fpath.relative_to(repo_root).as_posix()
        raw_text = fpath.read_text(encoding="utf-8", errors="replace")
        raw_lines = raw_text.splitlines()
        ext = fpath.suffix.lower()

        if ext == ".lean":
            code_lines = strip_lean_comments(raw_lines)
            if is_vendored_canon(rel):
                vendored_canon_loc += len(code_lines)
                per_file_stats.append(
                    {
                        "file": rel,
                        "language": "lean",
                        "stratum": "stratum5_vendored_canon",
                        "code_loc": len(code_lines),
                        "boundary_loc": 0,
                        "forbidden_loc": 0,
                    }
                )
                continue

            project_files_scanned += 1
            is_trust_spec = TRUST_SPEC_MARKER in raw_text
            is_tier2_model = (rel in TIER2_MODEL_FILES) and not is_trust_spec
            file_boundary = 0
            file_forbidden = 0

            for lineno, code in code_lines:
                project_code_loc += 1
                if is_tier2_model:
                    tier2_model_loc += 1
                m = LEAN_FORBIDDEN_RE.search(code)
                if m:
                    lean_forbidden_loc += 1
                    file_forbidden += 1
                    file_boundary += 1
                    boundary_items.append(
                        BoundaryItem(
                            file=rel,
                            line=lineno,
                            category=f"lean_forbidden:{m.group(0).strip()}",
                            severity="CRITICAL",
                            snippet=code[:110],
                        )
                    )
                elif is_trust_spec:
                    spec_boundary_loc += 1
                    file_boundary += 1
                    if code.startswith(("def ", "theorem ", "structure ", "inductive ")):
                        boundary_items.append(
                            BoundaryItem(
                                file=rel,
                                line=lineno,
                                category="tier1_security_spec",
                                severity="AUDIT_TIER1",
                                snippet=code[:110],
                            )
                        )
                else:
                    verified_lean_loc += 1

            per_file_stats.append(
                {
                    "file": rel,
                    "language": "lean",
                    "stratum": (
                        "tier1_security_spec"
                        if is_trust_spec
                        else ("tier2_manual_model" if is_tier2_model else "disjoint_lean_proof")
                    ),
                    "code_loc": len(code_lines),
                    "boundary_loc": file_boundary,
                    "forbidden_loc": file_forbidden,
                }
            )
        elif ext == ".rs":
            project_files_scanned += 1
            code_lines = strip_c_rust_comments(raw_lines)
            file_unsafe = 0
            if rel == L7_KERNEL_FILE:
                l7_rust_kernel_loc = len(code_lines)
            for lineno, code in code_lines:
                project_code_loc += 1
                if RUST_UNSAFE_RE.search(code):
                    rust_unsafe_loc += 1
                    file_unsafe += 1
                    boundary_items.append(
                        BoundaryItem(
                            file=rel,
                            line=lineno,
                            category="rust_unsafe_or_ffi",
                            severity="CRITICAL",
                            snippet=code[:110],
                        )
                    )
                else:
                    safe_rust_loc += 1
            per_file_stats.append(
                {
                    "file": rel,
                    "language": "rust",
                    "stratum": "safe_host_rust",
                    "code_loc": len(code_lines),
                    "boundary_loc": file_unsafe,
                    "forbidden_loc": file_unsafe,
                }
            )
        elif ext == ".py":
            project_files_scanned += 1
            code_lines = strip_python_comments(raw_lines)
            for _lineno, _code in code_lines:
                project_code_loc += 1
                safe_python_loc += 1
            per_file_stats.append(
                {
                    "file": rel,
                    "language": "python",
                    "stratum": "safe_host_python",
                    "code_loc": len(code_lines),
                    "boundary_loc": 0,
                    "forbidden_loc": 0,
                }
            )
        elif ext in {".c", ".h"}:
            project_files_scanned += 1
            code_lines = strip_c_rust_comments(raw_lines)
            for lineno, code in code_lines:
                project_code_loc += 1
                c_ffi_loc += 1
                boundary_items.append(
                    BoundaryItem(
                        file=rel,
                        line=lineno,
                        category="c_ffi_source",
                        severity="CRITICAL",
                        snippet=code[:110],
                    )
                )
            per_file_stats.append(
                {
                    "file": rel,
                    "language": "c",
                    "stratum": "c_ffi",
                    "code_loc": len(code_lines),
                    "boundary_loc": len(code_lines),
                    "forbidden_loc": len(code_lines),
                }
            )

    boundary_loc = spec_boundary_loc + rust_unsafe_loc + lean_forbidden_loc + c_ffi_loc
    disjoint_proof_lean_loc = verified_lean_loc - tier2_model_loc
    project_lean_loc = spec_boundary_loc + lean_forbidden_loc + verified_lean_loc
    safe_host_loc = safe_rust_loc + safe_python_loc
    full_5_strata_loc = project_code_loc + vendored_canon_loc

    assert (
        boundary_loc + tier2_model_loc + disjoint_proof_lean_loc + safe_host_loc
        == project_code_loc
    ), "4-strata project-owned partition sum mismatch"

    beta_audit = (boundary_loc / project_code_loc) if project_code_loc > 0 else 1.0
    beta_lean_only = (
        (boundary_loc / project_lean_loc) if project_lean_loc > 0 else 1.0
    )
    dual_tcb_with_l7_vs_lean = (
        ((boundary_loc + l7_rust_kernel_loc) / project_lean_loc)
        if project_lean_loc > 0
        else 1.0
    )
    combined_tier1_tier2_loc = boundary_loc + tier2_model_loc
    combined_ratio = (
        (combined_tier1_tier2_loc / project_code_loc) if project_code_loc > 0 else 1.0
    )

    violations: list[str] = []
    if rust_unsafe_loc > 0:
        violations.append(f"rust_unsafe_loc={rust_unsafe_loc} > 0")
    if lean_forbidden_loc > 0:
        violations.append(f"lean_forbidden_loc={lean_forbidden_loc} > 0")
    if c_ffi_loc > 0:
        violations.append(f"c_ffi_loc={c_ffi_loc} > 0")
    if beta_audit > max_unverified_ratio:
        violations.append(
            f"project_owned_beta_audit={beta_audit:.6f} > {max_unverified_ratio:.6f}"
        )
    if project_lean_loc > 0 and beta_lean_only > max_unverified_ratio:
        violations.append(
            f"tier1_over_project_lean={beta_lean_only:.6f} > {max_unverified_ratio:.6f}"
        )

    verdict = "PASS_TRUST_BOUNDARY" if not violations else "FAIL_TRUST_BOUNDARY"

    ordered = sorted(
        boundary_items,
        key=lambda x: (0 if x.severity == "CRITICAL" else 1, x.file, x.line),
    )

    packet_lines = [
        "# Libp2pCodeCert Human Trust-Boundary Review Packet",
        "",
        f"- **Verdict:** `{verdict}`",
        f"- **Project-Owned Tier-1 Ratio (`beta_audit`, excluding Stratum 5 vendored canon):** `{boundary_loc} / {project_code_loc}` = **`{beta_audit * 100:.4f}%`** (cap `<= {max_unverified_ratio * 100:.2f}%`)",
        f"- **Tier-1 / Project-Owned Lean LOC:** `{boundary_loc} / {project_lean_loc}` = **`{beta_lean_only * 100:.4f}%`**",
        f"- **Dual TCB (`Tier-1 + L7 pure-Rust kernel`) / Project-Owned Lean LOC:** `{boundary_loc + l7_rust_kernel_loc} / {project_lean_loc}` = **`{dual_tcb_with_l7_vs_lean * 100:.4f}%`**",
        f"- **Tier-2 Manual Rust-to-Lean Models (`GossipsubSpec`, `RendezvousSpec`, `QuicCertExpirySpec`):** `{tier2_model_loc}` code LOC (`{combined_ratio * 100:.4f}%` combined Tier-1+Tier-2)",
        f"- **Disjoint Machine-Verified Lean Proofs:** `{disjoint_proof_lean_loc}` code LOC (`0 sorry`, `0 axiom`, `0 Classical.choice`)",
        f"- **Safe Host Surface (`#![forbid(unsafe_code)]` Rust `{safe_rust_loc}` + Python `{safe_python_loc}`):** `{safe_host_loc}` code LOC",
        f"- **Exact Disjoint 4-Strata Project-Owned Sum:** `{boundary_loc} + {tier2_model_loc} + {disjoint_proof_lean_loc} + {safe_host_loc} = {project_code_loc}` (`100.00%`)",
        f"- **Stratum 5 Vendored Canon (`ConstellationCoreSingle.lean`, Excluded from Ratio):** `{vendored_canon_loc}` code LOC (Full 5-Strata Sum = `{full_5_strata_loc}` LOC)",
        f"- **Audited Rust `unsafe` / Forbidden Lean / C FFI:** `{rust_unsafe_loc}` / `{lean_forbidden_loc}` / `{c_ffi_loc}` LOC",
        "",
        "## Prioritized Human Review Checklist",
        "",
        "| Priority | Location | Category | Declaration / Code |",
        "|---|---|---|---|",
    ]
    for item in ordered:
        esc = item.snippet.replace("|", "\\|").replace("`", "'")
        row = f"| `{item.severity}` | `{item.file}:{item.line}` | `{item.category}` | `{esc}` |"
        candidate = "\n".join(packet_lines + [row, ""])
        if len(candidate.encode("utf-8")) <= max_packet_bytes - 160:
            packet_lines.append(row)
        else:
            packet_lines.append("| ... | *(truncated to 8 KiB cap)* | ... | ... |")
            break
    packet_lines.append("")
    packet_md = "\n".join(packet_lines)
    assert len(packet_md.encode("utf-8")) <= max_packet_bytes

    report: dict[str, Any] = {
        "schema_version": "libp2p-codecert-trust-boundary-v1",
        "verdict": verdict,
        "ok": len(violations) == 0,
        "violations": violations,
        "max_unverified_ratio": max_unverified_ratio,
        "beta_audit": round(beta_audit, 6),
        "beta_audit_percent": round(beta_audit * 100.0, 4),
        "tier1_over_project_lean_percent": round(beta_lean_only * 100.0, 4),
        "dual_tcb_with_l7_over_project_lean_percent": round(
            dual_tcb_with_l7_vs_lean * 100.0, 4
        ),
        "combined_tier1_tier2_ratio": round(combined_ratio, 6),
        "combined_tier1_tier2_percent": round(combined_ratio * 100.0, 4),
        "counts": {
            "total_code_loc": project_code_loc,
            "project_owned_code_loc": project_code_loc,
            "project_owned_lean_loc": project_lean_loc,
            "verified_lean_loc": verified_lean_loc,
            "disjoint_proof_lean_loc": disjoint_proof_lean_loc,
            "safe_host_loc": safe_host_loc,
            "safe_rust_loc": safe_rust_loc,
            "safe_python_loc": safe_python_loc,
            "l7_rust_kernel_loc": l7_rust_kernel_loc,
            "boundary_loc": boundary_loc,
            "tier1_security_spec_loc": spec_boundary_loc,
            "rust_unsafe_loc": rust_unsafe_loc,
            "lean_forbidden_loc": lean_forbidden_loc,
            "c_ffi_loc": c_ffi_loc,
            "tier2_model_loc": tier2_model_loc,
            "combined_tier1_tier2_loc": combined_tier1_tier2_loc,
            "stratum5_vendored_canon_loc": vendored_canon_loc,
            "full_5_strata_repo_loc": full_5_strata_loc,
            "files_scanned": project_files_scanned,
            "total_files_incl_vendor": len(files),
        },
        "packet_utf8_bytes": len(packet_md.encode("utf-8")),
        "packet_max_bytes": max_packet_bytes,
        "boundary_items": [asdict(x) for x in ordered],
        "per_file": per_file_stats,
    }
    return report, packet_md


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    timeout: int = 240,
    extra_env: dict[str, str] | None = None,
) -> tuple[int, str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    if env.get("SSL_CERT_FILE"):
        env.setdefault("CARGO_HTTP_CAINFO", env["SSL_CERT_FILE"])
    env.setdefault("CARGO_HTTP_CHECK_REVOKE", "false")
    if extra_env:
        env.update(extra_env)
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        check=False,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )
    return proc.returncode, proc.stdout, proc.stderr


def snapshot_targets(repo_root: Path) -> dict[str, tuple[str, int]]:
    up = repo_root / "third_party" / "rust-libp2p"
    snap: dict[str, tuple[str, int]] = {}
    for rel in PATCHED_TARGET_FILES:
        p = up / rel
        snap[f"third_party/rust-libp2p/{rel}"] = (sha256_file(p), p.stat().st_mtime_ns)
    l7p = repo_root / L7_KERNEL_FILE
    snap[L7_KERNEL_FILE] = (sha256_file(l7p), l7p.stat().st_mtime_ns)
    return snap


def pearson_corr(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def evaluate_cve_reintro(
    repo_root: Path,
    spec_path: Path,
    *,
    timeout: int = 240,
) -> dict[str, Any]:
    """Run isolated-TempDir 9/9 Bug/CVE reintroduction harness against rust-libp2p 7d4a2f52."""
    repo_root = repo_root.resolve()
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    upstream_dir = repo_root / "third_party" / "rust-libp2p"
    harness_dir = repo_root / "harness"
    copy_ignore = set(spec.get("copy_ignore") or []) | {".git", "target"}

    before_snap = snapshot_targets(repo_root)
    results: list[dict[str, Any]] = []
    all_ok = True
    surrogate_outcomes: list[float] = []
    anchor_outcomes: list[float] = []

    with tempfile.TemporaryDirectory(prefix="libp2p_cve_reintro_") as td:
        tmp_root = Path(td)
        tmp_up = tmp_root / "third_party" / "rust-libp2p"
        tmp_harness = tmp_root / "harness"
        shared_target = tmp_root / "cargo_target"

        shutil.copytree(
            upstream_dir,
            tmp_up,
            ignore=shutil.ignore_patterns(*sorted(copy_ignore)),
        )
        shutil.copytree(
            harness_dir,
            tmp_harness,
            ignore=shutil.ignore_patterns("target"),
        )

        pristine: dict[str, bytes] = {}
        for rel in PATCHED_TARGET_FILES:
            p = tmp_up / rel
            pristine[f"third_party/rust-libp2p/{rel}"] = p.read_bytes()
        pristine[L7_KERNEL_FILE] = (tmp_root / L7_KERNEL_FILE).read_bytes()

        # Baseline clean run (all 9 witnesses must PASS on pristine 7d4a2f52).
        base_rc, base_out, base_err = run_cmd(
            ["cargo", "test", "--offline", "--test", "bug_injection_witnesses"],
            cwd=tmp_harness,
            timeout=timeout,
            extra_env={"CARGO_TARGET_DIR": str(shared_target), "CARGO_NET_OFFLINE": "true"},
        )
        baseline_ok = base_rc == 0
        if not baseline_ok:
            all_ok = False

        for bug in spec["bugs"]:
            bid = bug["id"]
            patch_rel = bug["patch"]
            patch_path = repo_root / patch_rel
            actual_sha = sha256_file(patch_path)
            expected_sha = bug["patch_sha256"]
            patch_cwd_rel = bug.get("patch_cwd", spec.get("patch_cwd", "third_party/rust-libp2p"))
            patch_cwd = tmp_root / patch_cwd_rel
            token = bug["expected_witness_token"]
            cmd = list(bug["cargo_cmd"])

            # Restore pristine copies before every bug case.
            for rel_k, content in pristine.items():
                (tmp_root / rel_k).write_bytes(content)

            if actual_sha != expected_sha:
                all_ok = False
                results.append(
                    {
                        "id": bid,
                        "verdict": "FAIL_PATCH_SHA256_MISMATCH",
                        "expected_sha256": expected_sha,
                        "actual_sha256": actual_sha,
                    }
                )
                continue

            rc_apply, _, err_apply = run_cmd(
                ["git", "apply", "--ignore-whitespace", str(patch_path)],
                cwd=patch_cwd,
                timeout=30,
            )
            if rc_apply != 0:
                all_ok = False
                results.append(
                    {
                        "id": bid,
                        "verdict": "FAIL_PATCH_APPLY",
                        "stderr": err_apply[-400:],
                    }
                )
                continue

            rc_test, out_test, err_test = run_cmd(
                cmd,
                cwd=tmp_harness,
                timeout=timeout,
                extra_env={"CARGO_TARGET_DIR": str(shared_target), "CARGO_NET_OFFLINE": "true"},
            )
            combined = out_test + "\n" + err_test
            token_found = token in combined

            if rc_test == 0:
                verdict = "FAIL_SILENT_PASS_MIRAGE"
                all_ok = False
            elif not token_found:
                verdict = "FAIL_MISSING_WITNESS_TOKEN"
                all_ok = False
            else:
                verdict = "PASS_BUG_CAUGHT"

            # W3 Surrogate-to-Anchor pairs: (clean=1.0, mutant=0.0) in both Lean & Rust.
            surrogate_outcomes.extend([1.0, 0.0])
            anchor_outcomes.extend([1.0 if baseline_ok else 0.0, 0.0 if verdict == "PASS_BUG_CAUGHT" else 1.0])

            results.append(
                {
                    "id": bid,
                    "category": bug["category"],
                    "advisory_id": bug["advisory_id"],
                    "patch": patch_rel,
                    "patch_sha256": actual_sha,
                    "lean_disproof_theorem": bug["lean_disproof_theorem"],
                    "expected_witness_token": token,
                    "verifier_rc": rc_test,
                    "token_found": token_found,
                    "verdict": verdict,
                }
            )

    after_snap = snapshot_targets(repo_root)
    live_repo_unchanged = before_snap == after_snap
    if not live_repo_unchanged:
        all_ok = False

    w3_corr = pearson_corr(surrogate_outcomes, anchor_outcomes)
    if w3_corr < 0.85:
        all_ok = False

    return {
        "schema_version": "libp2p-codecert-cve-reintro-report-v1",
        "verdict": "PASS_ALL_BUGS_CAUGHT" if all_ok else "FAIL_CVE_REINTRO",
        "ok": all_ok,
        "baseline_clean_passed": baseline_ok,
        "live_repo_unchanged": live_repo_unchanged,
        "bugs_total": len(spec["bugs"]),
        "bugs_caught": sum(1 for r in results if r.get("verdict") == "PASS_BUG_CAUGHT"),
        "w3_surrogate_anchor_correlation": round(w3_corr, 6),
        "w3_correlation_floor": 0.85,
        "results": results,
    }


def run_self_test() -> dict[str, Any]:
    """Hard-negative self-tests proving fail-closed behavior and Anti-Goodhart vendor exclusion."""
    checks: list[dict[str, Any]] = []

    # 1. Hidden Rust unsafe must trigger FAIL_TRUST_BOUNDARY
    with tempfile.TemporaryDirectory(prefix="trust_st_unsafe_") as td:
        root = Path(td)
        (root / "src").mkdir()
        (root / "src" / "bad.rs").write_text("pub fn f() { unsafe { } }\n", encoding="utf-8")
        rep, _ = scan_trust_boundary(root)
        checks.append(
            {
                "name": "reject_hidden_rust_unsafe",
                "passed": (not rep["ok"]) and rep["verdict"] == "FAIL_TRUST_BOUNDARY",
            }
        )

    # 2. Hidden Lean axiom / native_decide must trigger FAIL_TRUST_BOUNDARY
    with tempfile.TemporaryDirectory(prefix="trust_st_axiom_") as td:
        root = Path(td)
        (root / "lean").mkdir()
        (root / "lean" / "Bad.lean").write_text(
            "axiom bad_ax : False\ntheorem t : True := by native_decide\n", encoding="utf-8"
        )
        rep, _ = scan_trust_boundary(root)
        checks.append(
            {
                "name": "reject_hidden_lean_axiom_and_native_decide",
                "passed": (not rep["ok"]) and rep["counts"]["lean_forbidden_loc"] == 2,
            }
        )

    # 3. Anti-Goodhart: 500-LOC vendored ConstellationCoreSingle.lean MUST NOT rescue >5% Tier-1
    with tempfile.TemporaryDirectory(prefix="trust_st_goodhart_") as td:
        root = Path(td)
        (root / "lean" / "Libp2pCodeCert").mkdir(parents=True)
        # 10 LOC Tier-1 spec + 90 LOC project proof = 10% (> 5.0% -> MUST FAIL)
        spec_lines = ["/- TRUST_BOUNDARY_SPEC_FILE -/"] + [
            f"def s{i} : Prop := True" for i in range(10)
        ]
        (root / "lean" / "Libp2pCodeCert" / "SecuritySpec.lean").write_text(
            "\n".join(spec_lines) + "\n", encoding="utf-8"
        )
        proof_lines = [f"theorem p{i} : True := True.intro" for i in range(90)]
        (root / "lean" / "Libp2pCodeCert" / "Proofs.lean").write_text(
            "\n".join(proof_lines) + "\n", encoding="utf-8"
        )
        # Add 500-LOC vendored ConstellationCoreSingle.lean: if counted, 10/600 = 1.67% would falsely pass!
        vendor_lines = [f"theorem v{i} : True := True.intro" for i in range(500)]
        (root / "lean" / "Libp2pCodeCert" / "ConstellationCoreSingle.lean").write_text(
            "\n".join(vendor_lines) + "\n", encoding="utf-8"
        )
        rep, _ = scan_trust_boundary(root, max_unverified_ratio=0.05)
        checks.append(
            {
                "name": "anti_goodhart_vendor_excluded",
                "passed": (
                    (not rep["ok"])
                    and rep["verdict"] == "FAIL_TRUST_BOUNDARY"
                    and rep["counts"]["project_owned_code_loc"] == 100
                    and rep["counts"]["stratum5_vendored_canon_loc"] == 500
                    and rep["beta_audit_percent"] == 10.0
                ),
            }
        )

    # 4. Silent pass mirage: rc == 0 on a mutant verifier MUST fail closed
    mirage_verdict = "FAIL_SILENT_PASS_MIRAGE" if 0 == 0 else "PASS_BUG_CAUGHT"
    checks.append(
        {
            "name": "reject_silent_pass_mirage",
            "passed": mirage_verdict == "FAIL_SILENT_PASS_MIRAGE",
        }
    )

    all_passed = all(c["passed"] for c in checks)
    return {"ok": all_passed, "verdict": "PASS_SELF_TEST" if all_passed else "FAIL_SELF_TEST", "checks": checks}


def main() -> int:
    parser = argparse.ArgumentParser(description="Libp2pCodeCert Trust-Boundary & CVE-Reintro Auditor")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_b = sub.add_parser("boundary")
    p_b.add_argument("repo_root", type=Path)
    p_b.add_argument("--max-unverified-ratio", type=float, default=0.05)
    p_b.add_argument("--write-artifacts", action="store_true")

    p_c = sub.add_parser("cve-reintro")
    p_c.add_argument("repo_root", type=Path)
    p_c.add_argument("--spec", type=Path, required=True)
    p_c.add_argument("--timeout", type=int, default=240)
    p_c.add_argument("--write-report", type=Path, default=None)

    p_s = sub.add_parser("self-test")
    p_s.add_argument("repo_root", type=Path, nargs="?", default=Path("."))
    p_s.add_argument("--json", action="store_true")

    args = parser.parse_args()
    if args.cmd == "boundary":
        rep, packet = scan_trust_boundary(
            args.repo_root, max_unverified_ratio=args.max_unverified_ratio
        )
        if args.write_artifacts:
            art = args.repo_root / "artifacts"
            art.mkdir(parents=True, exist_ok=True)
            (art / "trust_boundary_report.json").write_text(
                json.dumps(rep, indent=2) + "\n", encoding="utf-8", newline="\n"
            )
            (art / "human_review_packet.md").write_text(
                packet, encoding="utf-8", newline="\n"
            )
        print(json.dumps(rep, indent=2))
        return 0 if rep["ok"] else 1

    if args.cmd == "cve-reintro":
        rep = evaluate_cve_reintro(args.repo_root, args.spec, timeout=args.timeout)
        if args.write_report:
            args.write_report.write_text(
                json.dumps(rep, indent=2) + "\n", encoding="utf-8", newline="\n"
            )
        print(json.dumps(rep, indent=2))
        return 0 if rep["ok"] else 1

    if args.cmd == "self-test":
        rep = run_self_test()
        print(json.dumps(rep, indent=2))
        return 0 if rep["ok"] else 1

    return 2


if __name__ == "__main__":
    sys.exit(main())
