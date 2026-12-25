#!/usr/bin/env python3
"""Red-team, governance, axiom ceiling, leak-free hygiene & report-consistency tests
for LttRiskCert (`arXiv:2110.01052`)."""

from __future__ import annotations

import json
import re
from pathlib import Path

from python.redteam_suite import run_all_redteam
from scripts.channel1_connectome_ltt_audit import run_channel1_audit
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

REPO_ROOT = Path(__file__).resolve().parent.parent

# Split-literal workstation path leak pattern so this test file never triggers self-matches
LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\](?:Us"
    r"ers|Anti"
    r"gravity)|App"
    r"Data[/\\]Local[/\\]Temp)"
)
ALLOWED_PUBLIC_CODECERT_SLUGS = {
    "lttriskcert-frontier",
    "conformalpidcert-frontier",
    "eclosurecert-frontier",
    "libcrux-codecert",
    "wasmtime-codecert",
}


def test_redteam_four_classes_pass() -> None:
    rec = run_all_redteam()
    assert rec["passed"] is True
    assert rec["classes_passed"] == 4
    assert rec["gpu_vram_mib"] == 0


def test_channel1_fallback_audit_strictly_ro() -> None:
    rec = run_channel1_audit(use_fallback=True)
    assert rec["passed"] is True
    assert rec["zero_write_ro"] is True
    assert rec["external_writes"] == 0
    assert rec["gpu_vram_mib"] == 0


def test_dual_tcb_and_20_hard_negative_self_tests() -> None:
    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert rep["passed"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["strata_4_project_owned"]["tier1_ratio"] <= 0.05
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["passed_cases"] == 20


def test_axiom_ceiling_zero_choice_zero_quot_sound() -> None:
    for rel in ("lean/VerifyAxioms.lean", "lean/Challenge.lean"):
        txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
        info_lines = [ln for ln in txt.splitlines() if ln.strip().startswith("/-- info:")]
        assert len(info_lines) >= 60
        for ln in info_lines:
            assert "Classical.choice" not in ln, f"Disallowed axiom in {rel}: {ln}"
            assert "Quot.sound" not in ln, f"Disallowed axiom in {rel}: {ln}"
            assert "sorryAx" not in ln, f"Disallowed sorryAx in {rel}: {ln}"


def test_lowercase_neg_controls_case_sensitive() -> None:
    neg_dir = REPO_ROOT / "lean" / "neg"
    names = sorted(p.name for p in neg_dir.glob("*.lean"))
    assert len(names) == 9
    assert [n for n in names if n.startswith("Neg")] == []
    assert all(n.startswith("neg_") for n in names)


def test_zero_workstation_path_leaks_and_lf_hygiene() -> None:
    skip_dirs = {".git", ".lake", "__pycache__", ".pytest_cache", ".ruff_cache"}
    text_exts = {".lean", ".py", ".json", ".toml", ".yaml", ".yml", ".md", ".txt", ".svg", ".cff"}
    for p in sorted(REPO_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(REPO_ROOT)
        if any(part in skip_dirs for part in rel.parts):
            continue
        if p.suffix not in text_exts:
            continue
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF found in {rel.as_posix()}"
        assert not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {rel.as_posix()}"
        txt = raw.decode("utf-8")
        assert LEAK_RE.search(txt) is None, f"Workstation path leak in {rel.as_posix()}"
        for slug in re.findall(r"\b[a-z0-9_-]+-codecert\b", txt):
            assert slug in ALLOWED_PUBLIC_CODECERT_SLUGS, f"Unlisted slug {slug} in {rel.as_posix()}"


def test_comparator_mirror_and_golden_vector_counts() -> None:
    comp_root = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    comp_mirror = json.loads((REPO_ROOT / "comparator" / "ltt_risk.json").read_text(encoding="utf-8"))
    assert comp_root == comp_mirror
    assert comp_root["permitted_axioms"] == ["propext"]
    assert comp_root["solution_module"] == "LttRiskCert"
    assert len(comp_root["theorem_names"]) == 60

    gv = json.loads((REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8"))
    assert gv["total_vectors"] == 144
    assert len(gv["vectors"]) == 144


def test_report_theorem_names_exist_in_verify_axioms() -> None:
    report_path = REPO_ROOT / "docs" / "REPORT.md"
    if not report_path.is_file():
        return
    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    va_fqns = set(re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", va_txt))
    va_short = {fqn.split(".")[-1] for fqn in va_fqns}
    rep_txt = report_path.read_text(encoding="utf-8")
    for tok in re.findall(r"`(LttRiskCert\.[A-Za-z0-9_.']+)`", rep_txt):
        leaf = tok.split(".")[-1]
        if leaf == "lean" or not leaf[0].islower():
            continue
        if tok.startswith("LttRiskCert.Proofs.") or tok.startswith("LttRiskCert.BugInjection."):
            assert tok in va_fqns or leaf in va_short, f"Unknown theorem in docs/REPORT.md: {tok}"


def test_cross_doc_vector_count_and_no_volatile_fields() -> None:
    for rel in ("README.md", "llms.txt", "docs/REPORT.md", "formalization.yaml"):
        p = REPO_ROOT / rel
        if p.is_file():
            txt = p.read_text(encoding="utf-8")
            assert "144" in txt, f"Expected total_vectors=144 in {rel}"
    va_rep = REPO_ROOT / "artifacts" / "verify_all_report.json"
    if va_rep.is_file():
        data = json.loads(va_rep.read_text(encoding="utf-8"))
        assert "elapsed_sec" not in data
        assert "duration_sec" not in data
        assert data["passed"] is True

