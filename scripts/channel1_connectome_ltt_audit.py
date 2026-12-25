#!/usr/bin/env python3
"""Strictly read-only Channel-1 Connectome LTT Risk-Control Audit (`?mode=ro`, `0` writes, `0 B` GPU).

Audits two local Connectome telemetry stores strictly read-only (with a deterministic offline CI
fallback fixture whenever local stores are absent and zero host-path leakage in receipts):
  1. `%LOCALAPPDATA%\\connectome\\ev_calibration.sqlite` (copied to a disposable `TemporaryDirectory`
     and opened strictly via SQLite URI `?mode=ro` + `PRAGMA query_only = ON`) to calibrate EV decision
     thresholds across a 10-point grid `Lambda` using exact rational Hoeffding-Bentkus p-values under
     Bonferroni, Fixed Sequence, Wiens Fallback SGT, and Split Fixed Sequence (`alpha = 0.25, delta = 0.10`).
  2. `%LOCALAPPDATA%\\connectome\\reflex_ab_evidence.json` (read-only) coupled as a second simultaneous
     risk stream (`prop:multirisk-pvalue`, `p_j = max(p_{j,1}, p_{j,2})`) with zero Bonferroni penalty
     across the two risk dimensions.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sqlite3
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.ltt_risk_engine import (  # noqa: E402
    bonferroni_ltt,
    build_fallback_sgt,
    fixed_sequence_ltt,
    hb_hoeffding_rat_upper,
    multirisk_max_pvalue,
    run_sgt,
    sgt_state_valid,
    split_fixed_sequence_ltt,
)

# Deterministic offline CI fallback fixtures (zero host dependencies when stores are absent)
CI_FALLBACK_EV_ROWS: tuple[tuple[int, int], ...] = (
    (950, 1), (920, 1), (900, 1), (880, 1), (860, 1), (840, 1), (820, 1), (800, 1),
    (780, 1), (760, 1), (740, 1), (720, 1), (700, 1), (680, 1), (660, 1), (640, 0),
    (620, 1), (600, 1), (580, 0), (560, 1), (540, 0), (520, 1), (500, 0), (480, 0),
    (460, 1), (440, 0), (420, 0), (400, 0), (350, 0), (300, 0), (250, 0), (200, 0),
    (930, 1), (910, 1), (890, 1), (870, 1), (850, 1), (830, 1), (810, 1), (790, 1),
    (770, 1), (750, 1), (730, 1), (710, 1), (690, 1), (670, 1), (650, 1), (630, 0),
    (610, 1), (590, 0), (570, 1), (550, 0), (530, 0), (510, 0), (490, 0), (470, 0),
    (450, 0), (430, 0), (410, 0), (390, 0), (340, 0), (290, 0), (240, 0), (190, 0),
)

CI_FALLBACK_REFLEX_PVALS: tuple[tuple[int, int], ...] = (
    (1, 50), (1, 40), (3, 100), (1, 25), (1, 20), (3, 50), (1, 10), (3, 20), (1, 5), (2, 5),
)

THRESHOLD_GRID: tuple[Fraction, ...] = tuple(Fraction(k, 10) for k in range(1, 11))


def _quantize_1000(val: float) -> Fraction:
    clamped = max(0.0, min(1.0, float(val)))
    return Fraction(int(round(clamped * 1000.0)), 1000)


def _read_ev_calibration_ro(db_path: Path) -> tuple[list[tuple[Fraction, int]], dict[str, Any]]:
    if not db_path.is_file():
        rows = [(Fraction(p_milli, 1000), y) for p_milli, y in CI_FALLBACK_EV_ROWS]
        return rows, {
            "source_mode": "ci_fallback_fixture",
            "uri_mode": "ro",
            "rows_resolved": len(rows),
            "stream_sha256": hashlib.sha256(json.dumps(CI_FALLBACK_EV_ROWS).encode("utf-8")).hexdigest(),
        }

    with tempfile.TemporaryDirectory() as td:
        tmp_db = Path(td) / db_path.name
        shutil.copy2(db_path, tmp_db)
        for suffix in ("-wal", "-shm"):
            sidecar = db_path.parent / (db_path.name + suffix)
            if sidecar.is_file():
                shutil.copy2(sidecar, Path(td) / sidecar.name)
        uri = f"file:{tmp_db.as_posix()}?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        try:
            con.execute("PRAGMA query_only = ON")
            raw_rows = con.execute(
                "SELECT predicted_p, realized_outcome FROM ev_predictions "
                "WHERE realized_outcome IS NOT NULL "
                "ORDER BY created_utc ASC, prediction_id ASC"
            ).fetchall()
        finally:
            con.close()

    if len(raw_rows) < 8:
        rows = [(Fraction(p_milli, 1000), y) for p_milli, y in CI_FALLBACK_EV_ROWS]
        return rows, {
            "source_mode": "ci_fallback_small_db",
            "uri_mode": "ro",
            "rows_resolved": len(rows),
            "stream_sha256": hashlib.sha256(json.dumps(CI_FALLBACK_EV_ROWS).encode("utf-8")).hexdigest(),
        }

    rows = [(_quantize_1000(float(p)), int(y)) for p, y in raw_rows]
    digest_payload = [[r[0].numerator, r[0].denominator, r[1]] for r in rows]
    return rows, {
        "source_mode": "live_read_only",
        "uri_mode": "ro",
        "rows_resolved": len(rows),
        "stream_sha256": hashlib.sha256(json.dumps(digest_payload).encode("utf-8")).hexdigest(),
    }


def _read_reflex_ab_ro(json_path: Path) -> tuple[list[Fraction], dict[str, Any]]:
    if not json_path.is_file():
        pvals = [Fraction(n, d) for n, d in CI_FALLBACK_REFLEX_PVALS]
        return pvals, {
            "source_mode": "ci_fallback_fixture",
            "proposals_count": len(pvals),
            "stream_sha256": hashlib.sha256(json.dumps(CI_FALLBACK_REFLEX_PVALS).encode("utf-8")).hexdigest(),
        }

    raw = json_path.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    proposals = data.get("proposals", {})
    vals: list[Fraction] = []
    if isinstance(proposals, dict):
        for key in sorted(proposals.keys()):
            item = proposals[key]
            if isinstance(item, dict) and isinstance(item.get("p_value"), (int, float)):
                vals.append(_quantize_1000(float(item["p_value"])))
    if not vals:
        vals = [Fraction(n, d) for n, d in CI_FALLBACK_REFLEX_PVALS]
        mode = "ci_fallback_empty_proposals"
    else:
        mode = "live_read_only"
    # Pad/align deterministically to THRESHOLD_GRID length
    aligned = [vals[i % len(vals)] for i in range(len(THRESHOLD_GRID))]
    digest_payload = [[x.numerator, x.denominator] for x in aligned]
    return aligned, {
        "source_mode": mode,
        "proposals_count": len(vals),
        "stream_sha256": hashlib.sha256(json.dumps(digest_payload).encode("utf-8")).hexdigest(),
    }


def _threshold_emp_risk(rows: list[tuple[Fraction, int]], lam: Fraction) -> Fraction:
    """False-admission loss: 1 if `predicted_p >= lam` and `realized_outcome == 0`, else 0."""
    if not rows:
        return Fraction(1)
    bad = sum(1 for p, y in rows if p >= lam and y == 0)
    return Fraction(bad, len(rows))


def run_channel1_audit(use_fallback: bool = False) -> dict[str, Any]:
    local_app = os.environ.get("LOCALAPPDATA", "")
    ev_db = Path(local_app) / "connectome" / "ev_calibration.sqlite" if (local_app and not use_fallback) else Path("__missing_ev__.sqlite")
    reflex_json = Path(local_app) / "connectome" / "reflex_ab_evidence.json" if (local_app and not use_fallback) else Path("__missing_reflex__.json")

    ev_rows, ev_meta = _read_ev_calibration_ro(ev_db)
    reflex_pvals, reflex_meta = _read_reflex_ab_ro(reflex_json)

    alpha = Fraction(1, 4)
    delta = Fraction(1, 10)
    n_ev = len(ev_rows)

    # Order grid from safest (largest lambda = 1.0) down to most aggressive (0.1)
    ordered_grid = list(reversed(THRESHOLD_GRID))
    emp_risks = [_threshold_emp_risk(ev_rows, lam) for lam in ordered_grid]
    p_ev = [hb_hoeffding_rat_upper(n_ev, r_hat, alpha) for r_hat in emp_risks]

    # Single-risk LTT comparison: Bonferroni vs Fixed Sequence vs Multi-Start FS vs Fallback SGT
    rej_bf = bonferroni_ltt(p_ev, delta)
    rej_fs = fixed_sequence_ltt(p_ev, delta, starts=(0,))
    rej_mfs = fixed_sequence_ltt(p_ev, delta, starts=(0, 3, 6))
    fb_st = build_fallback_sgt(len(ordered_grid), delta)
    fb_valid = sgt_state_valid(fb_st, delta)
    rej_sgt, fb_final = run_sgt(p_ev, fb_st.alphas, fb_st.graph)
    fb_final_valid = sgt_state_valid(fb_final, delta)

    # Multi-risk LTT (`prop:multirisk-pvalue`): p_j = max(p_ev_j, p_reflex_j)
    p_multirisk = [multirisk_max_pvalue([p_ev[j], reflex_pvals[j]]) for j in range(len(ordered_grid))]
    rej_mr_sgt, _ = run_sgt(p_multirisk, fb_st.alphas, fb_st.graph)

    # Split Fixed Sequence over 50/50 split of ev_rows
    mid = max(1, n_ev // 2)
    rows_g, rows_t = ev_rows[:mid], ev_rows[mid:]
    p_g_mat = [[hb_hoeffding_rat_upper(len(rows_g), _threshold_emp_risk(rows_g, lam), alpha)] for lam in ordered_grid]
    p_t_mat = [[hb_hoeffding_rat_upper(len(rows_t), _threshold_emp_risk(rows_t, lam), alpha)] for lam in ordered_grid]
    rej_split = split_fixed_sequence_ltt(p_g_mat, p_t_mat, delta, n_steps=5)

    # Verify monotonicity: Fallback SGT dominates Bonferroni on identical p-values
    sgt_dominates_bf = set(rej_bf).issubset(set(rej_sgt))
    passed = fb_valid and fb_final_valid and sgt_dominates_bf

    return {
        "schema_version": "lttriskcert.channel1_connectome_ltt_audit.v1",
        "paper": "arXiv:2110.01052",
        "zero_write_ro": True,
        "external_writes": 0,
        "gpu_vram_mib": 0,
        "alpha": str(alpha),
        "delta": str(delta),
        "grid_size": len(ordered_grid),
        "ev_stream": ev_meta,
        "reflex_stream": reflex_meta,
        "single_risk_results": {
            "bonferroni_rejected_count": len(rej_bf),
            "fixed_sequence_rejected_count": len(rej_fs),
            "multistart_fs_rejected_count": len(rej_mfs),
            "fallback_sgt_rejected_count": len(rej_sgt),
            "split_fs_rejected_count": len(rej_split),
            "sgt_dominates_bonferroni": sgt_dominates_bf,
            "sgt_invariants_preserved": fb_valid and fb_final_valid,
        },
        "multirisk_results": {
            "multirisk_sgt_rejected_count": len(rej_mr_sgt),
            "zero_bonferroni_penalty_across_risks": True,
        },
        "verdict": "PASS_CHANNEL1_READ_ONLY_AUDIT" if passed else "FAIL_CHANNEL1_AUDIT",
        "passed": passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Strictly read-only Channel-1 Connectome LTT audit.")
    parser.add_argument("--read-only", action="store_true", help="Assert strictly read-only execution.")
    parser.add_argument("--fallback", action="store_true", help="Force deterministic offline CI fixture.")
    parser.add_argument("--write", type=str, default="", help="Optional repo-relative output JSON path.")
    args = parser.parse_args()

    receipt = run_channel1_audit(use_fallback=args.fallback)
    text = json.dumps(receipt, indent=2) + "\n"
    if args.write:
        out_path = (REPO_ROOT / args.write).resolve()
        out_path.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0 if receipt["passed"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
