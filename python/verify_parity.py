#!/usr/bin/env python3
"""Bit-exact Lean-to-Python golden-vector parity verifier for LttRiskCert (`arXiv:2110.01052`).

Verifies all 144 Lean-emitted vectors (`artifacts/golden_vectors.json`) against the stdlib-only
exact rational engine (`python/ltt_risk_engine.py`) with `r = 1.0`, `max_abs_drift = 0.0`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.ltt_risk_engine import (  # noqa: E402
    SgtState,
    bonferroni_ltt,
    clamped_emp_risk,
    fixed_sequence_ltt,
    frac_from_pair,
    hamming_inflow,
    hb_hoeffding_rat_upper,
    hb_pinsker_kl,
    hb_unclamped_pinsker_buggy,
    multirisk_max_pvalue,
    multirisk_min_pvalue_buggy,
    naive_half_split_inflow,
    pair_from_frac,
    rcp_holds,
    sgt_step,
    uniform_ucb_value,
)


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 2:
        return 1.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 and dy == 0.0:
        return 1.0
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def _eval_vector(vec: dict[str, Any]) -> tuple[bool, dict[str, Any], list[tuple[Fraction, Fraction]]]:
    fam = str(vec["family"])
    p = vec["params"]
    exp = vec["expected_output"]
    scalar_pairs: list[tuple[Fraction, Fraction]] = []

    if fam == "F1_master_ltt_rcp":
        delta = frac_from_pair(p["delta"])
        fwer = frac_from_pair(p["fwer"])
        holds, rcp_prob, target = rcp_holds(fwer, delta)
        actual = {
            "rcp_holds": holds,
            "rcp_prob": pair_from_frac(rcp_prob),
            "target_prob": pair_from_frac(target),
        }
        scalar_pairs.append((frac_from_pair(exp["rcp_prob"]), rcp_prob))
        scalar_pairs.append((frac_from_pair(exp["target_prob"]), target))
        return (holds, actual, scalar_pairs)

    if fam == "F2_multirisk_max_pvalue":
        ps = [frac_from_pair(x) for x in p["p_risks"]]
        u = frac_from_pair(p["u"])
        p_max = multirisk_max_pvalue(ps)
        p_min = multirisk_min_pvalue_buggy(ps)
        ok = p_max <= u
        actual = {
            "max_reject": ok,
            "p_max": pair_from_frac(p_max),
            "p_min": pair_from_frac(p_min),
            "buggy_min_reject": p_min <= u,
        }
        scalar_pairs.append((frac_from_pair(exp["p_max"]), p_max))
        scalar_pairs.append((frac_from_pair(exp["p_min"]), p_min))
        return (ok, actual, scalar_pairs)

    if fam == "F3_hb_clamped_kl":
        n = int(p["n"])
        r_hat = frac_from_pair(p["r_hat"])
        alpha = frac_from_pair(p["alpha"])
        delta = frac_from_pair(p["delta"])
        clamped = clamped_emp_risk(r_hat, alpha)
        kl = hb_pinsker_kl(r_hat, alpha)
        kl_bug = hb_unclamped_pinsker_buggy(r_hat, alpha)
        p_up = hb_hoeffding_rat_upper(n, r_hat, alpha)
        ok = p_up <= delta
        actual = {
            "reject": ok,
            "clamped_risk": pair_from_frac(clamped),
            "pinsker_kl": pair_from_frac(kl),
            "unclamped_kl": pair_from_frac(kl_bug),
            "p_hoeffding_upper": pair_from_frac(p_up),
        }
        scalar_pairs.append((frac_from_pair(exp["clamped_risk"]), clamped))
        scalar_pairs.append((frac_from_pair(exp["pinsker_kl"]), kl))
        scalar_pairs.append((frac_from_pair(exp["unclamped_kl"]), kl_bug))
        scalar_pairs.append((frac_from_pair(exp["p_hoeffding_upper"]), p_up))
        return (ok, actual, scalar_pairs)

    if fam == "F4_uniform_ucb":
        r_hat = frac_from_pair(p["r_hat"])
        t = frac_from_pair(p["t"])
        s2 = frac_from_pair(p["s2"])
        alpha = frac_from_pair(p["alpha"])
        ucb = uniform_ucb_value(r_hat, t, s2)
        ok = ucb <= alpha
        actual = {
            "ucb_cert": ok,
            "ucb_value": pair_from_frac(ucb),
            "naive_emp_ok": r_hat <= alpha,
        }
        scalar_pairs.append((frac_from_pair(exp["ucb_value"]), ucb))
        return (ok, actual, scalar_pairs)

    if fam == "F5_bonferroni":
        ps = [frac_from_pair(x) for x in p["p_values"]]
        delta = frac_from_pair(p["delta"])
        rejs = bonferroni_ltt(ps, delta)
        any_rej = bool(rejs)
        actual = {"any_rejected": any_rej, "rejected_indices": rejs}
        scalar_pairs.append((Fraction(len(exp["rejected_indices"])), Fraction(len(rejs))))
        return (any_rej, actual, scalar_pairs)

    if fam == "F6_fixed_sequence":
        ps = [frac_from_pair(x) for x in p["p_values"]]
        delta = frac_from_pair(p["delta"])
        starts = [int(s) for s in p["starts"]]
        rejs = fixed_sequence_ltt(ps, delta, starts=starts)
        any_rej = bool(rejs)
        actual = {"any_rejected": any_rej, "rejected_indices": rejs}
        scalar_pairs.append((Fraction(len(exp["rejected_indices"])), Fraction(len(rejs))))
        return (any_rej, actual, scalar_pairs)

    if fam == "F7_sgt_bretz_step":
        alphas = [frac_from_pair(x) for x in p["alphas"]]
        g01, g02, g10, g12, g20, g21 = [frac_from_pair(x) for x in p["edges"]]
        delta = frac_from_pair(p["delta"])
        z = Fraction(0)
        st0 = SgtState(
            active=[True, True, True],
            alphas=alphas,
            graph=[[z, g01, g02], [g10, z, g12], [g20, g21, z]],
        )
        st1 = sgt_step(st0, 0)
        a1_p, a2_p = st1.alphas[1], st1.alphas[2]
        g12_p, g21_p = st1.graph[1][2], st1.graph[2][1]
        bud_post = a1_p + a2_p
        ok = (g01 + g02 <= Fraction(1)) and (bud_post <= delta) and (g12_p <= Fraction(1)) and (g21_p <= Fraction(1))
        actual = {
            "sgt_valid": ok,
            "alpha_post": [pair_from_frac(a1_p), pair_from_frac(a2_p)],
            "g12_post": pair_from_frac(g12_p),
            "g21_post": pair_from_frac(g21_p),
            "budget_post": pair_from_frac(bud_post),
        }
        scalar_pairs.append((frac_from_pair(exp["alpha_post"][0]), a1_p))
        scalar_pairs.append((frac_from_pair(exp["alpha_post"][1]), a2_p))
        scalar_pairs.append((frac_from_pair(exp["g12_post"]), g12_p))
        scalar_pairs.append((frac_from_pair(exp["g21_post"]), g21_p))
        scalar_pairs.append((frac_from_pair(exp["budget_post"]), bud_post))
        return (ok, actual, scalar_pairs)

    if fam == "F8_hamming_inflow":
        mode = str(p["mode"])
        grid_n = int(p["N"])
        i = int(p["i"])
        j = int(p["j"])
        inf = hamming_inflow(grid_n, i, j) if mode == "hamming" else naive_half_split_inflow(i, j)
        denom = i + j - 1
        ok = (inf * Fraction(denom)) == Fraction(1)
        actual = {
            "balanced": ok,
            "inflow": pair_from_frac(inf),
            "target_inv_denom": denom,
        }
        scalar_pairs.append((frac_from_pair(exp["inflow"]), inf))
        return (ok, actual, scalar_pairs)

    raise ValueError(f"Unknown golden vector family: {fam}")


def verify_golden_parity(repo: Path) -> dict[str, Any]:
    gv_path = repo / "artifacts" / "golden_vectors.json"
    raw = gv_path.read_bytes().replace(b"\r\n", b"\n")
    gv_sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    vectors: list[dict[str, Any]] = data["vectors"]

    checked = 0
    matched = 0
    mismatches: list[dict[str, Any]] = []
    family_counts: dict[str, dict[str, int]] = {}
    all_lean_vals: list[float] = []
    all_py_vals: list[float] = []
    max_abs_drift = Fraction(0)
    scalar_comparisons = 0

    for vec in vectors:
        checked += 1
        fam = str(vec["family"])
        family_counts.setdefault(fam, {"total": 0, "matched": 0, "accept": 0, "reject": 0})
        family_counts[fam]["total"] += 1
        exp_ok = bool(vec["expected_ok"])
        if exp_ok:
            family_counts[fam]["accept"] += 1
        else:
            family_counts[fam]["reject"] += 1

        act_ok, act_out, pairs = _eval_vector(vec)
        for lv, pv in pairs:
            scalar_comparisons += 1
            diff = abs(lv - pv)
            if diff > max_abs_drift:
                max_abs_drift = diff
            all_lean_vals.append(float(lv))
            all_py_vals.append(float(pv))

        if act_ok == exp_ok and act_out == vec["expected_output"]:
            matched += 1
            family_counts[fam]["matched"] += 1
        else:
            mismatches.append(
                {
                    "id": vec["id"],
                    "family": fam,
                    "expected_ok": exp_ok,
                    "actual_ok": act_ok,
                    "expected_output": vec["expected_output"],
                    "actual_output": act_out,
                }
            )

    agreement = matched / checked if checked else 0.0
    pearson = _pearson_r(all_lean_vals, all_py_vals)
    passed = (
        checked == int(data["total_vectors"])
        and matched == checked
        and max_abs_drift == 0
        and len(mismatches) == 0
    )
    return {
        "schema_version": "lttriskcert.parity_receipt.v1",
        "paper": "arXiv:2110.01052",
        "golden_vectors_sha256": gv_sha,
        "total_vectors": int(data["total_vectors"]),
        "checked_vectors": checked,
        "matched_vectors": matched,
        "scalar_comparisons": scalar_comparisons,
        "agreement_rate": agreement,
        "pearson_r": round(pearson, 12),
        "max_abs_drift": float(max_abs_drift),
        "per_family": dict(sorted(family_counts.items())),
        "mismatches": mismatches,
        "verdict": "PASS_EXACT_PARITY" if passed else "FAIL_PARITY_MISMATCH",
        "passed": passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Lean-to-Python golden-vector parity.")
    parser.add_argument("--strict", action="store_true", help="Exit nonzero on any mismatch.")
    parser.add_argument(
        "--write",
        type=str,
        default="",
        help="Optional repo-relative output path for deterministic receipt JSON.",
    )
    args = parser.parse_args()

    receipt = verify_golden_parity(REPO_ROOT)
    text = json.dumps(receipt, indent=2) + "\n"
    if args.write:
        out_path = (REPO_ROOT / args.write).resolve()
        out_path.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    if args.strict and not receipt["passed"]:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
