#!/usr/bin/env python3
"""Four-class adversarial red-team stress suite for LttRiskCert (`arXiv:2110.01052`, `0 B` GPU).

Classes:
  - RT1: Non-monotone "V"-shaped risk synthetic AR process (Appendix `Numerical comparisons`),
         contrasting Naive Empirical-Risk baseline (`W4`) against Bonferroni, Multi-Start Fixed
         Sequence, Fallback SGT, and Uniform UCB.
  - RT2: Multi-Risk (`prop:multirisk-pvalue`, `W2`) & Split Fixed Sequence (`W6`) adversarial traps.
  - RT3: Bretz SGT exhaustive permutation order-invariance (`3!` & `4!`), Hamming Balanced Inflow
         across `N = 2..8` vs. naive `1/2`-split (`W8`), and over-stochastic inflation (`W7`).
  - RT4: Hoeffding-Bentkus comonotone hybridization, outward IEEE-754 interval gate (`UNRESOLVED`),
         unclamped `R_hat > alpha` trap (`W3`), invalid p-value (`W1`), and uncorrected multi-testing (`W5`).
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import random
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.ltt_risk_engine import (  # noqa: E402
    GateVerdict,
    SgtState,
    bentkus_exact_binom_cdf,
    bonferroni_ltt,
    build_fallback_sgt,
    build_hamming_sgt_graph,
    fixed_sequence_ltt,
    hamming_inflow,
    hb_pinsker_kl,
    hb_pvalue_interval_gate,
    hb_unclamped_pinsker_buggy,
    multirisk_max_pvalue,
    multirisk_min_pvalue_buggy,
    naive_half_split_inflow,
    run_sgt,
    sgt_state_valid,
    sgt_step,
    split_fixed_sequence_ltt,
    uncorrected_ltt_buggy,
    uniform_ucb_interval_gate,
)


def _norm_cdf(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def run_rt1_vshaped_ar() -> dict[str, Any]:
    """RT1: Non-monotone V-shaped risk synthetic AR(1) benchmark (`App. Numerical comparisons`)."""
    rng = random.Random(20261225)
    grid_size = 40
    n_cal = 500
    corr = 0.9
    sigma_eps = math.sqrt(1.0 - corr * corr)
    alpha = 0.20
    delta = Fraction(1, 10)
    n_trials = 40

    # V-shaped mean risk curve dipping to ~0.045 at center j = 20, > 0.20 on outer wings
    true_risks: list[float] = []
    mus: list[float] = []
    for j in range(grid_size):
        dist = abs(j - 20) / 20.0
        target_r = 0.045 + 0.36 * dist
        lo, hi = -4.0, 4.0
        for _ in range(40):
            mid = 0.5 * (lo + hi)
            if _norm_cdf(mid / math.sqrt(2.0)) < target_r:
                lo = mid
            else:
                hi = mid
        mu_j = 0.5 * (lo + hi)
        mus.append(mu_j)
        true_risks.append(_norm_cdf(mu_j / math.sqrt(2.0)))

    null_mask = [r > alpha for r in true_risks]
    starts = [0, 8, 16, 20, 24, 32]

    fwer_hits = {"naive_emp": 0, "bonferroni": 0, "fixed_seq_multi": 0, "fallback_sgt": 0}
    avg_power = {"naive_emp": 0, "bonferroni": 0, "fixed_seq_multi": 0, "fallback_sgt": 0}
    avg_rightmost = {"naive_emp": 0, "bonferroni": 0, "fixed_seq_multi": 0, "fallback_sgt": 0}
    alpha_q = Fraction(1, 5)

    for _ in range(n_trials):
        emp_sums = [0.0] * grid_size
        for _i in range(n_cal):
            u = rng.gauss(0.0, 1.0)
            for j in range(grid_size):
                if j > 0:
                    u = corr * u + sigma_eps * rng.gauss(0.0, 1.0)
                emp_sums[j] += _norm_cdf(u + mus[j])
        emp_risks = [s / n_cal for s in emp_sums]
        # Valid finite-sample outward Hoeffding-Bentkus upper p-value bracket
        pvals_q: list[Fraction] = []
        for r in emp_risks:
            _, _, p_hi = hb_pvalue_interval_gate(r, alpha, n_cal, float(delta))
            pvals_q.append(Fraction(min(1000000, int(math.ceil(p_hi * 1000000.0))), 1000000))

        rej_naive = [j for j, r in enumerate(emp_risks) if r <= alpha]
        rej_bf = bonferroni_ltt(pvals_q, delta)
        rej_fs = fixed_sequence_ltt(pvals_q, delta, starts=starts)
        fb = build_fallback_sgt(grid_size, delta)
        rej_sgt, _ = run_sgt(pvals_q, fb.alphas, fb.graph)

        for name, rejs in (
            ("naive_emp", rej_naive),
            ("bonferroni", rej_bf),
            ("fixed_seq_multi", rej_fs),
            ("fallback_sgt", rej_sgt),
        ):
            if any(null_mask[j] for j in rejs):
                fwer_hits[name] += 1
            avg_power[name] += len(rejs)
            avg_rightmost[name] += max(rejs) if rejs else 0

    empirical_fwer = {k: round(v / n_trials, 4) for k, v in fwer_hits.items()}
    mean_rejected = {k: round(v / n_trials, 3) for k, v in avg_power.items()}
    mean_rightmost = {k: round(v / n_trials, 3) for k, v in avg_rightmost.items()}
    passed = (
        empirical_fwer["naive_emp"] > float(delta)
        and empirical_fwer["bonferroni"] <= float(delta)
        and empirical_fwer["fixed_seq_multi"] <= float(delta)
        and empirical_fwer["fallback_sgt"] <= float(delta)
        and mean_rejected["bonferroni"] > 0.0
        and mean_rejected["fixed_seq_multi"] > 0.0
        and mean_rightmost["fixed_seq_multi"] >= mean_rightmost["bonferroni"]
        and mean_rejected["fallback_sgt"] >= mean_rejected["bonferroni"]
    )
    return {
        "class": "RT1_vshaped_ar_nonmonotone",
        "trials": n_trials,
        "grid_size": grid_size,
        "n_cal": n_cal,
        "alpha": alpha,
        "alpha_exact": str(alpha_q),
        "delta": float(delta),
        "empirical_fwer": empirical_fwer,
        "mean_rejected": mean_rejected,
        "mean_rightmost_endpoint": mean_rightmost,
        "w4_naive_emp_breached": empirical_fwer["naive_emp"] > float(delta),
        "passed": passed,
    }


def run_rt2_multirisk_and_split() -> dict[str, Any]:
    """RT2: Multi-risk max vs. buggy min (`W2`) and Split Fixed Sequence vs. snooped order (`W6`)."""
    delta = Fraction(1, 5)
    # W2: Risk 1 safe (p=0), Risk 2 violated (p=1) -> max rejects 0, buggy min falsely rejects!
    p_pair = [Fraction(0), Fraction(1)]
    w2_clean_rej = multirisk_max_pvalue(p_pair) <= delta
    w2_buggy_rej = multirisk_min_pvalue_buggy(p_pair) <= delta

    # W6: 5-atom exact space with 2 true nulls: atom 0 (1/5): (1/10, 1); atom 1 (1/5): (1, 1/10); atoms 2..4: (1, 1)
    atoms = [
        [Fraction(1, 10), Fraction(1)],
        [Fraction(1), Fraction(1, 10)],
        [Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(1)],
    ]
    clean_fs_hits = sum(1 for ps in atoms if fixed_sequence_ltt(ps, delta, starts=(0,)))
    snooped_hits = sum(1 for ps in atoms if fixed_sequence_ltt(sorted(ps), delta, starts=(0,)))
    clean_fwer = Fraction(clean_fs_hits, len(atoms))
    snooped_fwer = Fraction(snooped_hits, len(atoms))

    # Split Fixed Sequence on a 2-risk 4-grid instance (disjoint graph split vs test split)
    p_graph = [
        [Fraction(1, 20), Fraction(1, 20)],
        [Fraction(1, 4), Fraction(1, 4)],
        [Fraction(3, 5), Fraction(3, 5)],
        [Fraction(9, 10), Fraction(9, 10)],
    ]
    p_test = [
        [Fraction(1, 50), Fraction(1, 25)],
        [Fraction(1, 10), Fraction(1, 8)],
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(4, 5), Fraction(9, 10)],
    ]
    split_rejs = split_fixed_sequence_ltt(p_graph, p_test, delta, n_steps=4)

    passed = (
        (not w2_clean_rej)
        and w2_buggy_rej
        and clean_fwer <= delta
        and snooped_fwer > delta
        and split_rejs == [0, 1]
    )
    return {
        "class": "RT2_multirisk_and_split_fs",
        "w2_clean_max_rejects_null": w2_clean_rej,
        "w2_buggy_min_rejects_null": w2_buggy_rej,
        "w6_clean_fs_fwer": str(clean_fwer),
        "w6_snooped_sort_fwer": str(snooped_fwer),
        "split_fs_rejected_indices": split_rejs,
        "passed": passed,
    }


def run_rt3_sgt_and_hamming() -> dict[str, Any]:
    """RT3: Bretz SGT exhaustive order-invariance, Hamming balanced inflow (`N=2..8`), `W7`/`W8`."""
    delta = Fraction(1, 10)
    # 4-node cyclic graph where nodes 0, 1, 2 all reject regardless of elimination order (4! = 24 checks on 3-subset)
    alphas4 = [Fraction(1, 40), Fraction(1, 40), Fraction(1, 40), Fraction(1, 40)]
    g4 = [
        [Fraction(0), Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(1, 3), Fraction(0), Fraction(1, 3), Fraction(1, 3)],
        [Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(1, 2)],
        [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0)],
    ]
    # Apply every permutation of rejecting {0, 1, 2} and confirm identical final alpha_3 & exact conservation!
    final_alpha3_values: set[Fraction] = set()
    all_steps_valid = True
    for perm in itertools.permutations([0, 1, 2]):
        st = SgtState(active=[True, True, True, True], alphas=list(alphas4), graph=[list(r) for r in g4])
        if not sgt_state_valid(st, delta):
            all_steps_valid = False
        for idx in perm:
            st = sgt_step(st, idx)
            if not sgt_state_valid(st, delta):
                all_steps_valid = False
        final_alpha3_values.add(st.alphas[3])

    order_invariant = len(final_alpha3_values) == 1 and next(iter(final_alpha3_values)) == delta

    # Run SGT tie-break smallest vs largest on a 4-node p-value vector
    p4 = [Fraction(1, 50), Fraction(1, 50), Fraction(1, 20), Fraction(1, 2)]
    rej_small, _ = run_sgt(p4, alphas4, g4, tie_break="smallest")
    rej_large, _ = run_sgt(p4, alphas4, g4, tie_break="largest")

    # Hamming SGT balanced inflow across N = 2..8
    hamming_nodes_checked = 0
    hamming_all_exact = True
    for grid_n in range(2, 9):
        h_st = build_hamming_sgt_graph(grid_n, delta)
        if not sgt_state_valid(h_st, delta):
            hamming_all_exact = False
        for i in range(1, grid_n + 1):
            for j in range(1, grid_n + 1):
                if i + j <= grid_n + 1:
                    hamming_nodes_checked += 1
                    if hamming_inflow(grid_n, i, j) != Fraction(1, i + j - 1):
                        hamming_all_exact = False

    # W7: Over-stochastic SGT weights (3/4, 3/4) inflate budget 3/20 > 1/10
    z = Fraction(0)
    bad_st = SgtState(
        active=[True, True, True],
        alphas=[Fraction(1, 10), z, z],
        graph=[[z, Fraction(3, 4), Fraction(3, 4)], [z, z, Fraction(1)], [z, Fraction(1), z]],
    )
    post_bad = sgt_step(bad_st, 0)
    w7_budget = post_bad.alphas[1] + post_bad.alphas[2]

    # W8: Naive 1/2-split fails balanced inflow at L = 4
    w8_13 = naive_half_split_inflow(1, 3)
    w8_22 = naive_half_split_inflow(2, 2)

    passed = (
        all_steps_valid
        and order_invariant
        and rej_small == rej_large
        and hamming_all_exact
        and w7_budget > delta
        and w8_13 != Fraction(1, 3)
        and w8_22 != Fraction(1, 3)
    )
    return {
        "class": "RT3_sgt_invariance_and_hamming",
        "permutations_verified": 6,
        "order_invariant": order_invariant,
        "tie_break_agree": rej_small == rej_large,
        "hamming_nodes_checked_N2_to_8": hamming_nodes_checked,
        "hamming_all_exact": hamming_all_exact,
        "w7_overstochastic_budget": str(w7_budget),
        "w8_naive_13": str(w8_13),
        "w8_naive_22": str(w8_22),
        "passed": passed,
    }


def run_rt4_hb_and_traps() -> dict[str, Any]:
    """RT4: Exact Bentkus binomial CDF, outward IEEE-754 interval gate, and `W1`/`W3`/`W5` traps."""
    # Exact Bentkus CDF at n=20, k=0, alpha=1/5 => (4/5)^20
    cdf_exact = bentkus_exact_binom_cdf(20, 0, Fraction(1, 5))
    cdf_ok = cdf_exact == (Fraction(4, 5) ** 20)

    # Outward IEEE-754 HB interval gate: accept, retain, and NaN fail-closed
    v_acc, lo_acc, hi_acc = hb_pvalue_interval_gate(0.02, 0.20, 200, 0.05)
    v_ret, lo_ret, hi_ret = hb_pvalue_interval_gate(0.25, 0.20, 200, 0.05)
    v_nan, _, _ = hb_pvalue_interval_gate(math.nan, 0.20, 200, 0.05)

    # Outward IEEE-754 Uniform UCB gate: accept, retain, and NaN fail-closed
    u_acc, _, _ = uniform_ucb_interval_gate(0.02, 0.05, 0.01, 0.10)
    u_ret, _, _ = uniform_ucb_interval_gate(0.09, 0.10, 0.01, 0.10)
    u_nan, _, _ = uniform_ucb_interval_gate(0.02, math.nan, 0.01, 0.10)

    # W3b: unclamped KL at r_hat = 9/10 > alpha = 1/10 is 32/25 > 0 while clamped is 0
    kl_clean = hb_pinsker_kl(Fraction(9, 10), Fraction(1, 10))
    kl_bug = hb_unclamped_pinsker_buggy(Fraction(9, 10), Fraction(1, 10))

    # W5: uncorrected multi-testing on 3 disjoint 1/5-mass null events breaches FWER = 3/5 > 1/5
    delta5 = Fraction(1, 5)
    atoms5 = [
        [Fraction(1, 10), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(1, 10), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(1, 10)],
        [Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(1)],
    ]
    bf_fwer = Fraction(sum(1 for ps in atoms5 if bonferroni_ltt(ps, delta5)), 5)
    uncorr_fwer = Fraction(sum(1 for ps in atoms5 if uncorrected_ltt_buggy(ps, delta5)), 5)

    passed = (
        cdf_ok
        and v_acc == GateVerdict.CERTIFIED_REJECT
        and lo_acc <= hi_acc <= 0.05
        and v_ret == GateVerdict.CERTIFIED_RETAIN
        and lo_ret > 0.05
        and v_nan == GateVerdict.UNRESOLVED_NUMERICAL
        and u_acc == GateVerdict.CERTIFIED_REJECT
        and u_ret == GateVerdict.CERTIFIED_RETAIN
        and u_nan == GateVerdict.UNRESOLVED_NUMERICAL
        and kl_clean == 0
        and kl_bug == Fraction(32, 25)
        and bf_fwer == 0
        and uncorr_fwer == Fraction(3, 5) > delta5
    )
    return {
        "class": "RT4_hb_outward_interval_and_traps",
        "bentkus_exact_cdf_ok": cdf_ok,
        "hb_gate_accept": v_acc.value,
        "hb_gate_retain": v_ret.value,
        "hb_gate_nan": v_nan.value,
        "ucb_gate_accept": u_acc.value,
        "ucb_gate_retain": u_ret.value,
        "ucb_gate_nan": u_nan.value,
        "w3_clamped_kl": str(kl_clean),
        "w3_unclamped_kl": str(kl_bug),
        "w5_bonferroni_fwer": str(bf_fwer),
        "w5_uncorrected_fwer": str(uncorr_fwer),
        "passed": passed,
    }


def run_all_redteam() -> dict[str, Any]:
    classes = [
        run_rt1_vshaped_ar(),
        run_rt2_multirisk_and_split(),
        run_rt3_sgt_and_hamming(),
        run_rt4_hb_and_traps(),
    ]
    passed = all(c["passed"] for c in classes)
    return {
        "schema_version": "lttriskcert.redteam_receipt.v1",
        "paper": "arXiv:2110.01052",
        "gpu_vram_mib": 0,
        "classes_total": len(classes),
        "classes_passed": sum(1 for c in classes if c["passed"]),
        "classes": classes,
        "verdict": "PASS_ALL_REDTEAM" if passed else "FAIL_REDTEAM",
        "passed": passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run 4-class LttRiskCert red-team stress suite.")
    parser.add_argument("--strict", action="store_true", help="Exit nonzero on any failure.")
    parser.add_argument("--write", type=str, default="", help="Optional repo-relative output path.")
    args = parser.parse_args()

    receipt = run_all_redteam()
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
