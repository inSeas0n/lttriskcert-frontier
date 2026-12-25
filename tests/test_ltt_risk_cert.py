#!/usr/bin/env python3
"""Unit and exact-parity test suite for LttRiskCert (`arXiv:2110.01052`)."""

from __future__ import annotations

import hashlib
import json
import math
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

from python.ltt_risk_engine import (
    GateVerdict,
    SgtState,
    bentkus_exact_binom_cdf,
    bonferroni_ltt,
    build_fallback_sgt,
    build_hamming_sgt_graph,
    check_dual_tcb_ex_vendor,
    check_dual_tcb_inclusive_buggy,
    fixed_sequence_ltt,
    hamming_inflow,
    hb_hoeffding_rat_upper,
    hb_pinsker_kl,
    hb_pvalue_interval_gate,
    hb_unclamped_pinsker_buggy,
    multirisk_max_pvalue,
    multirisk_min_pvalue_buggy,
    naive_half_split_inflow,
    rcp_holds,
    run_sgt,
    sgt_state_valid,
    sgt_step,
    split_fixed_sequence_ltt,
    uniform_optimal_emp_threshold,
    uniform_ucb_interval_gate,
    uniform_ucb_value,
)
from python.verify_parity import verify_golden_parity

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_constellation_core_v170_pin_verbatim() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    vendor = REPO_ROOT / pin["vendored_path"]
    raw = vendor.read_bytes().replace(b"\r\n", b"\n")
    assert pin["version"] == "1.7.0"
    assert len(raw) == pin["bytes"] == 265672
    assert hashlib.sha256(raw).hexdigest() == pin["sha256"]
    assert len(pin["pillars_consumed"]) == 8


def test_golden_vectors_144_exact_parity() -> None:
    rec = verify_golden_parity(REPO_ROOT)
    assert rec["passed"] is True
    assert rec["total_vectors"] == 144
    assert rec["matched_vectors"] == 144
    assert rec["agreement_rate"] == 1.0
    assert rec["pearson_r"] == 1.0
    assert rec["max_abs_drift"] == 0.0
    assert rec["mismatches"] == []


def test_master_ltt_and_multirisk_w1_w2() -> None:
    holds, rcp_p, target = rcp_holds(Fraction(1, 20), Fraction(1, 10))
    assert holds and rcp_p == Fraction(19, 20) and target == Fraction(9, 10)
    w1_holds, _, _ = rcp_holds(Fraction(1, 2), Fraction(1, 10))
    assert not w1_holds

    p_pair = [Fraction(0), Fraction(1)]
    assert multirisk_max_pvalue(p_pair) == Fraction(1)
    assert multirisk_min_pvalue_buggy(p_pair) == Fraction(0)


def test_hb_clamped_kl_bentkus_and_interval_gate() -> None:
    assert hb_pinsker_kl(Fraction(9, 10), Fraction(1, 10)) == Fraction(0)
    assert hb_hoeffding_rat_upper(100, Fraction(9, 10), Fraction(1, 10)) == Fraction(1)
    assert hb_unclamped_pinsker_buggy(Fraction(9, 10), Fraction(1, 10)) == Fraction(32, 25)
    assert bentkus_exact_binom_cdf(10, 0, Fraction(1, 5)) == (Fraction(4, 5) ** 10)

    v_rej, lo_r, hi_r = hb_pvalue_interval_gate(0.01, 0.20, 200, 0.05)
    assert v_rej == GateVerdict.CERTIFIED_REJECT and 0.0 <= lo_r <= hi_r <= 0.05
    v_ret, _, _ = hb_pvalue_interval_gate(0.25, 0.20, 200, 0.05)
    assert v_ret == GateVerdict.CERTIFIED_RETAIN
    v_nan, _, _ = hb_pvalue_interval_gate(math.nan, 0.20, 200, 0.05)
    assert v_nan == GateVerdict.UNRESOLVED_NUMERICAL


def test_uniform_ucb_exact_inversion_and_gate() -> None:
    # alpha = 1/4, eta = 0, s_alpha = 1/2, t = 1/5 => x = 1/4 - 1/10 = 3/20, s2 = 1/2 - 1/10 = 2/5
    alpha, t, s_alpha = Fraction(1, 4), Fraction(1, 5), Fraction(1, 2)
    x = uniform_optimal_emp_threshold(alpha, t, s_alpha)
    s2 = s_alpha - t / Fraction(2)
    assert uniform_ucb_value(x, t, s2) == alpha

    v_ok, _, _ = uniform_ucb_interval_gate(0.02, 0.05, 0.01, 0.10)
    assert v_ok == GateVerdict.CERTIFIED_REJECT
    v_nan, _, _ = uniform_ucb_interval_gate(0.02, 0.05, math.inf, 0.10)
    assert v_nan == GateVerdict.UNRESOLVED_NUMERICAL


def test_bonferroni_fixed_sequence_and_split() -> None:
    ps = [Fraction(1, 50), Fraction(1, 20), Fraction(1, 2), Fraction(1, 50)]
    assert bonferroni_ltt(ps, Fraction(1, 10)) == [0, 3]
    assert fixed_sequence_ltt(ps, Fraction(1, 10), starts=(0,)) == [0, 1]
    assert fixed_sequence_ltt(ps, Fraction(1, 10), starts=(0, 3)) == [0, 1, 3]

    pg = [[Fraction(1, 20)], [Fraction(1, 2)], [Fraction(9, 10)]]
    pt = [[Fraction(1, 50)], [Fraction(3, 5)], [Fraction(4, 5)]]
    assert split_fixed_sequence_ltt(pg, pt, Fraction(1, 10), n_steps=3) == [0]


def test_sgt_conservation_and_hamming_balanced_inflow() -> None:
    delta = Fraction(1, 10)
    fb = build_fallback_sgt(4, delta)
    assert sgt_state_valid(fb, delta)
    rejs, final_st = run_sgt([Fraction(1, 100), Fraction(1, 25), Fraction(1, 2), Fraction(1, 2)], fb.alphas, fb.graph)
    assert rejs == [0, 1] and sgt_state_valid(final_st, delta)

    # Exact Hamming balanced inflow for N = 5
    h_st = build_hamming_sgt_graph(5, delta)
    assert sgt_state_valid(h_st, delta)
    for i in range(1, 6):
        for j in range(1, 6):
            if i + j <= 6:
                assert hamming_inflow(5, i, j) == Fraction(1, i + j - 1)

    # W7 over-stochastic inflation & W8 naive half-split imbalance
    z = Fraction(0)
    bad = SgtState(
        active=[True, True, True],
        alphas=[Fraction(1, 10), z, z],
        graph=[[z, Fraction(3, 4), Fraction(3, 4)], [z, z, Fraction(1)], [z, Fraction(1), z]],
    )
    post = sgt_step(bad, 0)
    assert post.alphas[1] + post.alphas[2] == Fraction(3, 20) > delta
    assert naive_half_split_inflow(1, 3) == Fraction(1, 4) != Fraction(1, 3)
    assert naive_half_split_inflow(2, 2) == Fraction(1, 2) != Fraction(1, 3)


def test_hb_interval_gate_hard_edge_cases_and_high_precision_enclosure() -> None:
    # 1. Exact ceil(n * Fraction(r_hat)) — must NOT drop ceil by 1 on 0.1 + 1 ULP
    v_ceil, lo_c, hi_c = hb_pvalue_interval_gate(0.10000000000000002, 0.5, 20, 0.000629)
    assert v_ceil != GateVerdict.CERTIFIED_REJECT
    assert lo_c > 0.000629 and hi_c >= lo_c

    # 2. Outward bracket on 1-a / 1-b vs 80-digit Decimal exact Hoeffding p-value
    a_cx, b_cx, n_cx = 0.43565103076378225, 0.45101255994110406, 2001
    with localcontext() as ctx:
        ctx.prec = 80
        da = Decimal.from_float(a_cx)
        db = Decimal.from_float(b_cx)
        kl_dec = da * (da / db).ln() + (Decimal(1) - da) * ((Decimal(1) - da) / (Decimal(1) - db)).ln()
        ph_exact = float((-Decimal(n_cx) * kl_dec).exp())
    v_enc, lo_e, hi_e = hb_pvalue_interval_gate(a_cx, b_cx, n_cx, 0.38457292968324)
    assert lo_e <= ph_exact <= hi_e
    assert v_enc != GateVerdict.CERTIFIED_REJECT

    # 3. Subnormal r_hat and huge n must fail closed or bound cleanly without raising
    v_sub, lo_s, hi_s = hb_pvalue_interval_gate(5e-324, 0.9, 100, 0.1)
    assert v_sub == GateVerdict.UNRESOLVED_NUMERICAL and lo_s == 0.0 and hi_s == 1.0
    v_huge, lo_h, hi_h = hb_pvalue_interval_gate(0.01, 0.20, 10**310, 0.05)
    assert v_huge == GateVerdict.CERTIFIED_REJECT and 0.0 <= lo_h <= hi_h <= 0.05
    v_huge_zero, _, _ = hb_pvalue_interval_gate(0.01, 0.20, 10**310, 0.0)
    assert v_huge_zero == GateVerdict.UNRESOLVED_NUMERICAL

    # 4. Multi-point 80-digit Decimal outward enclosure sweep (including n <= 2000 & n > 2000)
    grid = [
        (0.0, 0.1, 50),
        (0.0, 0.9, 2000),
        (0.05, 0.3, 120),
        (0.1, 0.2, 500),
        (0.29999999999999993, 0.3, 1500),
        (0.49, 0.5, 2000),
        (0.49, 0.5, 2500),
        (0.01, 0.999999999999, 100),
    ]
    with localcontext() as ctx:
        ctx.prec = 80
        e_dec = Decimal(1).exp()
        for a_val, b_val, n_val in grid:
            da = Decimal.from_float(a_val)
            db = Decimal.from_float(b_val)
            t1 = Decimal(0) if a_val == 0.0 else da * (da / db).ln()
            t2 = (Decimal(1) - da) * ((Decimal(1) - da) / (Decimal(1) - db)).ln()
            ph_d = (-Decimal(n_val) * (t1 + t2)).exp()
            k_c = math.ceil(n_val * Fraction(a_val))
            cdf_q = bentkus_exact_binom_cdf(n_val, k_c, Fraction(b_val))
            pb_d = min(Decimal(1), e_dec * Decimal(cdf_q.numerator) / Decimal(cdf_q.denominator))
            p_true = min(ph_d, pb_d)
            _, lo_g, hi_g = hb_pvalue_interval_gate(a_val, b_val, n_val, 0.05)
            assert 0.0 <= lo_g <= hi_g <= 1.0 and Decimal.from_float(lo_g) <= p_true <= Decimal.from_float(hi_g)
    v_u0, lo_u0, hi_u0 = uniform_ucb_interval_gate(0.0, 0.0, 0.0, 0.0)
    assert v_u0 == GateVerdict.UNRESOLVED_NUMERICAL and lo_u0 == 0.0 and hi_u0 >= 0.0


def test_anti_goodhart_dual_tcb_separates_vendor_gaming() -> None:
    assert check_dual_tcb_ex_vendor(51, 1000) is False
    assert check_dual_tcb_inclusive_buggy(51, 1000, 4806) is True
