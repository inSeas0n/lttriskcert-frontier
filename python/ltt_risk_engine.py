#!/usr/bin/env python3
"""Zero-dependency exact-rational & outward IEEE-754 interval reference engine for
LttRiskCert (`arXiv:2110.01052` / AoAS 2025: Angelopoulos, Bates, Candes, Jordan & Lei).

Uses strictly Python's standard library (`fractions.Fraction`, `math`) so exact rational
controllers and multiple-testing procedures match the Pure-Init Lean 4.37.0 proof tower
bit-for-bit (`0.0` drift), while empirical floating-point Hoeffding-Bentkus and Uniform UCB
checks are guarded by a fail-closed outward IEEE-754 interval verifier (`math.nextafter`).
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from enum import StrEnum
from fractions import Fraction


class GateVerdict(StrEnum):
    """Fail-closed outward IEEE-754 interval certification verdict."""

    CERTIFIED_REJECT = "CERTIFIED_REJECT"
    CERTIFIED_RETAIN = "CERTIFIED_RETAIN"
    UNRESOLVED_NUMERICAL = "UNRESOLVED_NUMERICAL"


def frac_from_pair(pair: Sequence[int]) -> Fraction:
    """Construct exact `Fraction` from a `[num, den]` pair."""
    if len(pair) != 2 or pair[1] <= 0:
        raise ValueError(f"Expected [num, den] with den > 0, got {pair!r}")
    return Fraction(int(pair[0]), int(pair[1]))


def pair_from_frac(val: Fraction) -> list[int]:
    """Serialize reduced exact `Fraction` to `[num, den]`."""
    return [val.numerator, val.denominator]


# ---------------------------------------------------------------------------
# Pillar 1: Master LTT FWER-to-RCP & Multi-Risk Max p-Value (`LT01`, `LT02`)
# ---------------------------------------------------------------------------


def rcp_holds(fwer: Fraction, delta: Fraction) -> tuple[bool, Fraction, Fraction]:
    """Check FWER <= delta and return `(holds, 1 - fwer, 1 - delta)`."""
    return (fwer <= delta, Fraction(1) - fwer, Fraction(1) - delta)


def multirisk_max_pvalue(p_risks: Sequence[Fraction]) -> Fraction:
    """`prop:multirisk-pvalue`: exact `p_j = max_l p_{j,l}` (zero Bonferroni penalty across risks)."""
    if not p_risks:
        return Fraction(0)
    return max(p_risks)


def multirisk_min_pvalue_buggy(p_risks: Sequence[Fraction]) -> Fraction:
    """Buggy min-aggregation `min_l p_{j,l}` refuted in Witness `W2`."""
    if not p_risks:
        return Fraction(1)
    return min(p_risks)


# ---------------------------------------------------------------------------
# Pillar 2: Hoeffding-Bentkus Clamped KL, Exact Bentkus & Uniform UCB (`LT03`, `LT04`)
# ---------------------------------------------------------------------------


def clamped_emp_risk(r_hat: Fraction, alpha: Fraction) -> Fraction:
    """Clamped empirical risk `a = min(r_hat, alpha)` (`eq:hb-p-value`)."""
    return min(r_hat, alpha)


def hb_pinsker_kl(r_hat: Fraction, alpha: Fraction) -> Fraction:
    """Exact Pinsker KL lower bound `2 * (alpha - min(r_hat, alpha))^2`."""
    diff = alpha - clamped_emp_risk(r_hat, alpha)
    return Fraction(2) * diff * diff


def hb_unclamped_pinsker_buggy(r_hat: Fraction, alpha: Fraction) -> Fraction:
    """Buggy unclamped Pinsker divergence `2 * (r_hat - alpha)^2` refuted in `W3`."""
    diff = r_hat - alpha
    return Fraction(2) * diff * diff


def hb_hoeffding_rat_upper(n: int, r_hat: Fraction, alpha: Fraction) -> Fraction:
    """Exact rational Hoeffding upper bound `1 / (1 + z + z^2 / 2)` for `z = n * hb_pinsker_kl`."""
    if n < 0:
        raise ValueError("Sample size n must be nonnegative")
    z = Fraction(n) * hb_pinsker_kl(r_hat, alpha)
    denom = Fraction(1) + z + (z * z) / Fraction(2)
    return Fraction(1) / denom


def _binom_cdf_num_den(n: int, k: int, alpha: Fraction) -> tuple[int, int]:
    """Exact unreduced `(num, den)` for `P(Bin(n, alpha) <= k)` via integer Horner accumulation."""
    if n < 0 or alpha < 0 or alpha > 1:
        raise ValueError("n must be >= 0 and 0 <= alpha <= 1")
    if k < 0:
        return (0, 1)
    if k >= n:
        return (1, 1)
    p = alpha.numerator
    q = alpha.denominator
    r = q - p
    if p == 0:
        return (1, 1)
    if r == 0:
        return (0, 1)
    acc = 0
    p_pow = 1
    c = 1
    for j in range(k + 1):
        acc = acc * r + c * p_pow
        if j < k:
            c = c * (n - j) // (j + 1)
            p_pow *= p
    return (acc * (r ** (n - k)), q**n)


def bentkus_exact_binom_cdf(n: int, k: int, alpha: Fraction) -> Fraction:
    """Exact rational binomial CDF `P(Bin(n, alpha) <= k)` via exact integer arithmetic."""
    num, den = _binom_cdf_num_den(n, k, alpha)
    return Fraction(num, den)


def _outward_down(x: float, ulps: int = 1) -> float:
    if not math.isfinite(x):
        return -math.inf
    out = x
    for _ in range(ulps):
        out = math.nextafter(out, -math.inf)
    return out


def _outward_up(x: float, ulps: int = 1) -> float:
    if not math.isfinite(x):
        return math.inf
    out = x
    for _ in range(ulps):
        out = math.nextafter(out, math.inf)
    return out


def hb_pvalue_interval_gate(
    r_hat: float,
    alpha: float,
    n: int,
    threshold: float,
) -> tuple[GateVerdict, float, float]:
    """Outward IEEE-754 interval gate for Hoeffding-Bentkus p-value (`cor:hb-p-value`).

    Returns `(verdict, p_lo, p_hi)` failing closed to `UNRESOLVED_NUMERICAL` on any non-finite
    input, subnormal underflow/overflow, or interval straddling `threshold`.
    """
    if not (
        isinstance(n, int)
        and not isinstance(n, bool)
        and not isinstance(r_hat, bool)
        and not isinstance(alpha, bool)
        and not isinstance(threshold, bool)
        and n >= 1
        and math.isfinite(r_hat)
        and math.isfinite(alpha)
        and math.isfinite(threshold)
        and 0.0 <= r_hat <= 1.0
        and 0.0 < alpha < 1.0
        and 0.0 <= threshold <= 1.0
    ):
        return (GateVerdict.UNRESOLVED_NUMERICAL, 0.0, 1.0)

    if r_hat >= alpha:
        # Clamped R_hat ^ alpha = alpha => h_1 = 0 => p_H = 1; median(Bin(n,alpha)) <= ceil(n*alpha) => e*CDF > 1
        p_lo, p_hi = 1.0, 1.0
        if p_hi <= threshold:
            return (GateVerdict.CERTIFIED_REJECT, p_lo, p_hi)
        return (GateVerdict.CERTIFIED_RETAIN, p_lo, p_hi)

    # Exact-zero guarded outward bracket on binary KL h_1(a, b) = a*ln(a/b) + (1-a)*ln((1-a)/(1-b)).
    # 1-ULP outward brackets cover IEEE-754 arithmetic; 2-ULP brackets guard libm log/exp.
    a = r_hat
    b = alpha
    if a == 0.0:
        t1_lo, t1_hi = 0.0, 0.0
    else:
        ratio1_lo = _outward_down(a / b)
        ratio1_hi = min(1.0, _outward_up(a / b))
        if ratio1_lo <= 0.0 or not math.isfinite(ratio1_hi):
            return (GateVerdict.UNRESOLVED_NUMERICAL, 0.0, 1.0)
        ln1_lo = _outward_down(math.log(ratio1_lo), ulps=2)
        ln1_hi = min(0.0, _outward_up(math.log(ratio1_hi), ulps=2))
        t1_lo = _outward_down(a * ln1_lo)
        t1_hi = min(0.0, _outward_up(a * ln1_hi))

    one_a_lo = _outward_down(1.0 - a)
    one_a_hi = _outward_up(1.0 - a)
    one_b_lo = _outward_down(1.0 - b)
    one_b_hi = _outward_up(1.0 - b)
    if one_a_lo <= 0.0 or one_b_lo <= 0.0:
        return (GateVerdict.UNRESOLVED_NUMERICAL, 0.0, 1.0)

    ratio2_lo = max(1.0, _outward_down(one_a_lo / one_b_hi))
    ratio2_hi = _outward_up(one_a_hi / one_b_lo)
    if not math.isfinite(ratio2_hi):
        return (GateVerdict.UNRESOLVED_NUMERICAL, 0.0, 1.0)
    ln2_lo = max(0.0, _outward_down(math.log(ratio2_lo), ulps=2))
    ln2_hi = _outward_up(math.log(ratio2_hi), ulps=2)
    t2_lo = max(0.0, _outward_down(one_a_lo * ln2_lo))
    t2_hi = _outward_up(one_a_hi * ln2_hi)

    kl_lo = max(0.0, _outward_down(t1_lo + t2_lo))
    kl_hi = max(kl_lo, _outward_up(t1_hi + t2_hi))
    if not (math.isfinite(kl_lo) and math.isfinite(kl_hi)):
        return (GateVerdict.UNRESOLVED_NUMERICAL, 0.0, 1.0)

    # exp(-n * kl) is antitone in kl; use exact Fraction(n) * Fraction(kl) to avoid float(n) overflow.
    z_lo_exact = Fraction(n) * Fraction(kl_lo)
    z_hi_exact = Fraction(n) * Fraction(kl_hi)
    if z_lo_exact <= 0:
        ph_hi = 1.0
    elif z_lo_exact >= 750:
        ph_hi = math.nextafter(0.0, math.inf)
    else:
        z_lo_f = max(0.0, _outward_down(float(z_lo_exact)))
        ph_hi = min(1.0, _outward_up(math.exp(-z_lo_f), ulps=2))

    if z_hi_exact >= 750:
        ph_lo = 0.0
    else:
        z_hi_f = _outward_up(float(z_hi_exact))
        ph_lo = max(0.0, _outward_down(math.exp(-z_hi_f), ulps=2))

    # Bentkus bound: e * P(Bin(n, alpha) <= ceil(n * r_hat)) at exact rational r_hat and alpha.
    k_ceil = math.ceil(n * Fraction(r_hat))
    if n <= 2000:
        alpha_exact = Fraction(alpha)
        num, den = _binom_cdf_num_den(n, k_ceil, alpha_exact)
        cdf_exact = num / den  # CPython exact-rounded int true division (<= 0.5 ULP)
        cdf_lo = max(0.0, _outward_down(cdf_exact))
        cdf_hi = min(1.0, _outward_up(cdf_exact))
        e_lo = _outward_down(math.e)
        e_hi = _outward_up(math.e)
        pb_lo = max(0.0, min(1.0, _outward_down(e_lo * cdf_lo)))
        pb_hi = min(1.0, _outward_up(e_hi * cdf_hi))
    else:
        pb_lo, pb_hi = 0.0, 1.0

    p_lo = min(ph_lo, pb_lo)
    p_hi = min(ph_hi, pb_hi)
    if p_hi <= threshold:
        return (GateVerdict.CERTIFIED_REJECT, p_lo, p_hi)
    if p_lo > threshold:
        return (GateVerdict.CERTIFIED_RETAIN, p_lo, p_hi)
    return (GateVerdict.UNRESOLVED_NUMERICAL, p_lo, p_hi)


def uniform_ucb_value(r_hat: Fraction, t: Fraction, s2: Fraction) -> Fraction:
    """`cor:normalized_vapnik_UCB`: `R^+ = R_hat + t * s2 + t^2 / 2`."""
    return r_hat + t * s2 + (t * t) / Fraction(2)


def uniform_optimal_emp_threshold(alpha: Fraction, t: Fraction, s_alpha: Fraction) -> Fraction:
    """`cor:normalized_vapnik_UCB`: `x(eta; delta) = alpha - t * s_alpha`."""
    return alpha - t * s_alpha


def uniform_ucb_interval_gate(
    r_hat: float,
    t: float,
    eta: float,
    alpha: float,
) -> tuple[GateVerdict, float, float]:
    """Fail-closed outward IEEE-754 interval gate for `R^+ = R_hat + t*sqrt(R_hat + eta + t^2/4) + t^2/2`."""
    if not (
        math.isfinite(r_hat)
        and math.isfinite(t)
        and math.isfinite(eta)
        and math.isfinite(alpha)
        and r_hat >= 0.0
        and t >= 0.0
        and eta >= 0.0
        and alpha >= 0.0
    ):
        return (GateVerdict.UNRESOLVED_NUMERICAL, math.nan, math.nan)

    t2_lo = 0.0 if t == 0.0 else _outward_down(t * t)
    t2_hi = 0.0 if t == 0.0 else _outward_up(t * t)
    rad_lo = max(0.0, _outward_down(_outward_down(r_hat + eta) + _outward_down(t2_lo / 4.0)))
    rad_hi = _outward_up(_outward_up(r_hat + eta) + _outward_up(t2_hi / 4.0))
    if not (math.isfinite(rad_lo) and math.isfinite(rad_hi)):
        return (GateVerdict.UNRESOLVED_NUMERICAL, math.nan, math.nan)
    s_lo = 0.0 if rad_lo == 0.0 else _outward_down(math.sqrt(rad_lo))
    s_hi = 0.0 if rad_hi == 0.0 else _outward_up(math.sqrt(rad_hi))
    ucb_lo = max(0.0, _outward_down(_outward_down(r_hat + (0.0 if t == 0.0 else _outward_down(t * s_lo))) + _outward_down(t2_lo / 2.0)))
    ucb_hi = _outward_up(_outward_up(r_hat + (0.0 if t == 0.0 else _outward_up(t * s_hi))) + _outward_up(t2_hi / 2.0))
    if not (math.isfinite(ucb_lo) and math.isfinite(ucb_hi)):
        return (GateVerdict.UNRESOLVED_NUMERICAL, math.nan, math.nan)

    if ucb_hi <= alpha:
        return (GateVerdict.CERTIFIED_REJECT, ucb_lo, ucb_hi)
    if ucb_lo > alpha:
        return (GateVerdict.CERTIFIED_RETAIN, ucb_lo, ucb_hi)
    return (GateVerdict.UNRESOLVED_NUMERICAL, ucb_lo, ucb_hi)


# ---------------------------------------------------------------------------
# Pillar 3: Bonferroni, Multi-Start & Split Fixed Sequence Testing (`LT05`, `LT06`)
# ---------------------------------------------------------------------------


def bonferroni_ltt(p_values: Sequence[Fraction], delta: Fraction) -> list[int]:
    """`prop:bonferroni`: return sorted rejected indices `{j : p_j <= delta / N}`."""
    n = len(p_values)
    if n == 0:
        return []
    thr = delta / Fraction(n)
    return [j for j, p in enumerate(p_values) if p <= thr]


def uncorrected_ltt_buggy(p_values: Sequence[Fraction], delta: Fraction) -> list[int]:
    """Buggy uncorrected multi-testing `{j : p_j <= delta}` refuted in Witness `W5`."""
    return [j for j, p in enumerate(p_values) if p <= delta]


def fixed_sequence_ltt(
    p_values: Sequence[Fraction],
    delta: Fraction,
    starts: Sequence[int] = (0,),
) -> list[int]:
    """`algo:bf_search`, `prop:bf_search`: multi-start Fixed Sequence Testing at `delta / |J|`."""
    k = len(starts)
    n = len(p_values)
    if k == 0 or n == 0:
        return []
    thr = delta / Fraction(k)
    rejected: set[int] = set()
    for s in starts:
        j = s
        while 0 <= j < n and j not in rejected and p_values[j] <= thr:
            rejected.add(j)
            j += 1
    return sorted(rejected)


def split_fixed_sequence_ltt(
    p_graph: Sequence[Sequence[Fraction]],
    p_test: Sequence[Sequence[Fraction]],
    delta: Fraction,
    n_steps: int = 10,
) -> list[int]:
    """Appendix Split Fixed Sequence Testing: learn ordered path on `p_graph`, test on `p_test`."""
    if len(p_graph) != len(p_test) or not p_graph:
        raise ValueError("p_graph and p_test must have identical nonzero length")
    if n_steps < 1:
        raise ValueError("n_steps must be >= 1")
    path: list[int] = []
    seen: set[int] = set()
    for d in range(n_steps + 1):
        beta = Fraction(d, n_steps)
        best_j = min(
            range(len(p_graph)),
            key=lambda j: (max(abs(p_val - beta) for p_val in p_graph[j]), j),
        )
        if best_j not in seen:
            seen.add(best_j)
            path.append(best_j)
    # Run single-start fixed sequence on fresh test split along learned path
    path_pvals = [multirisk_max_pvalue(p_test[j]) for j in path]
    hit_positions = fixed_sequence_ltt(path_pvals, delta, starts=(0,))
    return sorted(path[pos] for pos in hit_positions)


# ---------------------------------------------------------------------------
# Pillar 4: Bretz SGT & 2D Hamming Balanced Inflow (`LT07`, `LT08`)
# ---------------------------------------------------------------------------


@dataclass
class SgtState:
    """Exact-rational state for Bretz Sequential Graphical Testing (`alg:graphical_fwer`)."""

    active: list[bool]
    alphas: list[Fraction]
    graph: list[list[Fraction]]


def sgt_state_valid(state: SgtState, delta: Fraction) -> bool:
    """Check `SgtValidStateSpec`: nonnegative budgets summing <= delta, zero diagonal, row sums <= 1."""
    n = len(state.active)
    if len(state.alphas) != n or len(state.graph) != n:
        return False
    if any(a < 0 for a in state.alphas):
        return False
    active_budget = sum((state.alphas[i] for i in range(n) if state.active[i]), Fraction(0))
    if active_budget > delta:
        return False
    for k in range(n):
        if len(state.graph[k]) != n or state.graph[k][k] != 0:
            return False
        if any(w < 0 for w in state.graph[k]):
            return False
        row_sum = sum((state.graph[k][j] for j in range(n) if state.active[j]), Fraction(0))
        if row_sum > Fraction(1):
            return False
    return True


def sgt_step(state: SgtState, reject_idx: int) -> SgtState:
    """Exact operational Bretz SGT update upon rejecting node `reject_idx` (`alg:graphical_fwer`)."""
    n = len(state.active)
    if not (0 <= reject_idx < n and state.active[reject_idx]):
        raise ValueError(f"reject_idx {reject_idx} must refer to an active node")
    active_next = [state.active[j] and j != reject_idx for j in range(n)]
    ai = state.alphas[reject_idx]
    alphas_next = [
        (state.alphas[j] + ai * state.graph[reject_idx][j]) if active_next[j] else Fraction(0)
        for j in range(n)
    ]
    graph_next = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for k in range(n):
        if not active_next[k]:
            continue
        prod = state.graph[k][reject_idx] * state.graph[reject_idx][k]
        denom = Fraction(1) - prod
        if denom <= 0:
            continue
        for j in range(n):
            if active_next[j] and k != j:
                num = state.graph[k][j] + state.graph[k][reject_idx] * state.graph[reject_idx][j]
                graph_next[k][j] = num / denom
    return SgtState(active=active_next, alphas=alphas_next, graph=graph_next)


def run_sgt(
    p_values: Sequence[Fraction],
    init_alphas: Sequence[Fraction],
    graph: Sequence[Sequence[Fraction]],
    tie_break: str = "smallest",
) -> tuple[list[int], SgtState]:
    """Run Bretz SGT (`alg:graphical_fwer`) to completion; supports order-invariance testing."""
    n = len(p_values)
    st = SgtState(
        active=[True] * n,
        alphas=list(init_alphas),
        graph=[list(row) for row in graph],
    )
    rejected: list[int] = []
    while True:
        candidates = [i for i in range(n) if st.active[i] and p_values[i] <= st.alphas[i]]
        if not candidates:
            break
        pick = candidates[-1] if tie_break == "largest" else candidates[0]
        rejected.append(pick)
        st = sgt_step(st, pick)
    return (sorted(rejected), st)


def build_fallback_sgt(n: int, delta: Fraction) -> SgtState:
    """Wiens Fallback SGT: uniform `delta / n` initial budgets + chain edges `j -> j + 1`."""
    if n < 1:
        raise ValueError("n must be >= 1")
    alphas = [delta / Fraction(n) for _ in range(n)]
    graph = [[Fraction(1) if j == k + 1 else Fraction(0) for j in range(n)] for k in range(n)]
    return SgtState(active=[True] * n, alphas=alphas, graph=graph)


def hamming_weight_right(grid_n: int, i: int, j: int) -> Fraction:
    """`App. SGT`: `W_{(i,j)->(i,j+1)} = j/(i+j)` for `i+j <= N`, `1` if `i+j > N and i = N`, else `0`."""
    s = i + j
    if s == 0:
        return Fraction(0)
    if s <= grid_n:
        return Fraction(j, s)
    return Fraction(1) if i == grid_n else Fraction(0)


def hamming_weight_up(grid_n: int, i: int, j: int) -> Fraction:
    """`App. SGT`: `W_{(i,j)->(i+1,j)} = i/(i+j)` for `i+j <= N`, `1` if `i+j > N and i < N`, else `0`."""
    s = i + j
    if s == 0:
        return Fraction(0)
    if s <= grid_n:
        return Fraction(i, s)
    return Fraction(1) if i < grid_n else Fraction(0)


def hamming_inflow(grid_n: int, i: int, j: int) -> Fraction:
    """Exact total path-product inflow into `(i, j)` in the `N x N` Hamming SGT (`def:balanced_inflow`)."""
    if i <= 0 or j <= 0:
        return Fraction(0)
    dp = [[Fraction(0) for _ in range(j + 1)] for _ in range(i + 1)]
    dp[1][1] = Fraction(1)
    for r in range(1, i + 1):
        for c in range(1, j + 1):
            if r == 1 and c == 1:
                continue
            acc = Fraction(0)
            if r > 1:
                acc += dp[r - 1][c] * hamming_weight_up(grid_n, r - 1, c)
            if c > 1:
                acc += dp[r][c - 1] * hamming_weight_right(grid_n, r, c - 1)
            dp[r][c] = acc
    return dp[i][j]


def naive_half_split_inflow(i: int, j: int) -> Fraction:
    """Buggy uniform `(1/2, 1/2)` 2D grid inflow refuted in Witness `W8`."""
    if i <= 0 or j <= 0:
        return Fraction(0)
    dp = [[Fraction(0) for _ in range(j + 1)] for _ in range(i + 1)]
    dp[1][1] = Fraction(1)
    half = Fraction(1, 2)
    for r in range(1, i + 1):
        for c in range(1, j + 1):
            if r == 1 and c == 1:
                continue
            acc = Fraction(0)
            if r > 1:
                acc += dp[r - 1][c] * half
            if c > 1:
                acc += dp[r][c - 1] * half
            dp[r][c] = acc
    return dp[i][j]


def build_hamming_sgt_graph(grid_n: int, delta: Fraction) -> SgtState:
    """Construct the full `N x N` 2D Hamming SGT initial state (`delta` concentrated at `(1, 1)`)."""
    if grid_n < 2:
        raise ValueError("grid_n must be >= 2")
    total = grid_n * grid_n
    alphas = [Fraction(0)] * total
    alphas[0] = delta  # node (1, 1) -> flat index 0
    graph = [[Fraction(0) for _ in range(total)] for _ in range(total)]
    for i in range(1, grid_n + 1):
        for j in range(1, grid_n + 1):
            src = (i - 1) * grid_n + (j - 1)
            if j < grid_n:
                dst_r = (i - 1) * grid_n + j
                graph[src][dst_r] = hamming_weight_right(grid_n, i, j)
            if i < grid_n:
                dst_u = i * grid_n + (j - 1)
                graph[src][dst_u] = hamming_weight_up(grid_n, i, j)
    return SgtState(active=[True] * total, alphas=alphas, graph=graph)


# ---------------------------------------------------------------------------
# Pillar 5: Anti-Goodhart Dual-TCB Evaluators (`LT10`)
# ---------------------------------------------------------------------------


def check_dual_tcb_ex_vendor(tier1: int, owned: int) -> bool:
    """Normative ex-vendor Tier-1 <= 5% check."""
    return tier1 * 100 <= 5 * owned


def check_dual_tcb_inclusive_buggy(tier1: int, owned: int, vendor: int) -> bool:
    """Buggy inclusive Tier-1 <= 5% check diluted by vendored LOC."""
    return tier1 * 100 <= 5 * (owned + vendor)
