# LttRiskCert: Pure-Init Lean 4.37.0 Verification of Learn then Test Risk Control (`arXiv:2110.01052`)

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))  
**AI Verification Assistance:** Gemini 4 Neon xHigh (Antigravity); all Lean `4.37.0` proofs, negative controls, exact-rational Python parity checks, and independent multi-kernel replays were machine-verified.  
**Version:** `v1.0.0` (`2026-12-25`, `0 B` GPU) · **Licenses:** Code [`MIT`](../LICENSE), Data [`CC0-1.0`](../LICENSE-DATA-CC0), Docs [`CC-BY-4.0`](../LICENSE-DOCS-CC-BY-4.0)

> **Non-Affiliation Disclaimer:** This technical report represents independent personal research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Anastasios N. Angelopoulos, Stephen Bates, Emmanuel J. Candès, Michael I. Jordan, Lihua Lei, UC Berkeley, Stanford University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Executive Summary

**Learn then Test (LTT)** (Angelopoulos, Bates, Candès, Jordan, and Lei, 2025 [1]) reframes distribution-free, finite-sample risk control for arbitrary (potentially non-monotone) risk functions as a multiple hypothesis testing problem over a candidate hyperparameter grid $`\Lambda = \{\lambda_1, \dots, \lambda_N\}`$. By testing the family of null hypotheses $`\mathcal{H}_j : R(\lambda_j) > \alpha`$ with a family-wise error rate (FWER) controlling procedure at level $`\delta`$, any post-selected configuration $`\hat{\lambda} \in \widehat{\Lambda}`$ yields an $`(\alpha, \delta)`$-risk-controlling prediction (RCP).

`LttRiskCert` formalizes and cross-verifies the core mathematical foundations of Angelopoulos et al. [1] inside a standalone **Pure-`Init` Lean `4.37.0`** tower (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) consuming **8 / 13 pillars** of verbatim vendored `ConstellationCore v1.7.0` (`RatQ`, `RatInterval`, `Protocol`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `38` canon references, `0` duplicate candidates, `PIN_VERIFIED`). Across **18 positive Lean modules** (`17` project-owned + `1` vendored canon), `LttRiskCert` proves **129 audited project-owned public theorems** (`13 []`, `116 [propext]`), mirrors **28 anonymous headline `example`s** and **60 `#guard_msgs` axiom pins** (`11 []`, `49 [propext]`) in `lean/Challenge.lean` for Palomar 5-kernel replay, refutes **8 / 8** adversarial failure modes (`W1`–`W8`) via `ConstellationCore.BugCert` and **9 / 9** lowercase failing negative controls under `lean/neg/`, verifies **144 / 144** Lean-emitted balanced exact-rational golden vectors bit-for-bit against a stdlib-only Python engine (`306` exact rational scalar comparisons, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`), executes **4 / 4** adversarial red-team suites (`RT1`–`RT4`), and enforces an **Anti-Goodhart Dual-TCB** Tier-1 boundary of **`0.6999%`** (`42 / 6,001` project-owned code LOC excluding `4,806` LOC vendored canon; `0`-LOC delta against `rc trust-audit boundary`).

---

## 2. Five-Pillar Formal Architecture & Exact Theorem Ledger

All theorems are proved constructively over finite-support rational probability spaces `LttRiskCert.Spec.ProbLawSpec` (`Fin m → RatQ` with $`w(\omega) \ge 0`$ and $`\sum_\omega w(\omega) = 1`$) via `ConstellationCore.LinAlg.sumFinRatQ` and branch-free `eventWeight`, eliminating `Classical.choice` and `Quot.sound` while capturing arbitrary finite-sample calibration laws and arbitrary p-value dependence.

### 2.1 Pillar 1 — Master LTT Theorem & Multi-Risk Max p-Values (`LT01`, `LT02`)

In `lean/LttRiskCert/Proofs/LttMaster.lean` (`7` theorems: `1 []`, `6 [propext]`):

- **`LttRiskCert.Proofs.LttMaster.thm_master_multiple_testing_simultaneous`** (`thm:master-multiple-testing`, `eq:fwer_control` [1]): Proves exact event duality between no false discovery and simultaneous safety of every rejected configuration (including vacuous safety of the empty rejection set $`\sup_\emptyset = -\infty`$ in `LttRiskCert.Proofs.LttMaster.empty_rejection_vacuously_safe`), showing that FWER control at level $`\delta`$ implies $`\mathbb{P}(\forall j \in \widehat{\Lambda},\ R(\lambda_j) \le \alpha) \ge 1 - \delta`$.
- **`LttRiskCert.Proofs.LttMaster.thm_master_multiple_testing_rcp`** (`def:rcp` [1]): Proves that for **any** data-dependent post-selector `pick` choosing an element of $`\widehat{\Lambda}(\omega)`$ whenever $`\widehat{\Lambda}(\omega) \neq \emptyset`$, $`\mathcal{T}_{\text{pick}}`$ satisfies Tier-1 `LttRiskCert.Spec.RcpSpec`.
- **`LttRiskCert.Proofs.LttMaster.prop_multirisk_max_pvalue`** (`prop:multirisk-pvalue` [1]): Proves that for $`M + 1`$ simultaneous risks under composite null $`\exists l,\ R_l(\lambda_j) > \alpha_l`$, the coordinate-wise maximum $`p_j := \max_l p_{j,l}`$ discharges Tier-1 `LttRiskCert.Spec.MultiRiskValidSpec` with **zero Bonferroni penalty** across the $`M + 1`$ risk dimensions.

### 2.2 Pillar 2 — Hoeffding–Bentkus Hybridization & Uniform Self-Normalized UCB (`LT03`, `LT04`)

In `lean/LttRiskCert/Proofs/HbUniform.lean` (`11` theorems: `0 []`, `11 [propext]`):

- **`LttRiskCert.Proofs.HbUniform.hb_comonotone_min_valid`** (`cor:hb-p-value` [1, 3, 4, 5]): Proves why taking $`p_j^{\mathrm{HB}} = \min(p_j^H, p_j^B)`$ incurs **zero factor-of-2 union-bound penalty**: via `LttRiskCert.Proofs.HbUniform.hb_comonotone_nested_events`, any two monotone non-decreasing functions of the same scalar empirical risk $`\widehat{R}_j`$ have nested sublevel events, so $`\mathbb{P}(\min(p_1, p_2) \le u) \le \max(\mathbb{P}(p_1 \le u), \mathbb{P}(p_2 \le u)) \le u`$, discharging Tier-1 `LttRiskCert.Spec.ComonotoneMinValidSpec`.
- **Clamped Pinsker KL, Padé Sandwich & Pillar 13 `RatInterval` Gate:** `LttRiskCert.Proofs.HbUniform.hbPinskerLower_eq_zero_of_ge` and `LttRiskCert.Proofs.HbUniform.hbHoeffdingRatUpper_eq_one_of_ge` prove that clamping $`a = \widehat{R}_j \wedge \alpha`$ forces zero KL divergence and unit p-value whenever $`\widehat{R}_j \ge \alpha`$. `LttRiskCert.Proofs.HbUniform.hbRelGap_pade_sandwich` applies `ConstellationCore.Protocol.log_tangent_sandwich` to the clamped relative risk gap, and `LttRiskCert.Proofs.HbUniform.hbHoeffdingInterval_cert_sound` certifies outward Pillar 13 `RatInterval.QInterval` rejection gates.
- **Uniform Concentration & Self-Normalized UCB Inversion (`LT04`):** `LttRiskCert.Proofs.HbUniform.thm_master_uniform_rcp` discharges Tier-1 `LttRiskCert.Spec.UniformUcbRcpSpec` (`thm:master-uniform` [1]). `LttRiskCert.Proofs.HbUniform.cor_normalized_vapnik_ucb_inversion` constructively proves the exact algebraic square-root inversion $`R - t s_1 \le \widehat{R} \implies R \le \widehat{R} + t s_2 + t^2 / 2`$ (where $`s_1^2 = R + \eta`$ and $`s_2^2 = \widehat{R} + \eta + t^2/4`$), and `LttRiskCert.Proofs.HbUniform.cor_normalized_vapnik_optimal_x` proves exact attainment $`R^+ = \alpha`$ at the optimal empirical threshold $`x(\eta; \delta) = \alpha - t s_\alpha`$.

### 2.3 Pillar 3 — Bonferroni, Fixed Sequence & Split Fixed Sequence Testing (`LT05`, `LT06`)

In `lean/LttRiskCert/Proofs/FixedSequence.lean` (`6` theorems: `1 []`, `5 [propext]`, plus `1` helper in `Spec/FixedSequence.lean`):

- **`LttRiskCert.Proofs.FixedSequence.prop_bonferroni_fwer`** (`prop:bonferroni` [1]): Proves FWER control $`\le \delta`$ for $`p_j \le \delta / (N + 1)`$ under arbitrary dependence via `LttRiskCert.eventProb_anyFin_le_sum`.
- **`LttRiskCert.Proofs.FixedSequence.prop_fixed_sequence_single_fwer`** & **`LttRiskCert.Proofs.FixedSequence.prop_fixed_sequence_J1_exact_eq`** (`algo:bf_search`, `prop:fixed_sequence_J=1` [1]): Constructively identifies the minimum null index $`j^* \ge \mathrm{start}`$ via `firstTrueFrom`, proving finite-sample inclusion $`\{\text{false discovery}\} \subseteq \{p_{j^*} \le \text{thr}\}`$ (yielding FWER $`\le \delta`$) and proving exact equality $`\mathrm{FWER} = \mathbb{P}(p_{j^*} \le \delta)`$ whenever all preceding non-nulls $`i < j^*`$ reject.
- **`LttRiskCert.Proofs.FixedSequence.prop_multistart_fixed_sequence_fwer`** (`prop:bf_search` [1]): Proves multi-start Fixed Sequence Testing over $`|\mathcal{J}| = K + 1`$ initializations at per-chain budget $`\delta / (K + 1)`$ controls FWER $`\le \delta`$ independently of total grid cardinality $`N`$.
- **`LttRiskCert.Proofs.FixedSequence.prop_split_fixed_sequence_fwer`** (Appendix Split Fixed Sequence [1]): Proves that testing any fixed path learned exclusively on a disjoint split $`\mathcal{I}_{\mathrm{graph}}`$ sequentially on $`\mathcal{I}_{\mathrm{testing}}`$ controls FWER $`\le \delta`$.

### 2.4 Pillar 4 — Bretz Sequential Graphical Testing & 2D Hamming Balanced Inflow (`LT07`, `LT08`)

In `lean/LttRiskCert/Proofs/GraphicalTesting.lean` (`13` theorems: `0 []`, `13 [propext]`):

- **Operational `Protocol.TransSys` Reachability (`alg:graphical_fwer` [1, 2]):** Models Bretz Sequential Graphical Testing (`SgtState N`, `sgtStepState`) strictly operationally with zero invariants embedded inside the step relation. Proves `LttRiskCert.Proofs.GraphicalTesting.sgt_step_alpha_mono` (remaining budgets never decrease), `LttRiskCert.Proofs.GraphicalTesting.sgt_step_budget_conserved` ($`\sum_{j \in \mathrm{active}'} \alpha'_j \le \sum_{j \in \mathrm{active}} \alpha_j`$), and `LttRiskCert.Proofs.GraphicalTesting.sgt_step_row_substochastic` (exact cancellation of $`1 - G_{k,i} G_{i,k} > 0`$ preserving $`\sum_j G'_{k,j} \le 1`$). Composes these via `ConstellationCore.Protocol.inv_holds_all_reachable` in `LttRiskCert.Proofs.GraphicalTesting.sgt_inv_holds_all_reachable` (discharging Tier-1 `LttRiskCert.Spec.SgtValidStateSpec` for all reachable states) and proves monotone non-rollback progress via `LttRiskCert.Proofs.GraphicalTesting.sgt_rejected_count_mono` (`Protocol.EpochMono`).
- **Closed-Testing FWER & Canonical Specializations:** `LttRiskCert.Proofs.GraphicalTesting.prop_sgt_fwer_of_closed_budget` (`prop:sgt` [1, 2]) establishes FWER $`\le \delta`$ from reachable intersection-test budgets dominating active nulls, while `LttRiskCert.Proofs.GraphicalTesting.bonferroni_is_valid_sgt` and `LttRiskCert.Proofs.GraphicalTesting.fallback_is_valid_sgt` certify Bonferroni and Wiens Fallback [6] as valid SGT initial states.
- **Universal 2D Hamming Balanced Inflow (`def:balanced_inflow` [1]):** `LttRiskCert.Proofs.GraphicalTesting.hamming_interior_row_sum_eq_one` proves exact interior row-stochasticity $`W_{\mathrm{right}} + W_{\mathrm{up}} = 1`$, and `LttRiskCert.Proofs.GraphicalTesting.hamming_balanced_inflow_universal` proves by pure structural recursion (zero `WellFounded.fix`, zero `Quot.sound`) that for every grid size $`N`$ and every node $`(i, j)`$ with $`1 \le i`$, $`1 \le j`$, $`i + j \le N + 1`$, $`(i + j - 1) \cdot \mathrm{inflow}(N, i, j) = 1`$, discharging Tier-1 `LttRiskCert.Spec.BalancedInflowSpec`.

### 2.5 Pillar 5 — Compositional Safety Crown, Dual-TCB & 8 `BugCert` Disproofs (`LT09`, `LT10`, `W1`–`W8`)

In `lean/LttRiskCert/Proofs/CompositionalSafety.lean` (`5` theorems: `3 []`, `2 [propext]`), `lean/LttRiskCert/BugInjection/LttFailureDisproofs.lean` (`12` theorems: `6 []`, `6 [propext]`), and `lean/LttRiskCert.lean` (`1` theorem: `0 []`, `1 [propext]`):

- **`LttRiskCert.Proofs.CompositionalSafety.ltt_four_pillar_crown`** conjoins Pillars P1–P4 into a single theorem alongside `LttRiskCert.Proofs.CompositionalSafety.anti_goodhart_dual_tcb_dominance`, `LttRiskCert.Proofs.CompositionalSafety.ltt_certcomb_risk_threshold_zip`, `LttRiskCert.Proofs.CompositionalSafety.ltt_wirejson_lf_hygiene`, and `LttRiskCert.Proofs.CompositionalSafety.ltt_parity_table_sound`.
- **Eight Constructive Failure Disproofs (`W1`–`W8`):** Refutes anti-conservative p-values (`LttRiskCert.BugInjection.bug_w1_invalid_pvalue_disproof`), multi-risk min-aggregation (`LttRiskCert.BugInjection.bug_w2_multirisk_min_disproof`), unclamped Pinsker KL and non-comonotone min (`LttRiskCert.BugInjection.bug_w3_unclamped_kl_and_noncomonotone_disproof`), naive empirical-risk selection (`LttRiskCert.BugInjection.bug_w4_naive_empirical_risk_disproof`), uncorrected multi-testing (`LttRiskCert.BugInjection.bug_w5_uncorrected_multitest_disproof`), data-snooped / skip-past-fail fixed sequence (`LttRiskCert.BugInjection.bug_w6_snooped_or_skip_disproof`), over-stochastic SGT edge inflation via symmetric `BugCert.obsSys` clean-vs-buggy reachability separation (`LttRiskCert.BugInjection.bug_w7_sgt_obsSys_clean_and_buggy_separate`), and naive `1/2`-split 2D inflow imbalance (`LttRiskCert.BugInjection.bug_w8_naive_half_split_imbalanced_disproof`), plus `LttRiskCert.BugInjection.anti_goodhart_vendor_gaming_disproof`, `LttRiskCert.BugInjection.pairwise_eight_witnesses_distinct` (`28` pairs), `LttRiskCert.BugInjection.bugcert_all_eight_slots_pass`, and `LttRiskCert.lttriskcert_frontier_complete_pack`.

### 2.6 Per-Module Axiom Split (`lean/VerifyAxioms.lean`)

| Namespace / Module Group | Total Public Theorems | Zero-Axiom `[]` | `[propext]` Only | Disallowed Axioms |
| :--- | :---: | :---: | :---: | :---: |
| `LttRiskCert` (`Core.lean`: `73` (`2` / `71`) + `LttRiskCert.lean`: `1` (`0` / `1`)) | `74` | `2` | `72` | `0` |
| `LttRiskCert.Spec` (`Spec/FixedSequence.lean`) | `1` | `0` | `1` | `0` |
| `LttRiskCert.Proofs.LttMaster` | `7` | `1` | `6` | `0` |
| `LttRiskCert.Proofs.HbUniform` | `11` | `0` | `11` | `0` |
| `LttRiskCert.Proofs.FixedSequence` | `6` | `1` | `5` | `0` |
| `LttRiskCert.Proofs.GraphicalTesting` | `13` | `0` | `13` | `0` |
| `LttRiskCert.BugInjection` (`LttFailureDisproofs.lean`) | `12` | `6` | `6` | `0` |
| `LttRiskCert.Proofs.CompositionalSafety` | `5` | `3` | `2` | `0` |
| **Total Audited Project Public Theorems** | **`129`** | **`13`** | **`116`** | **`0`** |

---

## 3. Exact Lean-to-Python Parity, Red-Team & Read-Only Channel-1 Results

1. **Bit-Exact Golden Parity (`artifacts/parity_receipt.json`):** `lean/EmitGoldenVectors.lean` emits **144** balanced exact-rational vectors across **8 families × 18 vectors** (`9` accept / `9` reject per family) via `ConstellationCore.WireJson`. Zero-dependency `python/ltt_risk_engine.py` matches **`144 / 144`** vectors across **`306`** exact rational scalar comparisons (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `PASS_EXACT_PARITY`).
2. **4-Class Adversarial Red-Team Stress Suite (`artifacts/redteam_receipt.json`, `0 B` GPU):**
   - **RT1 (V-Shaped Synthetic AR(1), `40` grid points, `n = 500`, `corr = 0.9`, `alpha = 0.20`, `delta = 0.10`, `40` trials):** Naive empirical-risk selection (`W4`) breaches FWER (`0.45 > 0.10`), while Bonferroni, Multi-Start Fixed Sequence, and Wiens Fallback SGT maintain `0.0` empirical FWER with strictly positive power (mean rightmost endpoint: Fallback SGT `25.875` ≥ Multi-Start FS `25.55` ≥ Bonferroni `25.10`; mean rejected set size: Fallback SGT `11.90` > Bonferroni `11.125`).
   - **RT2 (Multi-Risk & Split Fixed Sequence):** Confirms `max_l p_{j,l}` rejects `0` unsafe composite nulls while `min_l p_{j,l}` (`W2`) falsely certifies; confirms clean Fixed Sequence maintains FWER `1/5 ≤ 1/5` while same-split data-snooped sorting (`W6`) inflates FWER to `2/5 > 1/5`; verifies Split Fixed Sequence selects `[0, 1]` cleanly on disjoint splits.
   - **RT3 (SGT Order-Invariance & Hamming Grid):** Verifies exact 6-permutation order-invariance of Bretz SGT (all `6` elimination orders yield identical final budget `1/10`), verifies exact balanced inflow `1 / (i + j - 1)` across all **`119`** lower-triangle nodes for `N = 2..8`, and reproduces `W7` (`3/20 > 1/10`) and `W8` (`1/4, 1/2 ≠ 1/3`).
   - **RT4 (Exact Bentkus CDF & Outward IEEE-754 Interval Gates):** Verifies exact rational `bentkus_exact_binom_cdf`, fail-closed `CERTIFIED_REJECT` / `CERTIFIED_RETAIN` / `UNRESOLVED_NUMERICAL` (on `NaN`/`inf`) transitions for both Hoeffding–Bentkus and Uniform UCB interval gates, plus `W3` (`32/25` vs `0`) and `W5` (`3/5` vs `0`).
3. **Strictly Read-Only Channel-1 Connectome Audit (`artifacts/channel1_connectome_ltt_audit.json`, `?mode=ro`, `0` writes, `0 B` GPU):** Evaluates `75` live resolved EV calibration rows (`alpha = 1/4, delta = 1/10`) across a 10-threshold grid, where Bonferroni (`delta/10 = 0.01`) certifies `0 / 10` thresholds while Fixed Sequence certifies **`6 / 10`**, Multi-Start Fixed Sequence certifies **`5 / 10`**, and Split Fixed Sequence certifies **`1 / 10`** with zero invariant breaches; includes a deterministic offline CI fallback fixture.

---

## 4. Trust Boundary & Reproducibility

As detailed in [`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md), Anti-Goodhart Dual-TCB accounting isolates human-audited Tier-1 specifications (`lean/LttRiskCert/Spec/SecuritySpec.lean`, `42` LOC, `10` predicates, `0` orphaned, zero project Tier-2 imports) to **`0.6999%`** (`<= 5.00%`) of the `6,001` project-owned code LOC (`4,806` LOC of vendored `ConstellationCoreSingle.lean v1.7.0` strictly excluded from the Tier-1 denominator; `10,807` positive full-repo LOC, `0.3886%`; `10,834` total scanned LOC across `37` files including `27` LOC in `9` lowercase negative controls, **`0`-LOC delta** vs. `rc trust-audit boundary`). All checks run deterministically offline via `python -B scripts/verify_all.py --strict` with zero GPU usage.

---

## References

1. Anastasios N. Angelopoulos, Stephen Bates, Emmanuel J. Candès, Michael I. Jordan, and Lihua Lei. *Learn then test: Calibrating predictive algorithms to achieve risk control*. The Annals of Applied Statistics, 19(2):1641–1662, 2025. DOI: `10.1214/24-AOAS1998`.
2. Frank Bretz, Willi Maurer, Werner Brannath, and Martin Posch. *A graphical approach to sequentially rejective multiple test procedures*. Statistics in Medicine, 28(4):586–604, 2009. DOI: `10.1002/sim.3495`.
3. Stephen Bates, Anastasios Angelopoulos, Lihua Lei, Jitendra Malik, and Michael Jordan. *Distribution-free, risk-controlling prediction sets*. Journal of the ACM, 68(6):43:1–43:34, 2021. DOI: `10.1145/3478535`.
4. Wassily Hoeffding. *Probability inequalities for sums of bounded random variables*. Journal of the American Statistical Association, 58(301):13–30, 1963. DOI: `10.1080/01621459.1963.10500830`.
5. Vidmantas Bentkus. *On Hoeffding's inequalities*. The Annals of Probability, 32(2):1650–1673, 2004. DOI: `10.1214/009117904000000360`.
6. Brian L. Wiens. *A fixed sequence Bonferroni procedure for testing multiple endpoints*. Pharmaceutical Statistics, 2(3):211–215, 2003. DOI: `10.1002/pst.64`.
7. Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language*. CADE 28, Lecture Notes in Computer Science, vol. 12699, pp. 625–635, 2021. DOI: `10.1007/978-3-030-79876-5_37`.
