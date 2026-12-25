# LttRiskCert Trusted Computing Base (Anti-Goodhart Dual-TCB)

This document audits the exact Trusted Computing Base (TCB) of `lttriskcert-frontier` (`LttRiskCert`, `arXiv:2110.01052`), reconciling AST-hardened `scripts/trust_audit.py` against Connectome `rc trust-audit boundary` (**`0`-LOC delta across all `37` scanned code files**, `0 sorry`, `beta_audit = 0.0%`). Independent personal research by Jordan D. Endres with AI assistance from Gemini 4 Neon xHigh; not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2110.01052`, UC Berkeley, Stanford University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Anti-Goodhart Dual-TCB Summary

Under our **Anti-Goodhart Dual-TCB** rule, vendored shared libraries (`lean/Vendor/ConstellationCoreSingle.lean`, `ConstellationCore v1.7.0`, Zenodo DOI [`10.5281/zenodo.25640207`](https://doi.org/10.5281/zenodo.25640207), Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872), LF SHA-256 `f1261bfb6b39d71161e673a1c447171d803416b15adb33073d1473a6ceac169b`, `265,672` B, `5,968` raw lines / `4,806` stripped code LOC) and negative-control test files (`lean/neg/neg_*.lean`, `27` LOC) are **strictly excluded** from the project-owned Tier-1 denominator so neither vendored code nor failing control scripts can artificially dilute the human-audited specification budget (`<= 5.00%`).

### 4-Strata Project-Owned Accounting (Normative Tier-1 Budget)

| Stratum | Scope | Files | Stripped Code LOC | Share of Project LOC |
| :---: | :--- | :---: | :---: | :---: |
| **Stratum 1** | **Tier-1 Normative Spec** (`lean/LttRiskCert/Spec/SecuritySpec.lean`) | `1` | **`42`** | **`0.6999%`** (`<= 5.00%`) |
| **Stratum 2** | **Tier-2 Models & Pillar Specs** (`Core.lean` + `Spec/*.lean`) | `6` | `997` | `16.6139%` |
| **Stratum 3** | **Disjoint Lean Proofs, BugCert & Harnesses** (`Proofs/*.lean`, `BugInjection/*.lean`, `LttRiskCert.lean`, `VerifyAxioms.lean`, `Challenge.lean`, `EmitGoldenVectors.lean`) | `10` | `2,706` | `45.0925%` |
| **Stratum 4** | **Safe Host Python** (`python/`, `scripts/`, `tests/`) | `10` | `2,256` | `37.5937%` |
| **Total (Project)** | **4-Strata Project-Owned Positive Total** | **`27`** | **`6,001`** | **`100.0000%`** |

### 5-Strata Full-Repository Sum & `rc trust-audit boundary` Reconciliation

| Accounting View | Stripped Code LOC | Formula / Reconciliation |
| :--- | :---: | :--- |
| **Stratum 5 (Vendored Canon, Excluded)** | `4,806` | `lean/Vendor/ConstellationCoreSingle.lean` (`v1.7.0`, `PIN_VERIFIED`, `8/13` pillars, `38` canon refs, `0` duplicates) |
| **Positive 5-Strata Full-Repo Total** | **`10,807`** | `6,001 + 4,806 = 10,807` (full-repo Tier-1 ratio `42 / 10,807 = 0.3886%`) |
| **Lowercase Negative Controls (`lean/neg/`)** | `27` | `9` failing kernel refutation controls (`3` LOC each, `0 sorry`) |
| **`rc trust-audit boundary` (`machine_verified_loc`)** | `8,578` | `42 + 997 + 2,706 + 4,806 + 27 = 8,578` across `27` Lean files (`0 sorry`, `0` boundary items) |
| **`rc trust-audit boundary` (`safe_host_loc`)** | `2,256` | Exact match across `10` Python files (`0` `eval`/`exec`/`shell=True`/`os.system`/`ctypes` calls) |
| **LOC Delta (`scripts/trust_audit.py` vs. `rc`)** | **`0`** | `files_scanned = 37`, `total_loc = 10,834`, `beta_audit = 0.0%`, verdict `PASS_BOUNDARY_WITHIN_BUDGET` |

---

## 2. Transitive Tier-1 Import Closure

`lean/LttRiskCert/Spec/SecuritySpec.lean` imports **strictly** `Vendor.ConstellationCoreSingle` and zero project-owned Tier-2 modules. Consequently, the **transitive project-owned Tier-1 import closure** equals `SecuritySpec.lean` alone: **`42` LOC (`0.6999%`)**.

All 10 normative `Prop` definitions in `SecuritySpec.lean` (`ProbLawSpec`, `ValidPValueSpec`, `FwerControlSpec`, `RcpSpec`, `MultiRiskValidSpec`, `ComonotoneMinValidSpec`, `UniformUcbRcpSpec`, `SgtValidStateSpec`, `BalancedInflowSpec`, and `AntiGoodhartDualTcbSpec`) contain zero `ite` branches inside `Prop`, never call Tier-2 solver implementations in hypotheses, and have **0 orphaned predicates** (every predicate is discharged by universal theorems in `Proofs/` and mirrored in `lean/Challenge.lean`).

---

## 3. Complete Per-File LOC Ledger (`artifacts/trust_boundary_report.json`)

| File | Stratum | Stripped Code LOC |
| :--- | :--- | :---: |
| `lean/LttRiskCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | `42` |
| `lean/LttRiskCert/Core.lean` | Stratum 2 (Tier-2 Model) | `729` |
| `lean/LttRiskCert/Spec/GraphicalTesting.lean` | Stratum 2 (Tier-2 Model) | `95` |
| `lean/LttRiskCert/Spec/HbUniform.lean` | Stratum 2 (Tier-2 Model) | `55` |
| `lean/LttRiskCert/Spec/CompositionalSafety.lean` | Stratum 2 (Tier-2 Model) | `44` |
| `lean/LttRiskCert/Spec/FixedSequence.lean` | Stratum 2 (Tier-2 Model) | `39` |
| `lean/LttRiskCert/Spec/LttMaster.lean` | Stratum 2 (Tier-2 Model) | `35` |
| `lean/LttRiskCert/Proofs/GraphicalTesting.lean` | Stratum 3 (Disjoint Proofs) | `703` |
| `lean/LttRiskCert/Proofs/HbUniform.lean` | Stratum 3 (Disjoint Proofs) | `515` |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Disjoint Proofs) | `375` |
| `lean/LttRiskCert/Proofs/FixedSequence.lean` | Stratum 3 (Disjoint Proofs) | `284` |
| `lean/Challenge.lean` | Stratum 3 (Disjoint Proofs) | `229` |
| `lean/LttRiskCert/BugInjection/LttFailureDisproofs.lean` | Stratum 3 (Disjoint Proofs) | `208` |
| `lean/LttRiskCert/Proofs/LttMaster.lean` | Stratum 3 (Disjoint Proofs) | `145` |
| `lean/VerifyAxioms.lean` | Stratum 3 (Disjoint Proofs) | `130` |
| `lean/LttRiskCert/Proofs/CompositionalSafety.lean` | Stratum 3 (Disjoint Proofs) | `79` |
| `lean/LttRiskCert.lean` | Stratum 3 (Disjoint Proofs) | `38` |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon, Excluded) | `4,806` |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host) | `461` |
| `python/ltt_risk_engine.py` | Stratum 4 (Safe Host) | `399` |
| `python/redteam_suite.py` | Stratum 4 (Safe Host) | `319` |
| `python/verify_parity.py` | Stratum 4 (Safe Host) | `264` |
| `scripts/verify_all.py` | Stratum 4 (Safe Host) | `258` |
| `scripts/channel1_connectome_ltt_audit.py` | Stratum 4 (Safe Host) | `189` |
| `tests/test_ltt_risk_cert.py` | Stratum 4 (Safe Host) | `161` |
| `tests/test_red_team_and_governance.py` | Stratum 4 (Safe Host) | `111` |
| `scripts/build_comparator.py` | Stratum 4 (Safe Host) | `94` |
| `python/__init__.py` | Stratum 4 (Safe Host) | `0` |

---

## 4. Scanner Hard-Negative Self-Tests & Negative Controls

- **AST-Hardened Hard-Negative Scanner Self-Tests (`20 / 20` PASS via `scripts/trust_audit.py --self-test`):** covers Anti-Goodhart vendor exclusion (`anti_goodhart_vendor_excluded`), Lean lexer edge cases (`"--"` in strings, `'"'` char literals, primed identifiers), Lean trust-bypass keywords (`axiom`, `unsafe`, `opaque`, `partial`, `@[extern]`, `@[csimp]`), and Python AST bypasses (`eval`, `compile`, `importlib`, `pickle`/`marshal`, `ctypes`, aliased `os.system`, `getattr`, and non-`False` `shell=` kwargs) with zero file exemptions.
- **Lean Negative Controls (`9 / 9` genuine `rc = 1` kernel refutations under `lean/neg/`):**
  - `neg_01_invalid_pvalue_claimed_safe.lean`
  - `neg_02_multirisk_min_claimed_safe.lean`
  - `neg_03_unclamped_kl_claimed_zero.lean`
  - `neg_04_naive_empirical_risk_claimed_safe.lean`
  - `neg_05_uncorrected_multitest_claimed_fwer.lean`
  - `neg_06_snooped_order_claimed_fwer.lean`
  - `neg_07_overstochastic_sgt_claimed_safe.lean`
  - `neg_08_naive_half_split_claimed_balanced.lean`
  - `neg_09_dual_tcb_vendor_gaming_claimed_valid.lean`

---

## 5. Modeling Boundaries & Explicit Assumptions

1. **Lean Kernel & Multi-Kernel Replay TCB:** Trust in the mathematical proofs rests on the Lean `4.37.0` Pure-`Init` kernel independently cross-checked by the Palomar 5-kernel replay suite (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`) over axioms strictly $`\subseteq \{\mathrm{propext}\}`$.
2. **Finite-Support Probability Laws (`Fin m → RatQ`):** All probability-theoretic theorems in `LttRiskCert` are proved constructively over arbitrary finite-support rational probability spaces (`ProbLawSpec w`), avoiding measure-theoretic `Classical.choice` while capturing every finite-sample calibration dataset and arbitrary p-value dependence structure.
3. **Finite-Sample Sharpness of `prop:fixed_sequence_J=1`:** In finite samples where a preceding non-null $`i < j^*`$ can fail to reject ($`p_i > \delta`$), the exact single-start Fixed Sequence false-discovery event is $`\{\forall i \le j^*, p_i \le \delta\} \subseteq \{p_{j^*} \le \delta\}`$ (`prop_fixed_sequence_single_fwer`), achieving exact equality $`\mathrm{FWER} = \mathbb{P}(p_{j^*} \le \delta)`$ whenever all preceding non-nulls reject (`prop_fixed_sequence_J1_exact_eq`, e.g., $`j^* = 0`$ or asymptotically as $`n \to \infty`$).
4. **SGT Closed-Testing Bridge & Exact-Rational vs. Outward-Interval Arithmetic:** `sgt_inv_holds_all_reachable` proves operationally that every reachable Bretz SGT state preserves non-negative budgets summing to $`\le \delta`$ and row sub-stochasticity $`\sum_j G_{k,j} \le 1`$, while `prop_sgt_fwer_of_closed_budget` proves FWER control from any closed-testing intersection budget dominating active nulls (`RT3` additionally verifies exact permutation order-invariance across all `3! = 6` elimination orders). Empirical transcendental Hoeffding–Bentkus and self-normalized UCB evaluations in `python/ltt_risk_engine.py` are guarded by fail-closed outward IEEE-754 interval brackets (`math.nextafter`) returning `UNRESOLVED_NUMERICAL` on boundary straddles or non-finite inputs.
5. **Channel-1 Read-Only Isolation:** `scripts/channel1_connectome_ltt_audit.py` copies local SQLite telemetry into a disposable `TemporaryDirectory()` opened strictly via `?mode=ro` + `PRAGMA query_only = ON`, never mutates external state (`external_writes = 0`, `gpu_vram_mib = 0`), and ships a deterministic CI fallback fixture.
