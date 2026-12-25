<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="LttRiskCert v1.0.0: Pure-Init Lean 4.37.0 Verification of Learn then Test Risk Control (arXiv:2110.01052)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25640207) · [`eclosurecert-frontier`](https://doi.org/10.5281/zenodo.25641149) · [`conformalpidcert-frontier`](https://doi.org/10.5281/zenodo.25641189) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# LttRiskCert: Pure-`Init` Lean `4.37.0` Verification of Learn then Test Risk Control (`arXiv:2110.01052`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![ConstellationCore v1.7.0](https://img.shields.io/badge/ConstellationCore-v1.7.0%20(8%2F13%20Pillars)-0D7A44)](https://doi.org/10.5281/zenodo.25640207)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-144%2F144%20(r%3D1.0)-7C3AED)](artifacts/parity_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.6999%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formal verification and zero-dependency Python exact-rational / outward-interval reference engine for **Anastasios N. Angelopoulos, Stephen Bates, Emmanuel J. Candès, Michael I. Jordan, and Lihua Lei ([`arXiv:2110.01052`](https://arxiv.org/abs/2110.01052), *The Annals of Applied Statistics* 2025, 19(2):1641–1662)**, *"Learn then Test: Calibrating Predictive Algorithms to Achieve Risk Control"*.

Consumes **8 / 13 pillars** of verbatim vendored **`ConstellationCore v1.7.0`** (`RatQ`, `RatInterval`, `Protocol`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `38` canon refs, `0` duplicates, `PIN_VERIFIED`) across five formal pillars (`P1`–`P5`), proving `129` project-owned public theorems, `8` constructive `BugCert` failure disproofs (`W1`–`W8`), and **`144 / 144`** bit-exact Lean-to-Python golden vectors (`306` exact rational comparisons, `r = 1.0`, `0.0` drift).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean `4.37.0` Proof Tower (`lean/`)** | **18** positive modules (`17` project + `1` vendored `ConstellationCore v1.7.0`), **129** project public theorems (`13 []`, `116 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **28** anonymous `example`s, **60** `#guard_msgs` pins (`11 []`, `49 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Exact Lean-to-Python Golden Parity** | **144 / 144** balanced exact-rational vectors (`8` families × `18`: `9` accept, `9` reject) emitted via `ConstellationCore.WireJson`, verified against zero-dep `python/ltt_risk_engine.py` (`306` scalars, `r = 1.0`, `0.0` drift) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) · [`python/ltt_risk_engine.py`](python/ltt_risk_engine.py) |
| **Red-Team Suite & Channel-1 LTT Audit** | **4 / 4** adversarial classes (`RT1`–`RT4`: V-shaped AR `naive_emp` FWER `0.45 > 0.10` vs. `0.0` FWER; `119` exact Hamming nodes `N=2..8`); strictly read-only Channel-1 audit (`?mode=ro`, `0` writes, `0 B` GPU, Fixed Sequence `6/10` vs. Bonferroni `0/10` on `75` live EV rows) | [`artifacts/redteam_receipt.json`](artifacts/redteam_receipt.json) · [`artifacts/channel1_connectome_ltt_audit.json`](artifacts/channel1_connectome_ltt_audit.json) |
| **Anti-Goodhart Dual TCB (`0`-LOC Delta vs. `rc`)** | **Tier-1:** `42` LOC (**`0.6999%`** `<= 5.00%` of `6,001` project LOC) · **Tier-2:** `997` LOC · **Proofs:** `2,706` LOC · **Safe Host:** `2,256` LOC · **Vendor (`4,806` LOC):** excluded (`10,807` positive full-repo, `0.3886%`; `10,834` total across `37` files with `27` LOC `lean/neg/`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **BugCert Disproofs, Neg Controls & Governance** | **8 / 8** `BugCert` disproofs (`W1`–`W8`) incl. symmetric `obsSys` SGT separation; **9 / 9** lowercase `lean/neg/neg_01..09_*.lean` kernel refutations (`rc = 1`); **20 / 20** AST `trust_audit` self-tests; **18 / 18** pytest; `0` `ruff`/`ty` issues; `rc reuse-audit` `PIN_VERIFIED` | [`scripts/verify_all.py`](scripts/verify_all.py) · [`artifacts/verify_all_report.json`](artifacts/verify_all_report.json) |

## Five-Pillar Formal Tower (`lean/LttRiskCert/`)

| Pillar | Lean Module | Certified Theorems & Sharpness Disproofs (`arXiv:2110.01052`) | Theorems (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/LttRiskCert/Spec/SecuritySpec.lean) | Tier-1 normative declarative specification (`42` LOC, `0.6999%`, `10` specs, `0` orphaned): `ProbLawSpec`, `ValidPValueSpec`, `FwerControlSpec`, `RcpSpec`, `MultiRiskValidSpec`, `ComonotoneMinValidSpec`, `UniformUcbRcpSpec`, `SgtValidStateSpec`, `BalancedInflowSpec`, `AntiGoodhartDualTcbSpec` | Spec (`0`) |
| **Core** | [`Core.lean`](lean/LttRiskCert/Core.lean) | Exact `RatQ` ordered-field algebra, constructive zero-choice `int_lt_or_eq_of_le`, `LinAlg.sumFinRatQ` finite probability calculus (`eventProb_fwer_implies_rcp`, `eventProb_anyFin_le_sum`, `eventProb_nested_or_le_max`), and Pillar 13 `RatInterval` gate | `73` (`2` / `71`) |
| **P1** | [`Proofs/LttMaster.lean`](lean/LttRiskCert/Proofs/LttMaster.lean) + [`Spec/LttMaster.lean`](lean/LttRiskCert/Spec/LttMaster.lean) | **Thm. 1 (`LT01`, `thm:master-multiple-testing`):** simultaneous risk control, empty-set `sup_∅ = -∞` safety, and arbitrary data-dependent post-selection `(α, δ)`-RCP; **Prop. (`LT02`, `prop:multirisk-pvalue`):** multi-risk `max_l p_{j,l}` validity with zero Bonferroni penalty across risks | `7` (`1` / `6`) |
| **P2** | [`Proofs/HbUniform.lean`](lean/LttRiskCert/Proofs/HbUniform.lean) + [`Spec/HbUniform.lean`](lean/LttRiskCert/Spec/HbUniform.lean) | **Cor. (`LT03`, `cor:hb-p-value`):** zero-loss comonotone `min(p_H, p_B)` validity, clamped Pinsker KL (`R_hat ≥ α ⇒ 0`), `Protocol.log_tangent_sandwich` Padé bracket, and Pillar 13 `RatInterval` Hoeffding gate; **Thm./Cor. (`LT04`, `thm:master-uniform`, `cor:normalized_vapnik_UCB`):** uniform RCP & exact self-normalized UCB algebraic inversion | `11` (`0` / `11`) |
| **P3** | [`Proofs/FixedSequence.lean`](lean/LttRiskCert/Proofs/FixedSequence.lean) + [`Spec/FixedSequence.lean`](lean/LttRiskCert/Spec/FixedSequence.lean) | **Prop. (`LT05`, `prop:bonferroni`):** arbitrary-dependence Bonferroni FWER control; **Alg./Props. (`LT06`, `algo:bf_search`, `prop:bf_search`, `prop:fixed_sequence_J=1`):** single-start first-null inclusion & exact equality, multi-start FWER independent of grid size `N`, and Appendix Split Fixed Sequence Testing | `7` (`1` / `6`) |
| **P4** | [`Proofs/GraphicalTesting.lean`](lean/LttRiskCert/Proofs/GraphicalTesting.lean) + [`Spec/GraphicalTesting.lean`](lean/LttRiskCert/Spec/GraphicalTesting.lean) | **Alg./Prop. (`LT07`, `alg:graphical_fwer`, `prop:sgt`):** Bretz SGT modeled as operational `Protocol.TransSys` proving budget conservation, exact `(1 - G_{k,i} G_{i,k})` row sub-stochasticity, `EpochMono` anti-rollback, FWER control, and Bonferroni/Fallback specializations; **Def. (`LT08`, `def:balanced_inflow`):** universal 2D Hamming SGT balanced inflow `(i+j-1)·inflow(N,i,j) = 1` | `13` (`0` / `13`) |
| **P5** | [`Proofs/CompositionalSafety.lean`](lean/LttRiskCert/Proofs/CompositionalSafety.lean) + [`BugInjection/LttFailureDisproofs.lean`](lean/LttRiskCert/BugInjection/LttFailureDisproofs.lean) | **`LT09`:** `ltt_four_pillar_crown`, `CertComb.checkAllZip` trajectory parity, `WireJson` LF-hygiene; **`LT10`:** Anti-Goodhart Dual-TCB dominance & vendor-gaming disproof; **`BugCert` & `PairwiseWitness`:** `8/8` constructive disproofs (`W1`–`W8`), symmetric SGT `obsSys` separation, and `28`-pair separation | `17` (`9` / `8`) |
| **Root** | [`LttRiskCert.lean`](lean/LttRiskCert.lean) | Unified full 5-pillar + 8-disproof capstone `lttriskcert_frontier_complete_pack` and full `BugInjection` re-export for single-pass Palomar `leanexport` | `1` (`0` / `1`) |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (lttriskcert-frontier/)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict
python -B python/redteam_suite.py --strict
python -B scripts/channel1_connectome_ltt_audit.py --read-only
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
pytest tests/ -v -p no:cacheprovider
ruff check --no-cache python/ scripts/ tests/
ty check python/ scripts/
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon xHigh**; all Lean `4.37.0` proofs, negative controls, Python golden-vector parity checks, and `5/5` independent kernel replays were machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2110.01052`, UC Berkeley, Stanford University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
