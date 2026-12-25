/-
  LttRiskCert.Proofs.CompositionalSafety — Pillar 5 Certified Proofs (`LT09`, `LT10`):
  - `anti_goodhart_dual_tcb_dominance` (discharges Tier-1 `AntiGoodhartDualTcbSpec`)
  - `ltt_certcomb_risk_threshold_zip` (`ConstellationCore.CertComb.checkAllZip`)
  - `ltt_wirejson_lf_hygiene` (`ConstellationCore.WireJson.escapeJsonChars_noRawCrLf`)
  - `ltt_parity_table_sound` (`ConstellationCore.BugCert.allParityMatch_sound`)
  - `ltt_four_pillar_crown` (`LT09` end-to-end conjunction across Pillars P1–P4)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core
import LttRiskCert.Spec.LttMaster
import LttRiskCert.Spec.HbUniform
import LttRiskCert.Spec.FixedSequence
import LttRiskCert.Spec.GraphicalTesting
import LttRiskCert.Spec.CompositionalSafety
import LttRiskCert.Proofs.LttMaster
import LttRiskCert.Proofs.HbUniform
import LttRiskCert.Proofs.FixedSequence
import LttRiskCert.Proofs.GraphicalTesting
import LttRiskCert.BugInjection.LttFailureDisproofs

namespace LttRiskCert.Proofs.CompositionalSafety

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.WireJson
open ConstellationCore.Protocol
open ConstellationCore.BugCert
open LttRiskCert
open LttRiskCert.Spec
open LttRiskCert.Proofs.LttMaster
open LttRiskCert.Proofs.HbUniform
open LttRiskCert.Proofs.FixedSequence
open LttRiskCert.Proofs.GraphicalTesting
open LttRiskCert.BugInjection

/-- **Anti-Goodhart Dual-TCB Dominance (`LT10`):**
    Ex-vendor Tier-1 ≤ 5% strictly implies inclusive 5-strata Tier-1 ≤ 5% for any vendored LOC
    (discharges Tier-1 `AntiGoodhartDualTcbSpec`). -/
theorem anti_goodhart_dual_tcb_dominance (tier1 owned vendor : Nat) :
    AntiGoodhartDualTcbSpec tier1 owned vendor := by
  intro howned
  have hmono : 5 * owned ≤ 5 * (owned + vendor) :=
    Nat.mul_le_mul_left 5 (Nat.le_add_right owned vendor)
  exact Nat.le_trans howned hmono

/-- Compositional `CertComb.checkAllZip` soundness for paired LTT risk vs. threshold trajectories. -/
theorem ltt_certcomb_risk_threshold_zip (risks thresholds : List RatQ)
    (h : CertComb.checkAllZip RatQ.bleRat risks thresholds = true) :
    risks.length = thresholds.length ∧
    ∀ i (hr : i < risks.length) (ht : i < thresholds.length),
      RatQ.le (risks[i]'hr) (thresholds[i]'ht) := by
  refine ⟨CertComb.checkAllZip_length RatQ.bleRat risks thresholds h, ?_⟩
  intro i hr ht
  exact (RatQ.bleRat_iff _ _).mp ((CertComb.checkAllZip_sound RatQ.bleRat risks thresholds h).2 i hr ht)

/-- `ConstellationCore.WireJson` LF-hygiene certificate: escaped golden-vector JSON strings contain
    zero raw CR (`0x0D`) or LF (`0x0A`) characters. -/
theorem ltt_wirejson_lf_hygiene (cs : List Char) :
    WireJson.noRawCrLfChars (WireJson.escapeJsonChars cs) = true :=
  WireJson.escapeJsonChars_noRawCrLf cs

/-- Exact differential parity table soundness via `BugCert.allParityMatch_sound` and
    `BugCert.countParityMatches_eq_length_of_allMatch`. -/
theorem ltt_parity_table_sound (rows : List BugCert.ParityRow)
    (h : BugCert.allParityMatch rows = true) :
    (∀ r, r ∈ rows → r.leanAccept = r.implAccept) ∧
    BugCert.countParityMatches rows = rows.length :=
  ⟨BugCert.allParityMatch_sound rows h, BugCert.countParityMatches_eq_length_of_allMatch rows h⟩

/-- **End-to-End 4-Pillar LTT Safety Crown (`LT09`):**
    Conjoins Pillar 1 (`thm:master-multiple-testing` + `prop:multirisk-pvalue`),
    Pillar 2 (`cor:hb-p-value` comonotone min + `thm:master-uniform`),
    Pillar 3 (`prop:bonferroni`), and
    Pillar 4 (`alg:graphical_fwer` SGT reachability + `def:balanced_inflow` Hamming SGT).
    (`cor:normalized_vapnik_UCB` and `prop:bf_search` are proved in `HbUniform` and
    `FixedSequence` and unified alongside `W1`–`W8` in `lttriskcert_frontier_complete_pack`.) -/
theorem ltt_four_pillar_crown
    -- Pillar 1: Master LTT + Multi-Risk
    {m N M : Nat} (w : Fin m → RatQ) (R : Fin (N + 1) → RatQ)
    (p : Fin m → Fin (N + 1) → RatQ) (pMat : Fin m → Fin (M + 1) → RatQ)
    (rej : Fin m → Fin (N + 1) → Bool) (pick : Fin m → Fin (N + 1))
    (alpha delta u : RatQ)
    (hlaw : ProbLawSpec w)
    (hdelta : RatQ.le RatQ.zero delta)
    (hfwer : FwerControlSpec w (falseDiscoveryEv R alpha rej) delta)
    (hpick : ValidPostSelector rej pick)
    -- Pillar 2: Comonotone HB + Uniform UCB
    (S p1 p2 : Fin m → RatQ) (hcom : ComonotoneOn S p1 p2)
    (ubHolds safeEv : Fin m → Bool)
    -- Pillar 3: Bonferroni valid p-values
    (hbfValid : ∀ j : Fin (N + 1), isNullHyp R alpha j = true →
      ValidPValueSpec w (fun ω => p ω j) (RatQ.divPos delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N)))
    -- Pillar 4: SGT grid dimension
    (gridN : Nat) :
    -- Conclusions across all 4 pillars:
    RcpSpec w (rcpSelectedSafeEv R alpha rej pick) delta ∧
    MultiRiskValidSpec w pMat (multiriskMaxPval pMat) u ∧
    ComonotoneMinValidSpec w p1 p2 (hbMinPval p1 p2) u ∧
    UniformUcbRcpSpec w ubHolds safeEv delta ∧
    FwerControlSpec w (falseDiscoveryEv R alpha (bonferroniRej p delta)) delta ∧
    (∀ st : SgtState (N + 1), Reachable (sgtTransSys (N + 1) delta) st →
      SgtValidStateSpec st.active st.alpha st.G delta) ∧
    BalancedInflowSpec (hammingInflow gridN) gridN :=
  ⟨thm_master_multiple_testing_rcp w R alpha delta rej pick hlaw hfwer hpick,
   prop_multirisk_max_pvalue w pMat u hlaw.1,
   hb_comonotone_min_valid w S p1 p2 u hlaw.1 hcom,
   thm_master_uniform_rcp w ubHolds safeEv delta hlaw.1,
   prop_bonferroni_fwer w R p alpha delta hlaw.1 hdelta hbfValid,
   sgt_inv_holds_all_reachable (N + 1) delta,
   hamming_balanced_inflow_universal gridN⟩

end LttRiskCert.Proofs.CompositionalSafety
