/-
  LttRiskCert.BugInjection.LttFailureDisproofs — 8 Constructive BugCert Disproofs (`W1`–`W8`),
  Symmetric `obsSys` Clean-vs-Buggy Separation (`W7`), `PairwiseWitness` 28-Pair Separation,
  and Anti-Goodhart Vendor-Gaming Disproof (`LT10`).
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

namespace LttRiskCert.BugInjection

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open ConstellationCore.BugCert
open ConstellationCore.PairwiseWitness
open LttRiskCert
open LttRiskCert.Spec

/-! ### Concrete Failure Witnesses `W1`–`W8` -/

/-- `W1`: Anti-conservative p-value (`P(p ≤ 1/10) = 1/2 > 1/10`) breaches `(1/10, 1/10)`-RCP. -/
def w1Case : LttWitnessCase :=
  ⟨1, RatQ.mkQ 1 10, RatQ.mkQ 1 10, RatQ.mkQ 1 2, false⟩

/-- `W2`: Multi-risk min-aggregation (`min(0, 1) = 0 ≤ 1/10`) falsely certifies unsafe composite null. -/
def w2Case : LttWitnessCase :=
  ⟨2, RatQ.mkQ 1 10, RatQ.mkQ 1 10, RatQ.one, false⟩

/-- `W3`: Non-comonotone `min(p_1, p_2)` doubles Type-I error (`2/5 > 1/5`) & unclamped `R_hat = 9/10 > 1/10`
    yields positive Pinsker KL `32/25 > 0`. -/
def w3Case : LttWitnessCase :=
  ⟨3, RatQ.mkQ 1 10, RatQ.mkQ 1 5, RatQ.mkQ 2 5, false⟩

/-- `W4`: Naive uncorrected empirical-risk selection (`R_hat = 9/100 ≤ 1/10`, true `R = 1/5`, breach prob `1/4 > 1/10`). -/
def w4Case : LttWitnessCase :=
  ⟨4, RatQ.mkQ 1 10, RatQ.mkQ 1 10, RatQ.mkQ 1 4, false⟩

/-- `W5`: Uncorrected 3-hypothesis testing without `1/3` Bonferroni factor inflates FWER (`3/5 > 1/5`). -/
def w5Case : LttWitnessCase :=
  ⟨5, RatQ.mkQ 1 10, RatQ.mkQ 1 5, RatQ.mkQ 3 5, false⟩

/-- `W6`: Skip-past-fail or data-snooped same-split ordering inflates fixed-sequence FWER (`2/5 > 1/5`). -/
def w6Case : LttWitnessCase :=
  ⟨6, RatQ.mkQ 1 10, RatQ.mkQ 1 5, RatQ.mkQ 2 5, false⟩

/-- `W7`: Over-stochastic SGT edge weights (`3/4 + 3/4 = 3/2 > 1`) inflate budget (`3/20 > 1/10`). -/
def w7Case : LttWitnessCase :=
  ⟨7, RatQ.mkQ 1 10, RatQ.mkQ 1 10, RatQ.mkQ 3 20, false⟩

/-- `W8`: Naive `1/2`-split 2D grid breaks Hamming balanced inflow at `L = 4` (`1/4` and `1/2 ≠ 1/3`). -/
def w8Case : LttWitnessCase :=
  ⟨8, RatQ.mkQ 1 3, RatQ.mkQ 1 3, RatQ.mkQ 1 2, false⟩

/-- Benign reference LTT calibration case (`observedFailProb = 1/20 ≤ 1/10`). -/
def benignCase : LttWitnessCase :=
  ⟨0, RatQ.mkQ 1 10, RatQ.mkQ 1 10, RatQ.mkQ 1 20, true⟩

/-- All 8 adversarial witnesses for `ConstellationCore.PairwiseWitness` 28-pair separation. -/
def allEightWitnesses : List LttWitnessCase :=
  [w1Case, w2Case, w3Case, w4Case, w5Case, w6Case, w7Case, w8Case]

/-! ### 1. Constructive `BugCert` Model-Level Disproofs for `W1`–`W8` -/

/-- Concrete 2-atom uniform law (`1/2, 1/2`), single null `R = 3/10 > 1/10`, and anti-conservative
    p-value (`p(0) = 1/20 ≤ 1/10`, `p(1) = 1`) violating super-uniformity (`P(p ≤ 1/10) = 1/2 > 1/10`). -/
def w1Weights : Fin 2 → RatQ := fun _ => RatQ.mkQ 1 2
def w1Risks : Fin 1 → RatQ := fun _ => RatQ.mkQ 3 10
def w1Pvals : Fin 2 → RatQ
  | ⟨0, _⟩ => RatQ.mkQ 1 20
  | ⟨1, _⟩ => RatQ.one
def w1Rej : Fin 2 → Fin 1 → Bool := fun ω _ => RatQ.bleRat (w1Pvals ω) (RatQ.mkQ 1 10)

/-- **`W1` Disproof:** Anti-conservative p-value on `w1Weights` violates `ValidPValueSpec` and
    breaches `(1/10, 1/10)`-RCP (`P(safe) = 1/2 < 9/10`), refuting universal safety. -/
theorem bug_w1_invalid_pvalue_disproof :
    RatQ.bleRat (eventProb w1Weights (fun ω => RatQ.bleRat (w1Pvals ω) (RatQ.mkQ 1 10))) (RatQ.mkQ 1 10) = false ∧
    RatQ.bleRat (RatQ.sub RatQ.one (RatQ.mkQ 1 10))
                (eventProb w1Weights (allRejectedSafeEv w1Risks (RatQ.mkQ 1 10) w1Rej)) = false ∧
    ¬ (∀ c : LttWitnessCase, lttCaseSafe c = true) :=
  ⟨by decide, by decide, BugCert.disproof lttCaseSafe w1Case (by decide)⟩

theorem bug_w1_nonvacuous :
    lttCaseSafe benignCase = true ∧ ¬ (lttCaseSafe w1Case = true) :=
  ⟨by decide, BugCert.buggy_not_safe lttCaseSafe w1Case (by decide)⟩

/-- **`W2` Disproof:** Multi-risk `min` aggregation on `(p1=0, p2=1)` returns `0 ≤ 1/10` while
    certified `max` returns `1 > 1/10`, separating clean `maxFinSucc` from buggy `minFinSucc`. -/
def w2Pvals : Fin 2 → RatQ
  | ⟨0, _⟩ => RatQ.zero
  | ⟨1, _⟩ => RatQ.one

theorem bug_w2_multirisk_min_disproof :
    RatQ.bleRat (maxFinSucc w2Pvals) (RatQ.mkQ 1 10) = false ∧
    RatQ.bleRat (minFinSucc w2Pvals) (RatQ.mkQ 1 10) = true ∧
    (fun f : Fin 2 → RatQ => RatQ.bleRat (maxFinSucc f) (RatQ.mkQ 1 10)) ≠
    (fun f : Fin 2 → RatQ => RatQ.bleRat (minFinSucc f) (RatQ.mkQ 1 10)) := by
  have hc : RatQ.bleRat (maxFinSucc w2Pvals) (RatQ.mkQ 1 10) = false := by decide
  have hb : RatQ.bleRat (minFinSucc w2Pvals) (RatQ.mkQ 1 10) = true := by decide
  refine ⟨hc, hb, BugCert.nonvacuous_separates _ _ w2Pvals ?_⟩
  intro heq
  rw [hc, hb] at heq
  exact Bool.noConfusion heq

/-- Concrete 5-atom uniform law (`1/5` each) with two individually valid (`P ≤ 1/5`) yet
    non-comonotone p-values whose `hbMinPval` doubles Type-I error to `2/5 > 1/5` (`W3b`). -/
def w5Weights : Fin 5 → RatQ := fun _ => RatQ.mkQ 1 5
def w3P1 : Fin 5 → RatQ
  | ⟨0, _⟩ => RatQ.mkQ 1 10
  | _ => RatQ.one
def w3P2 : Fin 5 → RatQ
  | ⟨1, _⟩ => RatQ.mkQ 1 10
  | _ => RatQ.one

/-- **`W3` Disproof (Unclamped KL + Non-Comonotone `hbMinPval`):**
    (a) For `R_hat = 9/10 > alpha = 1/10`, clamped `hbPinskerLower` equals `0` whereas buggy
    unclamped `hbUnclampedPinsker` equals `32/25 > 0`; (b) `w3P1` and `w3P2` are each valid at
    `u = 1/5`, yet `hbMinPval w3P1 w3P2` has rejection prob `2/5 > 1/5`. -/
theorem bug_w3_unclamped_kl_and_noncomonotone_disproof :
    RatQ.eqv (hbPinskerLower (RatQ.mkQ 9 10) (RatQ.mkQ 1 10)) RatQ.zero ∧
    RatQ.lt RatQ.zero (hbUnclampedPinsker (RatQ.mkQ 9 10) (RatQ.mkQ 1 10)) ∧
    RatQ.bleRat (eventProb w5Weights (fun ω => RatQ.bleRat (w3P1 ω) (RatQ.mkQ 1 5))) (RatQ.mkQ 1 5) = true ∧
    RatQ.bleRat (eventProb w5Weights (fun ω => RatQ.bleRat (w3P2 ω) (RatQ.mkQ 1 5))) (RatQ.mkQ 1 5) = true ∧
    RatQ.bleRat (eventProb w5Weights (fun ω => RatQ.bleRat (hbMinPval w3P1 w3P2 ω) (RatQ.mkQ 1 5))) (RatQ.mkQ 1 5) = false :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete 4-atom uniform law (`1/4` each) where true `R = 1/5 > 1/10` yet naive empirical-risk
    selection (`R_hat ≤ 1/10`) accepts on atom `0` (`R_hat = 9/100`), breaching `(1/10, 1/10)`-RCP. -/
def w4Weights : Fin 4 → RatQ := fun _ => RatQ.mkQ 1 4
def w4Risks : Fin 1 → RatQ := fun _ => RatQ.mkQ 1 5
def w4EmpRisk : Fin 4 → RatQ
  | ⟨0, _⟩ => RatQ.mkQ 9 100
  | _ => RatQ.mkQ 1 5
def w4NaiveRej : Fin 4 → Fin 1 → Bool := fun ω _ => RatQ.bleRat (w4EmpRisk ω) (RatQ.mkQ 1 10)

/-- **`W4` Disproof:** Naive empirical-risk selection (`R_hat ≤ 1/10`) on `w4Weights` yields
    `P(safe) = 3/4 < 9/10`, refuting `(1/10, 1/10)`-RCP without a finite-sample UCB margin. -/
theorem bug_w4_naive_empirical_risk_disproof :
    RatQ.bleRat (RatQ.sub RatQ.one (RatQ.mkQ 1 10))
                (eventProb w4Weights (allRejectedSafeEv w4Risks (RatQ.mkQ 1 10) w4NaiveRej)) = false ∧
    ¬ (∀ c : LttWitnessCase, lttCaseSafe c = true) :=
  ⟨by decide, BugCert.disproof lttCaseSafe w4Case (by decide)⟩

/-- **`W5` Disproof:** Uncorrected 3-hypothesis testing (`p_j ≤ 1/5` on 3 disjoint `1/5`-mass null events)
    yields FWER `3/5 > 1/5`, whereas Bonferroni (`p_j ≤ 1/15`) yields FWER `0 ≤ 1/5`. -/
def w5Risks : Fin 3 → RatQ := fun _ => RatQ.mkQ 1 2
def w5Pvals : Fin 5 → Fin 3 → RatQ
  | ⟨0, _⟩, ⟨0, _⟩ => RatQ.mkQ 1 10
  | ⟨1, _⟩, ⟨1, _⟩ => RatQ.mkQ 1 10
  | ⟨2, _⟩, ⟨2, _⟩ => RatQ.mkQ 1 10
  | _, _ => RatQ.one

theorem bug_w5_uncorrected_multitest_disproof :
    RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w5Risks (RatQ.mkQ 1 10) (bonferroniRej w5Pvals (RatQ.mkQ 1 5))))
                (RatQ.mkQ 1 5) = true ∧
    RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w5Risks (RatQ.mkQ 1 10) (uncorrectedRej w5Pvals (RatQ.mkQ 1 5))))
                (RatQ.mkQ 1 5) = false :=
  ⟨by decide, by decide⟩

/-- **`W6` Disproof:** Proper fixed-sequence testing from index `0` stops at `p_0 = 1 > 1/5` on atom `1`
    (FWER `= 1/5 ≤ 1/5`), whereas skip-past-fail / data-snooped sorting rejects on BOTH atoms `0` and `1`
    (FWER `= 2/5 > 1/5`). -/
def w6Risks : Fin 2 → RatQ := fun _ => RatQ.mkQ 1 2
def w6Pvals : Fin 5 → Fin 2 → RatQ
  | ⟨0, _⟩, ⟨0, _⟩ => RatQ.mkQ 1 10
  | ⟨0, _⟩, ⟨1, _⟩ => RatQ.one
  | ⟨1, _⟩, ⟨0, _⟩ => RatQ.one
  | ⟨1, _⟩, ⟨1, _⟩ => RatQ.mkQ 1 10
  | _, _ => RatQ.one

theorem bug_w6_snooped_or_skip_disproof :
    RatQ.bleRat
      (eventProb w5Weights (falseDiscoveryEv w6Risks (RatQ.mkQ 1 10)
        (fun ω j => fixedSeqChainRej (w6Pvals ω) (RatQ.mkQ 1 5) 0 j)))
      (RatQ.mkQ 1 5) = true ∧
    RatQ.bleRat
      (eventProb w5Weights (falseDiscoveryEv w6Risks (RatQ.mkQ 1 10)
        (uncorrectedRej w6Pvals (RatQ.mkQ 1 5))))
      (RatQ.mkQ 1 5) = false :=
  ⟨by decide, by decide⟩

/-- **`W7` Disproof (Symmetric `BugCert.obsSys` Clean-vs-Buggy SGT Separation):**
    Clean row-substochastic SGT (`g1 + g2 ≤ 1`) preserves `noViolation` at EVERY reachable state,
    whereas buggy over-stochastic SGT (`g1 = 3/4, g2 = 3/4 -> g1 + g2 = 3/2 > 1`) reaches a
    budget-violating state (`3/20 > 1/10`) in 1 step! -/
theorem bug_w7_sgt_obsSys_clean_and_buggy_separate :
    (∀ st, Reachable (BugCert.obsSys sgtMiniInit sgtMiniCleanStep sgtMiniViolated) st →
      BugCert.noViolation st) ∧
    ¬ (∀ st, Reachable (BugCert.obsSys sgtMiniInit sgtMiniBuggyStep sgtMiniViolated) st →
      BugCert.noViolation st) := by
  have hviol_false : ∀ s : SgtMiniState, RatQ.le s.budgetSum s.delta → sgtMiniViolated s = false := by
    intro s hs
    unfold sgtMiniViolated
    apply CertComb.bool_eq_false_of_not_true
    intro hlt
    exact Int.not_le.mpr ((RatQ.bltRat_iff _ _).mp hlt) hs
  have hclean_inv : ∀ st, Reachable (BugCert.obsSys sgtMiniInit sgtMiniCleanStep sgtMiniViolated) st →
      RatQ.le st.core.budgetSum st.core.delta ∧ st.violated = false := by
    refine inv_holds_all_reachable (BugCert.obsSys sgtMiniInit sgtMiniCleanStep sgtMiniViolated)
      (fun st => RatQ.le st.core.budgetSum st.core.delta ∧ st.violated = false) ⟨?_, ?_⟩
    · intro st ⟨hinit, hv⟩
      refine ⟨hinit, ?_⟩
      rw [hv]
      exact hviol_false st.core hinit
    · intro st st' ⟨hle_s, hv_s⟩ ⟨⟨a0, g1, g2, ha0, _, _, _, hsum1, heq⟩, hv_next⟩
      have hmul : RatQ.le (RatQ.mul a0 (RatQ.add g1 g2)) a0 :=
        ratq_le_of_eqv_right (ratq_mul_one_eqv a0) (RatQ.mul_le_mul_of_nonneg_left hsum1 ha0)
      have hbud : RatQ.le (RatQ.add (RatQ.sub st.core.budgetSum a0) (RatQ.mul a0 (RatQ.add g1 g2)))
                          st.core.budgetSum :=
        ratq_le_of_eqv_right (ratq_sub_add_cancel_eqv st.core.budgetSum a0)
          (RatQ.add_le_add (RatQ.le_refl _) hmul)
      have hle_next : RatQ.le st'.core.budgetSum st'.core.delta := by
        rw [heq]
        exact RatQ.le_trans hbud hle_s
      refine ⟨hle_next, ?_⟩
      rw [hv_next, hv_s, hviol_false st'.core hle_next]
      rfl
  have hclean_safe : ∀ st, Reachable (BugCert.obsSys sgtMiniInit sgtMiniCleanStep sgtMiniViolated) st →
      BugCert.noViolation st :=
    fun st hr => (hclean_inv st hr).2
  let s0 : SgtMiniState := ⟨RatQ.mkQ 1 10, RatQ.mkQ 1 10, 0⟩
  let a0 := RatQ.mkQ 1 10
  let g1 := RatQ.mkQ 3 4
  let g2 := RatQ.mkQ 3 4
  let s1 : SgtMiniState := ⟨RatQ.add (RatQ.sub s0.budgetSum a0) (RatQ.mul a0 (RatQ.add g1 g2)), s0.delta, 1⟩
  have hbug_refutes : ¬ (∀ st, Reachable (BugCert.obsSys sgtMiniInit sgtMiniBuggyStep sgtMiniViolated) st →
      BugCert.noViolation st) := by
    refine BugCert.obsSys_buggy_refutes_safe (s0 := s0) (s1 := s1) ?_ ?_ ?_
    · exact RatQ.le_refl _
    · exact ⟨a0, g1, g2, by decide, RatQ.le_refl _, by decide, by decide, rfl⟩
    · decide
  exact ⟨hclean_safe, hbug_refutes⟩

/-- **`W8` Disproof:** Hamming SGT achieves exact `inflow(1, 3) = inflow(2, 2) = 1/3` at `L = 4`
    (`N = 4`), whereas naive `1/2`-split breaks balanced inflow (`1/4` and `1/2 ≠ 1/3`). -/
theorem bug_w8_naive_half_split_imbalanced_disproof :
    RatQ.eqv (RatQ.mul (hammingInflow 4 1 3) (RatQ.ofNat 3)) RatQ.one ∧
    RatQ.eqv (RatQ.mul (hammingInflow 4 2 2) (RatQ.ofNat 3)) RatQ.one ∧
    RatQ.beqRat (RatQ.mul (naiveHalfSplitInflow 1 3) (RatQ.ofNat 3)) RatQ.one = false ∧
    RatQ.beqRat (RatQ.mul (naiveHalfSplitInflow 2 2) (RatQ.ofNat 3)) RatQ.one = false :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ### 2. `PairwiseWitness` 28-Pair Separation & `BugCert.allSlotsPass` Aggregation -/

/-- Pairwise distinctness predicate over `LttWitnessCase` IDs (`28` unordered pairs across `W1`–`W8`). -/
def caseIdDistinct (a b : LttWitnessCase) : Bool :=
  decide (a.caseId ≠ b.caseId)

/-- All 28 pairs among `W1`–`W8` have distinct failure classes (`ConstellationCore.PairwiseWitness`). -/
theorem pairwise_eight_witnesses_distinct :
    PairwiseWitness.checkAllNatPairs caseIdDistinct allEightWitnesses = true := by
  decide

/-- Helper converting a live boolean separation check into a `BugCert.ClauseResult`. -/
def slotClause (ok : Bool) (code : Nat) : BugCert.ClauseResult :=
  match ok with
  | true => .pass
  | false => .fail code

/-- All 8 `BugCert` slots computed dynamically from live Tier-2 separation predicates (`W1`–`W8`). -/
def eightBugCertSlots : List BugCert.SlotSummary :=
  [ ⟨1, [slotClause (!RatQ.bleRat (RatQ.sub RatQ.one (RatQ.mkQ 1 10))
          (eventProb w1Weights (allRejectedSafeEv w1Risks (RatQ.mkQ 1 10) w1Rej))) 1]⟩,
    ⟨2, [slotClause (!RatQ.bleRat (maxFinSucc w2Pvals) (RatQ.mkQ 1 10) &&
          RatQ.bleRat (minFinSucc w2Pvals) (RatQ.mkQ 1 10)) 2]⟩,
    ⟨3, [slotClause (RatQ.beqRat (hbPinskerLower (RatQ.mkQ 9 10) (RatQ.mkQ 1 10)) RatQ.zero &&
          !RatQ.bleRat (eventProb w5Weights (fun ω => RatQ.bleRat (hbMinPval w3P1 w3P2 ω) (RatQ.mkQ 1 5))) (RatQ.mkQ 1 5)) 3]⟩,
    ⟨4, [slotClause (!RatQ.bleRat (RatQ.sub RatQ.one (RatQ.mkQ 1 10))
          (eventProb w4Weights (allRejectedSafeEv w4Risks (RatQ.mkQ 1 10) w4NaiveRej))) 4]⟩,
    ⟨5, [slotClause (!RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w5Risks (RatQ.mkQ 1 10) (uncorrectedRej w5Pvals (RatQ.mkQ 1 5)))) (RatQ.mkQ 1 5)) 5]⟩,
    ⟨6, [slotClause (!RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w6Risks (RatQ.mkQ 1 10) (uncorrectedRej w6Pvals (RatQ.mkQ 1 5)))) (RatQ.mkQ 1 5)) 6]⟩,
    ⟨7, [slotClause (sgtMiniViolated ⟨RatQ.mkQ 3 20, RatQ.mkQ 1 10, 1⟩) 7]⟩,
    ⟨8, [slotClause (!RatQ.beqRat (RatQ.mul (naiveHalfSplitInflow 2 2) (RatQ.ofNat 3)) RatQ.one) 8]⟩ ]

theorem bugcert_all_eight_slots_pass :
    BugCert.allSlotsPass eightBugCertSlots = true := by
  decide

/-! ### 3. Anti-Goodhart Dual-TCB Vendor-Gaming Disproof (`LT10`) -/

/-- Ex-vendor Tier-1 ≤ 5% rejects a `51 / 1000` (`5.1%`) spec breach while naive inclusive accounting
    with `4,806` vendored LOC (`51 / 5806 = 0.88%`) would falsely accept it! -/
theorem anti_goodhart_vendor_gaming_disproof :
    checkDualTcbExVendor 51 1000 = false ∧
    checkDualTcbInclusive 51 1000 4806 = true ∧
    (fun t1 => checkDualTcbExVendor t1 1000) ≠ (fun t1 => checkDualTcbInclusive t1 1000 4806) := by
  have he : checkDualTcbExVendor 51 1000 = false := by decide
  have hi : checkDualTcbInclusive 51 1000 4806 = true := by decide
  refine ⟨he, hi, BugCert.nonvacuous_separates _ _ 51 ?_⟩
  intro h
  rw [he, hi] at h
  exact Bool.noConfusion h

end LttRiskCert.BugInjection
