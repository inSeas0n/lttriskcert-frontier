/-
  LttRiskCert — Root Barrel Module (`#100 LttRiskCert-Frontier`, `arXiv:2110.01052`)
  Re-exports all 5 Pillars (`Spec/`, `Proofs/`) and `BugInjection.LttFailureDisproofs` so
  Palomar `leanexport` resolves every headline theorem and disproof constant in one pass.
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
import LttRiskCert.Proofs.CompositionalSafety

namespace LttRiskCert

open ConstellationCore
open ConstellationCore.BugCert
open ConstellationCore.PairwiseWitness
open LttRiskCert.Spec
open LttRiskCert.BugInjection
open LttRiskCert.Proofs.CompositionalSafety

/-- Unified capstone certificate combining all 8 `BugCert` disproofs, 28-pair `PairwiseWitness`
    separation, symmetric SGT `obsSys` separation, and Anti-Goodhart Dual-TCB dominance. -/
theorem lttriskcert_frontier_complete_pack :
    (∀ tier1 owned vendor : Nat, AntiGoodhartDualTcbSpec tier1 owned vendor) ∧
    BugCert.allSlotsPass eightBugCertSlots = true ∧
    PairwiseWitness.checkAllNatPairs caseIdDistinct allEightWitnesses = true ∧
    (¬ (∀ c : LttWitnessCase, lttCaseSafe c = true)) ∧
    ((∀ st, Protocol.Reachable (BugCert.obsSys sgtMiniInit sgtMiniCleanStep sgtMiniViolated) st →
        BugCert.noViolation st) ∧
     ¬ (∀ st, Protocol.Reachable (BugCert.obsSys sgtMiniInit sgtMiniBuggyStep sgtMiniViolated) st →
        BugCert.noViolation st)) ∧
    (checkDualTcbExVendor 51 1000 = false ∧ checkDualTcbInclusive 51 1000 4806 = true) :=
  ⟨anti_goodhart_dual_tcb_dominance,
   bugcert_all_eight_slots_pass,
   pairwise_eight_witnesses_distinct,
   bug_w1_invalid_pvalue_disproof.2.2,
   bug_w7_sgt_obsSys_clean_and_buggy_separate,
   ⟨anti_goodhart_vendor_gaming_disproof.1, anti_goodhart_vendor_gaming_disproof.2.1⟩⟩

end LttRiskCert
