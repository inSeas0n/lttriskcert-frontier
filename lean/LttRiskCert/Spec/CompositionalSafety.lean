/-
  LttRiskCert.Spec.CompositionalSafety — Pillar 5 Tier-2 Models:
  End-to-End 8-Class Domain Safety Evaluators, Pairwise Witness Separation Keys,
  Symmetric SGT Violation-Observer Transition Systems & Dual-TCB Evaluators.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core
import LttRiskCert.Spec.LttMaster
import LttRiskCert.Spec.HbUniform
import LttRiskCert.Spec.FixedSequence
import LttRiskCert.Spec.GraphicalTesting

namespace LttRiskCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open ConstellationCore.BugCert

/-- Compact domain descriptor for a finite LTT calibration configuration (`W1`–`W8` separation). -/
structure LttWitnessCase where
  caseId : Nat
  alpha : RatQ
  delta : RatQ
  observedFailProb : RatQ
  expectedValid : Bool

/-- Decidable FWER/RCP compliance check for an LTT calibration case:
    `observedFailProb ≤ delta`. -/
def lttCaseSafe (c : LttWitnessCase) : Bool :=
  RatQ.bleRat c.observedFailProb c.delta

/-- Decidable Anti-Goodhart ex-vendor Tier-1 check (`tier1 * 100 ≤ 5 * owned`). -/
def checkDualTcbExVendor (tier1 owned : Nat) : Bool :=
  decide (tier1 * 100 ≤ 5 * owned)

/-- Buggy inclusive Tier-1 check (`tier1 * 100 ≤ 5 * (owned + vendor)`, refuted in `LT10`). -/
def checkDualTcbInclusive (tier1 owned vendor : Nat) : Bool :=
  decide (tier1 * 100 ≤ 5 * (owned + vendor))

/-- Compact 3-node SGT state for symmetric `BugCert.obsSys` clean-vs-buggy transition separation (`W7`). -/
structure SgtMiniState where
  budgetSum : RatQ
  delta : RatQ
  stepCount : Nat

/-- Shared violation observer for `SgtMiniState`: `true` iff total error budget exceeds `delta`. -/
def sgtMiniViolated (s : SgtMiniState) : Bool :=
  RatQ.bltRat s.delta s.budgetSum

/-- Initial predicate for `SgtMiniState`: `budgetSum ≤ delta`. -/
def sgtMiniInit (s : SgtMiniState) : Prop :=
  RatQ.le s.budgetSum s.delta

/-- Clean operational step: propagates active budget `a0` through row-substochastic weights
    `g1, g2 ≥ 0` with `g1 + g2 ≤ 1`. -/
def sgtMiniCleanStep (s s' : SgtMiniState) : Prop :=
  ∃ a0 g1 g2 : RatQ,
    RatQ.le RatQ.zero a0 ∧ RatQ.le a0 s.budgetSum ∧
    RatQ.le RatQ.zero g1 ∧ RatQ.le RatQ.zero g2 ∧
    RatQ.le (RatQ.add g1 g2) RatQ.one ∧
    s' = ⟨RatQ.add (RatQ.sub s.budgetSum a0) (RatQ.mul a0 (RatQ.add g1 g2)), s.delta, s.stepCount + 1⟩

/-- Buggy operational step (`W7`): omits row-substochasticity (`g1 + g2 ≤ 1`), permitting
    over-stochastic edge weights (`g1 = 3/4, g2 = 3/4 -> g1 + g2 = 3/2 > 1`). -/
def sgtMiniBuggyStep (s s' : SgtMiniState) : Prop :=
  ∃ a0 g1 g2 : RatQ,
    RatQ.le RatQ.zero a0 ∧ RatQ.le a0 s.budgetSum ∧
    RatQ.le RatQ.zero g1 ∧ RatQ.le RatQ.zero g2 ∧
    s' = ⟨RatQ.add (RatQ.sub s.budgetSum a0) (RatQ.mul a0 (RatQ.add g1 g2)), s.delta, s.stepCount + 1⟩

end LttRiskCert.Spec
