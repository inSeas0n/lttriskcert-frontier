/-
  LttRiskCert.Spec.LttMaster — Pillar 1 Tier-2 Models:
  Master LTT Multiple-Testing Reduction (`thm:master-multiple-testing`, `def:rcp`, `def:fwer-algo`)
  and Multi-Risk Max p-Value Aggregation (`prop:multirisk-pvalue`).
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core

namespace LttRiskCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open LttRiskCert

/-- Hypothesis `j` is a true null (`H_j : R(lambda_j) > alpha`). -/
def isNullHyp {N : Nat} (R : Fin N → RatQ) (alpha : RatQ) (j : Fin N) : Bool :=
  RatQ.bltRat alpha (R j)

/-- Hypothesis `j` is safe (`R(lambda_j) ≤ alpha`). -/
def isSafeHyp {N : Nat} (R : Fin N → RatQ) (alpha : RatQ) (j : Fin N) : Bool :=
  RatQ.bleRat (R j) alpha

/-- False discovery event at outcome `ω`: some rejected `j ∈ Lambda_hat(ω)` is a true null. -/
def falseDiscoveryEv {m N : Nat} (R : Fin N → RatQ) (alpha : RatQ)
    (rej : Fin m → Fin N → Bool) (ω : Fin m) : Bool :=
  anyFin (fun j => rej ω j && isNullHyp R alpha j)

/-- Simultaneous risk control event at outcome `ω`: `∀ j ∈ Lambda_hat(ω), R(j) ≤ alpha`
    (vacuously `true` when `Lambda_hat(ω) = ∅`, matching `sup_∅ = -∞`). -/
def allRejectedSafeEv {m N : Nat} (R : Fin N → RatQ) (alpha : RatQ)
    (rej : Fin m → Fin N → Bool) (ω : Fin m) : Bool :=
  allFin (fun j => !rej ω j || isSafeHyp R alpha j)

/-- Post-selection RCP safety event for an arbitrary data-dependent selector `pick`:
    either `Lambda_hat(ω) = ∅` (abstain safely) or `R(pick ω) ≤ alpha`. -/
def rcpSelectedSafeEv {m N : Nat} (R : Fin N → RatQ) (alpha : RatQ)
    (rej : Fin m → Fin N → Bool) (pick : Fin m → Fin N) (ω : Fin m) : Bool :=
  !anyFin (rej ω) || isSafeHyp R alpha (pick ω)

/-- A valid data-dependent post-selector chooses a member of `Lambda_hat(ω)` whenever nonempty. -/
def ValidPostSelector {m N : Nat} (rej : Fin m → Fin N → Bool) (pick : Fin m → Fin N) : Prop :=
  ∀ ω : Fin m, anyFin (rej ω) = true → rej ω (pick ω) = true

/-- Exact maximum over a nonempty finite family of rationals `Fin (M + 1) → RatQ`. -/
def maxFinSucc : {M : Nat} → (Fin (M + 1) → RatQ) → RatQ
  | 0, f => f ⟨0, Nat.zero_lt_one⟩
  | M + 1, f =>
    RatQ.maxQ (maxFinSucc (fun l : Fin (M + 1) => f ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩))
              (f ⟨M + 1, Nat.lt_succ_self (M + 1)⟩)

/-- Multi-risk aggregated p-value `p_j := max_{l=1..M+1} p_{j,l}` (`prop:multirisk-pvalue`). -/
def multiriskMaxPval {m M : Nat} (pMat : Fin m → Fin (M + 1) → RatQ) (ω : Fin m) : RatQ :=
  maxFinSucc (pMat ω)

/-- Buggy multi-risk min-aggregation `p_j^{min} := min_{l} p_{j,l}` (refuted in `W2`). -/
def minFinSucc : {M : Nat} → (Fin (M + 1) → RatQ) → RatQ
  | 0, f => f ⟨0, Nat.zero_lt_one⟩
  | M + 1, f =>
    RatQ.minQ (minFinSucc (fun l : Fin (M + 1) => f ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩))
              (f ⟨M + 1, Nat.lt_succ_self (M + 1)⟩)

end LttRiskCert.Spec
