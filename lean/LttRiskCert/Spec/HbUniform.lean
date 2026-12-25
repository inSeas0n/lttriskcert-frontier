/-
  LttRiskCert.Spec.HbUniform — Pillar 2 Tier-2 Models:
  Hoeffding-Bentkus Comonotone Hybridization (`cor:hb-p-value`, `eq:hb-p-value`),
  Clamped KL / Padé Rational Envelopes (`ConstellationCore.Protocol` & `RatInterval`),
  and Uniform Self-Normalized UCB Inversion (`thm:master-uniform`, `cor:normalized_vapnik_UCB`).
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core

namespace LttRiskCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open ConstellationCore.RatInterval

/-- Two p-values `p1, p2` are comonotone on a shared scalar statistic `S` (e.g., `S = R_hat_j`)
    when both are non-decreasing functions of `S`. -/
def ComonotoneOn {m : Nat} (S p1 p2 : Fin m → RatQ) : Prop :=
  ∀ i j : Fin m, RatQ.le (S i) (S j) → RatQ.le (p1 i) (p1 j) ∧ RatQ.le (p2 i) (p2 j)

/-- Hybridized minimum p-value `p^{HB} = min(p_H, p_B)` (`eq:hb-p-value`). -/
def hbMinPval {m : Nat} (p1 p2 : Fin m → RatQ) (ω : Fin m) : RatQ :=
  RatQ.minQ (p1 ω) (p2 ω)

/-- Clamped empirical risk `a = R_hat ∧ alpha` (`eq:hb-p-value`). -/
def clampedEmpRisk (rHat alpha : RatQ) : RatQ :=
  RatQ.minQ rHat alpha

/-- Exact Pinsker lower bound on binary KL: `2 · (alpha - (R_hat ∧ alpha))² ≤ h_1(R_hat ∧ alpha, alpha)`. -/
def hbPinskerLower (rHat alpha : RatQ) : RatQ :=
  RatQ.mul (RatQ.ofNat 2) (RatQ.sq (RatQ.sub alpha (clampedEmpRisk rHat alpha)))

/-- Buggy unclamped Pinsker divergence `2 · (R_hat - alpha)²` omitting `R_hat ∧ alpha` (refuted in `W3`). -/
def hbUnclampedPinsker (rHat alpha : RatQ) : RatQ :=
  RatQ.mul (RatQ.ofNat 2) (RatQ.sq (RatQ.sub rHat alpha))

/-- Constructive Padé lower tangent on relative risk gap `x = (alpha - a) / alpha ≥ 0`
    consuming `ConstellationCore.Protocol.logLowerNonneg` & `padeLogNonneg`. -/
def hbRelGap (rHat alpha : RatQ) (hα : RatQ.lt RatQ.zero alpha) : RatQ :=
  RatQ.divPos (RatQ.sub alpha (clampedEmpRisk rHat alpha)) alpha hα

/-- Constructive rational upper bound on `exp(-z)` for `z ≥ 0`: `1 / (1 + z + z² / 2)`. -/
def expNegRatUpper (z : RatQ) (hz : RatQ.le RatQ.zero z) : RatQ :=
  let halfZSq := RatQ.divPos (RatQ.sq z) (RatQ.ofNat 2) (by decide)
  let denom := RatQ.add (RatQ.add RatQ.one z) halfZSq
  have hden_pos : RatQ.lt RatQ.zero denom := by
    have h1 : RatQ.lt RatQ.zero RatQ.one := by decide
    have h2 : RatQ.le RatQ.zero halfZSq :=
      LttRiskCert.ratq_divPos_nonneg (RatQ.ratq_sq_nonneg z) (by decide)
    have h3 : RatQ.le RatQ.one (RatQ.add RatQ.one z) := LttRiskCert.ratq_le_add_of_nonneg hz
    have h4 : RatQ.le (RatQ.add RatQ.one z) denom := LttRiskCert.ratq_le_add_of_nonneg h2
    exact RatQ.lt_of_lt_of_le h1 (RatQ.le_trans h3 h4)
  RatQ.divPos RatQ.one denom hden_pos

/-- Conservative rational Hoeffding p-value upper bound using exact Pinsker KL lower bound. -/
def hbHoeffdingRatUpper (n : Nat) (rHat alpha : RatQ) : RatQ :=
  let z := RatQ.mul (RatQ.ofNat n) (hbPinskerLower rHat alpha)
  have hz : RatQ.le RatQ.zero z := by
    have hn : RatQ.le RatQ.zero (RatQ.ofNat n) := by
      show (0 : Int) * 1 ≤ (n : Int) * 1
      rw [Int.zero_mul, Int.mul_one]
      exact Int.natCast_nonneg n
    have hp : RatQ.le RatQ.zero (hbPinskerLower rHat alpha) :=
      RatQ.mul_nonneg (by decide) (RatQ.ratq_sq_nonneg _)
    exact RatQ.mul_nonneg hn hp
  expNegRatUpper z hz

/-- Pillar 13 `QInterval` enclosure `[0, hbHoeffdingRatUpper n rHat alpha]` for Hoeffding p-value. -/
def hbHoeffdingInterval (n : Nat) (rHat alpha : RatQ) : QInterval :=
  let hi := hbHoeffdingRatUpper n rHat alpha
  have h0 : RatQ.le RatQ.zero hi := by
    unfold hi hbHoeffdingRatUpper expNegRatUpper
    exact LttRiskCert.ratq_divPos_nonneg (by decide) _
  ⟨RatQ.zero, hi, h0⟩

/-- Uniform self-normalized UCB (`cor:normalized_vapnik_UCB`):
    `R^+ = R_hat + t · s2 + t² / 2` where `s2² = R_hat + eta + t² / 4`. -/
def uniformUcbValue (rHat t s2 : RatQ) : RatQ :=
  RatQ.add (RatQ.add rHat (RatQ.mul t s2)) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 2) (by decide))

/-- Optimal empirical threshold `x(eta; delta) = alpha - t · s_alpha` (`s_alpha² = alpha + eta`). -/
def uniformOptimalEmpThreshold (alpha t sAlpha : RatQ) : RatQ :=
  RatQ.sub alpha (RatQ.mul t sAlpha)

/-- Pillar 13 outward `QInterval` gate certifying `R^+ ≤ alpha` whenever `iv.hi ≤ alpha`. -/
def checkUniformUcbCert (iv : QInterval) (alpha : RatQ) : Bool :=
  RatQ.bleRat iv.hi alpha

end LttRiskCert.Spec
