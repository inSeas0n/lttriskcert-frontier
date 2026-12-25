/-
  LttRiskCert.Proofs.HbUniform — Pillar 2 Certified Proofs (`LT03`, `LT04`):
  - `hb_comonotone_nested_events` & `hb_comonotone_min_valid` (`cor:hb-p-value` zero-loss hybrid min)
  - `hbPinskerLower_nonneg`, `hbPinskerLower_eq_zero_of_ge`, `hbRelGap_pade_sandwich`
  - `expNegRatUpper_le_one`, `hbHoeffdingRatUpper_eq_one_of_ge`, `hbHoeffdingInterval_cert_sound`
  - `thm_master_uniform_rcp` (`thm:master-uniform`)
  - `cor_normalized_vapnik_ucb_inversion` & `cor_normalized_vapnik_optimal_x` (`cor:normalized_vapnik_UCB`)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core
import LttRiskCert.Spec.HbUniform

namespace LttRiskCert.Proofs.HbUniform

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open ConstellationCore.RatInterval
open LttRiskCert
open LttRiskCert.Spec

/-- Helper: constructive finite check of whether `∀ i, ev1 i = true → ev2 i = true` holds on `Fin m`. -/
private def subEvBool {m : Nat} (ev1 ev2 : Fin m → Bool) : Bool :=
  allFin (fun i => !ev1 i || ev2 i)

private theorem subEvBool_sound {m : Nat} (ev1 ev2 : Fin m → Bool)
    (h : subEvBool ev1 ev2 = true) :
    ∀ i : Fin m, ev1 i = true → ev2 i = true := by
  intro i h1
  have hall := (allFin_eq_true_iff _).mp h i
  rw [h1] at hall
  exact hall

private theorem not_subEvBool_exists_witness {m : Nat} (ev1 ev2 : Fin m → Bool)
    (h : subEvBool ev1 ev2 = false) :
    ∃ i : Fin m, ev1 i = true ∧ ev2 i = false := by
  have hrec : ∀ {k : Nat} (a b : Fin k → Bool),
      allFin (fun i => !a i || b i) = false → ∃ i : Fin k, a i = true ∧ b i = false := by
    intro k a b
    induction k with
    | zero =>
      intro hf; exact False.elim (Bool.noConfusion hf)
    | succ k ih =>
      intro hf
      cases hlast : (!a ⟨k, Nat.lt_succ_self k⟩ || b ⟨k, Nat.lt_succ_self k⟩) with
      | false =>
        cases ha : a ⟨k, Nat.lt_succ_self k⟩ with
        | false => rw [ha] at hlast; exact False.elim (Bool.noConfusion hlast)
        | true =>
          cases hb : b ⟨k, Nat.lt_succ_self k⟩ with
          | true => rw [ha, hb] at hlast; exact False.elim (Bool.noConfusion hlast)
          | false => exact ⟨⟨k, Nat.lt_succ_self k⟩, ha, hb⟩
      | true =>
        have hprev_false : allFin (fun i : Fin k => !a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ||
                                                    b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = false := by
          cases hpf : allFin (fun i : Fin k => !a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ||
                                               b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
          | false => rfl
          | true =>
            have htrue : allFin (fun i : Fin (k + 1) => !a i || b i) = true := by
              show (allFin (fun i : Fin k => !a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ||
                                             b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) &&
                    (!a ⟨k, Nat.lt_succ_self k⟩ || b ⟨k, Nat.lt_succ_self k⟩)) = true
              rw [hpf, hlast]; rfl
            rw [htrue] at hf
            exact False.elim (Bool.noConfusion hf)
        match ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                 (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hprev_false with
        | ⟨j, hja, hjb⟩ => exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hja, hjb⟩
  exact hrec ev1 ev2 h

/-- **Comonotone Nested-Events Lemma (`cor:hb-p-value`):**
    If `p1, p2` are both non-decreasing in the same scalar statistic `S`, then for every threshold
    `u`, the sublevel events `{p1 ≤ u}` and `{p2 ≤ u}` are nested (one is a subset of the other). -/
theorem hb_comonotone_nested_events {m : Nat} (S p1 p2 : Fin m → RatQ) (u : RatQ)
    (hcom : ComonotoneOn S p1 p2) :
    (∀ ω, RatQ.bleRat (p1 ω) u = true → RatQ.bleRat (p2 ω) u = true) ∨
    (∀ ω, RatQ.bleRat (p2 ω) u = true → RatQ.bleRat (p1 ω) u = true) := by
  let ev1 : Fin m → Bool := fun ω => RatQ.bleRat (p1 ω) u
  let ev2 : Fin m → Bool := fun ω => RatQ.bleRat (p2 ω) u
  cases hsub : subEvBool ev1 ev2 with
  | true => exact Or.inl (subEvBool_sound ev1 ev2 hsub)
  | false =>
    apply Or.inr
    intro ω h2
    match not_subEvBool_exists_witness ev1 ev2 hsub with
    | ⟨i, hi1, hi2⟩ =>
      have hp1_i : RatQ.le (p1 i) u := (RatQ.bleRat_iff _ _).mp hi1
      have hp2_ω : RatQ.le (p2 ω) u := (RatQ.bleRat_iff _ _).mp h2
      cases ratq_le_total (S ω) (S i) with
      | inl hS =>
        have hp1_le : RatQ.le (p1 ω) (p1 i) := (hcom ω i hS).1
        exact (RatQ.bleRat_iff _ _).mpr (RatQ.le_trans hp1_le hp1_i)
      | inr hS =>
        have hp2_le : RatQ.le (p2 i) (p2 ω) := (hcom i ω hS).2
        have hp2_i : RatQ.le (p2 i) u := RatQ.le_trans hp2_le hp2_ω
        have htrue : ev2 i = true := (RatQ.bleRat_iff _ _).mpr hp2_i
        rw [hi2] at htrue
        exact False.elim (Bool.noConfusion htrue)

/-- **Corollary (`cor:hb-p-value`, `LT03`):**
    The hybridized minimum `p^{HB} = min(p_1, p_2)` of two comonotone valid p-values (such as
    Hoeffding and Bentkus on the same empirical risk `R_hat_j`) is a valid super-uniform p-value
    with ZERO factor-of-2 union-bound penalty (discharges Tier-1 `ComonotoneMinValidSpec`). -/
theorem hb_comonotone_min_valid {m : Nat}
    (w S p1 p2 : Fin m → RatQ) (u : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i))
    (hcom : ComonotoneOn S p1 p2) :
    ComonotoneMinValidSpec w p1 p2 (hbMinPval p1 p2) u := by
  intro hv1 hv2
  unfold ValidPValueSpec at hv1 hv2 ⊢
  have hmin_eq : ∀ ω : Fin m,
      RatQ.bleRat (hbMinPval p1 p2 ω) u =
      (RatQ.bleRat (p1 ω) u || RatQ.bleRat (p2 ω) u) := by
    intro ω
    cases h1 : RatQ.bleRat (p1 ω) u <;> cases h2 : RatQ.bleRat (p2 ω) u
    · -- both false -> min > u
      apply CertComb.bool_eq_false_of_not_true
      intro hmin
      cases (ratq_minQ_le_iff.mp ((RatQ.bleRat_iff _ _).mp hmin)) with
      | inl ha =>
        have ht := (RatQ.bleRat_iff _ _).mpr ha
        rw [h1] at ht; exact Bool.noConfusion ht
      | inr hb =>
        have ht := (RatQ.bleRat_iff _ _).mpr hb
        rw [h2] at ht; exact Bool.noConfusion ht
    · exact (RatQ.bleRat_iff _ _).mpr
        (ratq_minQ_le_iff.mpr (Or.inr ((RatQ.bleRat_iff _ _).mp h2)))
    · exact (RatQ.bleRat_iff _ _).mpr
        (ratq_minQ_le_iff.mpr (Or.inl ((RatQ.bleRat_iff _ _).mp h1)))
    · exact (RatQ.bleRat_iff _ _).mpr
        (ratq_minQ_le_iff.mpr (Or.inl ((RatQ.bleRat_iff _ _).mp h1)))
  have hcongr := eventProb_congr_eqv (w := w) hmin_eq
  have hnested := hb_comonotone_nested_events S p1 p2 u hcom
  have hmax := eventProb_nested_or_le_max hw hnested
  have hbound : RatQ.le (RatQ.maxQ (eventProb w (fun ω => RatQ.bleRat (p1 ω) u))
                                   (eventProb w (fun ω => RatQ.bleRat (p2 ω) u))) u :=
    ratq_maxQ_le_iff.mpr ⟨hv1, hv2⟩
  exact RatQ.le_trans (ratq_le_of_eqv_left (RatQ.eqv_symm hcongr) hmax) hbound

/-! ### Clamped Pinsker KL, Padé Sandwich & Outward `RatInterval` Hoeffding Gate -/

theorem hbPinskerLower_nonneg (rHat alpha : RatQ) :
    RatQ.le RatQ.zero (hbPinskerLower rHat alpha) :=
  RatQ.mul_nonneg (by decide) (RatQ.ratq_sq_nonneg _)

/-- Clamping `R_hat ∧ alpha` ensures zero KL divergence whenever `R_hat ≥ alpha` (preventing `W3b`). -/
theorem hbPinskerLower_eq_zero_of_ge {rHat alpha : RatQ} (hge : RatQ.le alpha rHat) :
    RatQ.eqv (hbPinskerLower rHat alpha) RatQ.zero := by
  unfold hbPinskerLower clampedEmpRisk RatQ.minQ
  cases hle : RatQ.bleRat rHat alpha with
  | false =>
    have hsub := ratq_sub_self_eqv alpha
    have hsq : RatQ.eqv (RatQ.sq (RatQ.sub alpha alpha)) RatQ.zero :=
      RatQ.eqv_trans (ratq_eqv_mul hsub hsub) (ratq_mul_zero_eqv RatQ.zero)
    exact RatQ.eqv_trans (ratq_eqv_mul_right hsq) (ratq_mul_zero_eqv (RatQ.ofNat 2))
  | true =>
    have hle_p : RatQ.le rHat alpha := (RatQ.bleRat_iff _ _).mp hle
    have heqv : RatQ.eqv rHat alpha := RatQ.le_antisymm_eqv hle_p hge
    have hsub : RatQ.eqv (RatQ.sub alpha rHat) RatQ.zero :=
      RatQ.eqv_trans (ratq_eqv_sub (RatQ.eqv_refl alpha) heqv) (ratq_sub_self_eqv alpha)
    have hsq : RatQ.eqv (RatQ.sq (RatQ.sub alpha rHat)) RatQ.zero :=
      RatQ.eqv_trans (ratq_eqv_mul hsub hsub) (ratq_mul_zero_eqv RatQ.zero)
    exact RatQ.eqv_trans (ratq_eqv_mul_right hsq) (ratq_mul_zero_eqv (RatQ.ofNat 2))

/-- Padé log tangent sandwich (`ConstellationCore.Protocol.log_tangent_sandwich`) on the clamped
    relative risk gap `x = (alpha - (R_hat ∧ alpha)) / alpha ≥ 0`. -/
theorem hbRelGap_pade_sandwich (rHat alpha : RatQ) (hα : RatQ.lt RatQ.zero alpha) :
    RatQ.le (Protocol.logLowerNonneg (hbRelGap rHat alpha hα))
            (Protocol.padeLogNonneg (hbRelGap rHat alpha hα)) ∧
    RatQ.le (Protocol.padeLogNonneg (hbRelGap rHat alpha hα))
            (hbRelGap rHat alpha hα) := by
  have hnonneg : RatQ.le RatQ.zero (hbRelGap rHat alpha hα) :=
    ratq_divPos_nonneg (ratq_sub_nonneg_of_le (RatQ.minQ_le_right rHat alpha)) hα
  exact Protocol.log_tangent_sandwich (hbRelGap rHat alpha hα) hnonneg

theorem expNegRatUpper_le_one (z : RatQ) (hz : RatQ.le RatQ.zero z) :
    RatQ.le (expNegRatUpper z hz) RatQ.one := by
  unfold expNegRatUpper
  apply (ratq_divPos_le_iff _).mpr
  have hhalf : RatQ.le RatQ.zero (RatQ.divPos (RatQ.sq z) (RatQ.ofNat 2) (by decide)) :=
    ratq_divPos_nonneg (RatQ.ratq_sq_nonneg z) (by decide)
  have hge1 : RatQ.le RatQ.one (RatQ.add (RatQ.add RatQ.one z)
                (RatQ.divPos (RatQ.sq z) (RatQ.ofNat 2) (by decide))) :=
    RatQ.le_trans (ratq_le_add_of_nonneg hz) (ratq_le_add_of_nonneg hhalf)
  exact ratq_le_of_eqv_right (RatQ.eqv_symm (ratq_one_mul_eqv _)) hge1

/-- Whenever `R_hat ≥ alpha`, the clamped Hoeffding rational upper bound equals `1` (never rejects). -/
theorem hbHoeffdingRatUpper_eq_one_of_ge (n : Nat) {rHat alpha : RatQ} (hge : RatQ.le alpha rHat) :
    RatQ.eqv (hbHoeffdingRatUpper n rHat alpha) RatQ.one := by
  unfold hbHoeffdingRatUpper expNegRatUpper
  have hz0 : RatQ.eqv (RatQ.mul (RatQ.ofNat n) (hbPinskerLower rHat alpha)) RatQ.zero :=
    RatQ.eqv_trans (ratq_eqv_mul_right (hbPinskerLower_eq_zero_of_ge hge)) (ratq_mul_zero_eqv _)
  have hsq0 : RatQ.eqv (RatQ.sq (RatQ.mul (RatQ.ofNat n) (hbPinskerLower rHat alpha))) RatQ.zero :=
    RatQ.eqv_trans (ratq_eqv_mul hz0 hz0) (ratq_mul_zero_eqv _)
  have hhalf0 : RatQ.eqv (RatQ.divPos (RatQ.sq (RatQ.mul (RatQ.ofNat n) (hbPinskerLower rHat alpha)))
                                      (RatQ.ofNat 2) (by decide)) RatQ.zero := by
    apply RatQ.le_antisymm_eqv
    · exact (ratq_divPos_le_iff _).mpr
        (ratq_le_of_eqv_left (RatQ.eqv_symm hsq0)
          (RatQ.le_of_eqv (RatQ.eqv_symm (ratq_zero_mul_eqv _))))
    · exact ratq_divPos_nonneg (RatQ.ratq_sq_nonneg _) (by decide)
  have hden1 : RatQ.eqv
      (RatQ.add (RatQ.add RatQ.one (RatQ.mul (RatQ.ofNat n) (hbPinskerLower rHat alpha)))
                (RatQ.divPos (RatQ.sq (RatQ.mul (RatQ.ofNat n) (hbPinskerLower rHat alpha)))
                             (RatQ.ofNat 2) (by decide)))
      RatQ.one :=
    RatQ.eqv_trans
      (ratq_eqv_add (RatQ.eqv_trans (ratq_eqv_add_right hz0) (ratq_add_zero_eqv RatQ.one)) hhalf0)
      (ratq_add_zero_eqv RatQ.one)
  apply RatQ.le_antisymm_eqv
  · exact (ratq_divPos_le_iff _).mpr
      (RatQ.le_of_eqv (RatQ.eqv_symm (RatQ.eqv_trans (ratq_one_mul_eqv _) hden1)))
  · exact (ratq_le_divPos_iff _).mpr
      (RatQ.le_of_eqv (RatQ.eqv_trans (ratq_one_mul_eqv _) hden1))

/-- Pillar 13 `RatInterval` Hoeffding certification soundness. -/
theorem hbHoeffdingInterval_cert_sound (n : Nat) (rHat alpha thr pExact : RatQ)
    (hmem : RatInterval.contains (hbHoeffdingInterval n rHat alpha) pExact)
    (hgate : checkUniformUcbCert (hbHoeffdingInterval n rHat alpha) thr = true) :
    RatQ.le pExact thr :=
  interval_upper_cert_sound (hbHoeffdingInterval n rHat alpha) pExact thr hmem
    ((RatQ.bleRat_iff _ _).mp hgate)

/-! ### Uniform Concentration & Self-Normalized UCB Algebraic Inversion (`LT04`) -/

/-- **Theorem (`thm:master-uniform`):** A uniform `1 - delta` upper confidence bound `R^+` certifies
    `(alpha, delta)`-RCP for any selection with `R^+(lambda_hat) ≤ alpha`
    (discharges Tier-1 `UniformUcbRcpSpec`). -/
theorem thm_master_uniform_rcp {m : Nat}
    (w : Fin m → RatQ) (ubHolds safeEv : Fin m → Bool) (delta : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) :
    UniformUcbRcpSpec w ubHolds safeEv delta := by
  intro hub himp
  exact RatQ.le_trans hub (eventProb_mono hw himp)

/-- **Corollary (`cor:normalized_vapnik_UCB`, `LT04`):** Exact rational algebraic inversion of the
    self-normalized empirical-process inequality:
    if `s1² = R + eta`, `s2² = R_hat + eta + t²/4`, `s1, s2, t ≥ 0`, and `R - t·s1 ≤ R_hat`,
    then `R ≤ R_hat + t·s2 + t²/2`. -/
theorem cor_normalized_vapnik_ucb_inversion
    (R Rhat eta t s1 s2 : RatQ)
    (hs1 : RatQ.le RatQ.zero s1) (hs2 : RatQ.le RatQ.zero s2) (ht : RatQ.le RatQ.zero t)
    (hsq1 : RatQ.eqv (RatQ.sq s1) (RatQ.add R eta))
    (hsq2 : RatQ.eqv (RatQ.sq s2) (RatQ.add (RatQ.add Rhat eta) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide))))
    (hineq : RatQ.le (RatQ.sub R (RatQ.mul t s1)) Rhat) :
    RatQ.le R (uniformUcbValue Rhat t s2) := by
  let halfT := RatQ.divPos t (RatQ.ofNat 2) (by decide)
  have hhalfT_nonneg : RatQ.le RatQ.zero halfT := ratq_divPos_nonneg ht (by decide)
  have h2halfT : RatQ.eqv (RatQ.mul (RatQ.ofNat 2) halfT) t :=
    RatQ.eqv_trans (RatQ.mul_comm_eqv _ _) (ratq_divPos_mul_cancel_eqv t (RatQ.ofNat 2) (by decide))
  have hhalfT_sq : RatQ.eqv (RatQ.sq halfT) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide)) := by
    have h4 : RatQ.eqv (RatQ.mul (RatQ.sq halfT) (RatQ.ofNat 4)) (RatQ.sq t) := by
      have h4eq : RatQ.eqv (RatQ.ofNat 4) (RatQ.mul (RatQ.ofNat 2) (RatQ.ofNat 2)) := by
        show (4 : Int) * 1 = (2 * 2) * 1; rfl
      have hs : RatQ.eqv (RatQ.mul (RatQ.mul halfT halfT) (RatQ.mul (RatQ.ofNat 2) (RatQ.ofNat 2)))
                         (RatQ.mul (RatQ.mul halfT (RatQ.ofNat 2)) (RatQ.mul halfT (RatQ.ofNat 2))) := by
        have a1 := ratq_mul_assoc_eqv halfT halfT (RatQ.mul (RatQ.ofNat 2) (RatQ.ofNat 2))
        have a2 := RatQ.eqv_symm (ratq_mul_assoc_eqv halfT (RatQ.ofNat 2) (RatQ.ofNat 2))
        have a3 : RatQ.eqv (RatQ.mul (RatQ.mul halfT (RatQ.ofNat 2)) (RatQ.ofNat 2))
                           (RatQ.mul (RatQ.mul (RatQ.ofNat 2) halfT) (RatQ.ofNat 2)) :=
          ratq_eqv_mul_left (RatQ.mul_comm_eqv halfT (RatQ.ofNat 2))
        have a4 := ratq_mul_assoc_eqv (RatQ.ofNat 2) halfT (RatQ.ofNat 2)
        have amid := RatQ.eqv_trans a2 (RatQ.eqv_trans a3 a4)
        have a5 := RatQ.eqv_trans a1 (ratq_eqv_mul_right amid)
        exact RatQ.eqv_trans a5 (RatQ.eqv_symm (ratq_mul_assoc_eqv halfT (RatQ.ofNat 2) (RatQ.mul halfT (RatQ.ofNat 2))))
      exact RatQ.eqv_trans (ratq_eqv_mul_right h4eq)
        (RatQ.eqv_trans hs (ratq_eqv_mul (ratq_divPos_mul_cancel_eqv t (RatQ.ofNat 2) (by decide))
                                        (ratq_divPos_mul_cancel_eqv t (RatQ.ofNat 2) (by decide))))
    apply RatQ.le_antisymm_eqv
    · exact (ratq_le_divPos_iff _).mpr (RatQ.le_of_eqv h4)
    · exact (ratq_divPos_le_iff _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm h4))
  -- Expand `(s1 - halfT)^2 = s1^2 - t*s1 + t^2/4 = (R - t*s1) + eta + t^2/4 <= Rhat + eta + t^2/4 = s2^2`
  have hexp_sub : RatQ.eqv (RatQ.sq (RatQ.sub s1 halfT))
      (RatQ.add (RatQ.add (RatQ.sub R (RatQ.mul t s1)) eta) (RatQ.sq halfT)) := by
    have e1 := ratq_right_distrib_eqv s1 (RatQ.neg halfT) (RatQ.sub s1 halfT)
    have e2 := ratq_left_distrib_sub_eqv s1 s1 halfT
    have e3 := RatQ.eqv_trans (ratq_neg_mul_eqv halfT (RatQ.sub s1 halfT))
                 (RatQ.eqv_trans (ratq_eqv_neg (ratq_left_distrib_sub_eqv halfT s1 halfT))
                   (by
                     show RatQ.eqv (RatQ.neg (RatQ.sub (RatQ.mul halfT s1) (RatQ.sq halfT)))
                                   (RatQ.add (RatQ.neg (RatQ.mul halfT s1)) (RatQ.sq halfT))
                     let x := RatQ.mul halfT s1
                     let y := RatQ.sq halfT
                     show (-(x.num * (y.den : Int) + (-y.num) * (x.den : Int))) * ((x.den * y.den : Nat) : Int) =
                          ((-x.num) * (y.den : Int) + y.num * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
                     rw [Int.neg_add, Int.neg_mul, Int.neg_mul, Int.neg_neg]))
    -- `(s1^2 - s1*halfT) + (-halfT*s1 + halfT^2) = (s1^2 - t*s1) + halfT^2`
    have h2term : RatQ.eqv (RatQ.add (RatQ.neg (RatQ.mul s1 halfT)) (RatQ.neg (RatQ.mul halfT s1)))
                           (RatQ.neg (RatQ.mul t s1)) := by
      have c1 : RatQ.eqv (RatQ.add (RatQ.mul s1 halfT) (RatQ.mul halfT s1)) (RatQ.mul t s1) := by
        have p1 : RatQ.eqv (RatQ.add (RatQ.mul s1 halfT) (RatQ.mul halfT s1))
                           (RatQ.add (RatQ.mul halfT s1) (RatQ.mul halfT s1)) :=
          ratq_eqv_add_left (RatQ.mul_comm_eqv s1 halfT)
        have p2 : RatQ.eqv (RatQ.add (RatQ.mul halfT s1) (RatQ.mul halfT s1))
                           (RatQ.mul (RatQ.add halfT halfT) s1) :=
          RatQ.eqv_symm (ratq_right_distrib_eqv halfT halfT s1)
        have p3 : RatQ.eqv (RatQ.add halfT halfT) t := by
          have d1 : RatQ.eqv (RatQ.add halfT halfT) (RatQ.mul (RatQ.ofNat 2) halfT) := by
            have h11 : RatQ.eqv (RatQ.add RatQ.one RatQ.one) (RatQ.ofNat 2) := by decide
            exact RatQ.eqv_trans
              (ratq_eqv_add (RatQ.eqv_symm (ratq_one_mul_eqv halfT)) (RatQ.eqv_symm (ratq_one_mul_eqv halfT)))
              (RatQ.eqv_trans (RatQ.eqv_symm (ratq_right_distrib_eqv RatQ.one RatQ.one halfT))
                (ratq_eqv_mul_left h11))
          exact RatQ.eqv_trans d1 h2halfT
        exact RatQ.eqv_trans p1 (RatQ.eqv_trans p2 (ratq_eqv_mul_left p3))
      have hneg_add : ∀ x y : RatQ, RatQ.eqv (RatQ.add (RatQ.neg x) (RatQ.neg y)) (RatQ.neg (RatQ.add x y)) := by
        intro x y
        show ((-x.num) * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x.den * y.den : Nat) : Int) =
             (-(x.num * (y.den : Int) + y.num * (x.den : Int))) * ((x.den * y.den : Nat) : Int)
        rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
      exact RatQ.eqv_trans (hneg_add _ _) (ratq_eqv_neg c1)
    have hreassoc : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.sq s1) (RatQ.neg (RatQ.mul s1 halfT)))
                  (RatQ.add (RatQ.neg (RatQ.mul halfT s1)) (RatQ.sq halfT)))
        (RatQ.add (RatQ.sub (RatQ.sq s1) (RatQ.mul t s1)) (RatQ.sq halfT)) := by
      have r1 := ratq_add_assoc_eqv (RatQ.sq s1) (RatQ.neg (RatQ.mul s1 halfT))
                   (RatQ.add (RatQ.neg (RatQ.mul halfT s1)) (RatQ.sq halfT))
      have r2 := RatQ.eqv_symm (ratq_add_assoc_eqv (RatQ.neg (RatQ.mul s1 halfT))
                   (RatQ.neg (RatQ.mul halfT s1)) (RatQ.sq halfT))
      have r3 := RatQ.eqv_trans r2 (ratq_eqv_add_left h2term)
      exact RatQ.eqv_trans r1
        (RatQ.eqv_trans (ratq_eqv_add_right r3)
          (RatQ.eqv_symm (ratq_add_assoc_eqv (RatQ.sq s1) (RatQ.neg (RatQ.mul t s1)) (RatQ.sq halfT))))
    have hsub_eta : RatQ.eqv (RatQ.sub (RatQ.sq s1) (RatQ.mul t s1))
                             (RatQ.add (RatQ.sub R (RatQ.mul t s1)) eta) := by
      have s1e := ratq_eqv_add_left (c := RatQ.neg (RatQ.mul t s1)) hsq1
      have s2e := ratq_add_assoc_eqv R eta (RatQ.neg (RatQ.mul t s1))
      have s3e := ratq_eqv_add_right (a := R) (RatQ.add_comm_eqv eta (RatQ.neg (RatQ.mul t s1)))
      have s4e := RatQ.eqv_symm (ratq_add_assoc_eqv R (RatQ.neg (RatQ.mul t s1)) eta)
      exact RatQ.eqv_trans s1e (RatQ.eqv_trans s2e (RatQ.eqv_trans s3e s4e))
    exact RatQ.eqv_trans e1 (RatQ.eqv_trans (ratq_eqv_add e2 e3)
      (RatQ.eqv_trans hreassoc (ratq_eqv_add_left hsub_eta)))
  have hsq_le : RatQ.le (RatQ.sq (RatQ.sub s1 halfT)) (RatQ.sq s2) := by
    have hl : RatQ.le (RatQ.add (RatQ.add (RatQ.sub R (RatQ.mul t s1)) eta) (RatQ.sq halfT))
                      (RatQ.add (RatQ.add Rhat eta) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide))) :=
      RatQ.add_le_add (RatQ.add_le_add hineq (RatQ.le_refl eta)) (RatQ.le_of_eqv hhalfT_sq)
    exact ratq_le_of_eqv_left (RatQ.eqv_symm hexp_sub) (ratq_le_of_eqv_right (RatQ.eqv_symm hsq2) hl)
  have hs1_sub_le : RatQ.le (RatQ.sub s1 halfT) s2 := ratq_le_of_sq_le_nonneg hs2 hsq_le
  have hs1_le : RatQ.le s1 (RatQ.add s2 halfT) := ratq_le_add_of_sub_le hs1_sub_le
  have hsq_rhs : RatQ.le (RatQ.sq s1) (RatQ.sq (RatQ.add s2 halfT)) :=
    ratq_sq_le_sq_of_nonneg hs1 hs1_le
  -- Expand `(s2 + halfT)^2 = s2^2 + t*s2 + t^2/4 = Rhat + eta + t*s2 + t^2/2`
  have hexp_add : RatQ.eqv (RatQ.sq (RatQ.add s2 halfT))
      (RatQ.add (uniformUcbValue Rhat t s2) eta) := by
    have e1 := ratq_right_distrib_eqv s2 halfT (RatQ.add s2 halfT)
    have e2 := ratq_left_distrib_eqv s2 s2 halfT
    have e3 := ratq_left_distrib_eqv halfT s2 halfT
    have hts2 : RatQ.eqv (RatQ.add (RatQ.mul s2 halfT) (RatQ.mul halfT s2)) (RatQ.mul t s2) := by
      have p1 := ratq_eqv_add_left (c := RatQ.mul halfT s2) (RatQ.mul_comm_eqv s2 halfT)
      have p2 : RatQ.eqv (RatQ.add (RatQ.mul halfT s2) (RatQ.mul halfT s2))
                         (RatQ.mul (RatQ.add halfT halfT) s2) :=
        RatQ.eqv_symm (ratq_right_distrib_eqv halfT halfT s2)
      have h11 : RatQ.eqv (RatQ.add RatQ.one RatQ.one) (RatQ.ofNat 2) := by decide
      have p3 : RatQ.eqv (RatQ.add halfT halfT) t :=
        RatQ.eqv_trans
          (RatQ.eqv_trans
            (ratq_eqv_add (RatQ.eqv_symm (ratq_one_mul_eqv halfT)) (RatQ.eqv_symm (ratq_one_mul_eqv halfT)))
            (RatQ.eqv_trans (RatQ.eqv_symm (ratq_right_distrib_eqv RatQ.one RatQ.one halfT))
              (ratq_eqv_mul_left h11)))
          h2halfT
      exact RatQ.eqv_trans p1 (RatQ.eqv_trans p2 (ratq_eqv_mul_left p3))
    have hre : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.sq s2) (RatQ.mul s2 halfT)) (RatQ.add (RatQ.mul halfT s2) (RatQ.sq halfT)))
        (RatQ.add (RatQ.add (RatQ.sq s2) (RatQ.mul t s2)) (RatQ.sq halfT)) := by
      have r1 := ratq_add_assoc_eqv (RatQ.sq s2) (RatQ.mul s2 halfT) (RatQ.add (RatQ.mul halfT s2) (RatQ.sq halfT))
      have r2 := RatQ.eqv_symm (ratq_add_assoc_eqv (RatQ.mul s2 halfT) (RatQ.mul halfT s2) (RatQ.sq halfT))
      have r3 := RatQ.eqv_trans r2 (ratq_eqv_add_left hts2)
      exact RatQ.eqv_trans r1
        (RatQ.eqv_trans (ratq_eqv_add_right r3)
          (RatQ.eqv_symm (ratq_add_assoc_eqv (RatQ.sq s2) (RatQ.mul t s2) (RatQ.sq halfT))))
    have hq4_plus_q4 : RatQ.eqv
        (RatQ.add (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide))
                  (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide)))
        (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 2) (by decide)) := by
      have hm : RatQ.eqv
          (RatQ.mul (RatQ.add (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide))
                              (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide)))
                    (RatQ.ofNat 4))
          (RatQ.mul (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 2) (by decide)) (RatQ.ofNat 4)) := by
        have hl1 := ratq_right_distrib_eqv (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide))
                      (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide)) (RatQ.ofNat 4)
        have hl2 := RatQ.eqv_trans hl1
          (ratq_eqv_add (ratq_divPos_mul_cancel_eqv (RatQ.sq t) (RatQ.ofNat 4) (by decide))
                        (ratq_divPos_mul_cancel_eqv (RatQ.sq t) (RatQ.ofNat 4) (by decide)))
        have h4_22 : RatQ.eqv (RatQ.ofNat 4) (RatQ.mul (RatQ.ofNat 2) (RatQ.ofNat 2)) := by
          show (4 : Int) * 1 = (2 * 2) * 1; rfl
        have hr1 := ratq_eqv_mul_right (a := RatQ.divPos (RatQ.sq t) (RatQ.ofNat 2) (by decide)) h4_22
        have hr2 := RatQ.eqv_trans hr1
          (RatQ.eqv_trans (RatQ.eqv_symm (ratq_mul_assoc_eqv _ (RatQ.ofNat 2) (RatQ.ofNat 2)))
            (ratq_eqv_mul_left (ratq_divPos_mul_cancel_eqv (RatQ.sq t) (RatQ.ofNat 2) (by decide))))
        have hr3 : RatQ.eqv (RatQ.mul (RatQ.sq t) (RatQ.ofNat 2))
                            (RatQ.add (RatQ.sq t) (RatQ.sq t)) := by
          have h11 : RatQ.eqv (RatQ.ofNat 2) (RatQ.add RatQ.one RatQ.one) := by decide
          exact RatQ.eqv_trans (ratq_eqv_mul_right h11)
            (RatQ.eqv_trans (ratq_left_distrib_eqv (RatQ.sq t) RatQ.one RatQ.one)
              (ratq_eqv_add (ratq_mul_one_eqv _) (ratq_mul_one_eqv _)))
        exact RatQ.eqv_trans hl2 (RatQ.eqv_symm (RatQ.eqv_trans hr2 hr3))
      exact ratq_eqv_of_mul_pos_eqv (by decide : RatQ.lt RatQ.zero (RatQ.ofNat 4)) hm
    -- Combine `(Rhat + eta + t^2/4) + t*s2 + t^2/4 = (Rhat + t*s2 + t^2/2) + eta`
    let q4 := RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide)
    let q2 := RatQ.divPos (RatQ.sq t) (RatQ.ofNat 2) (by decide)
    have hsub2 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.sq s2) (RatQ.mul t s2)) (RatQ.sq halfT))
                          (RatQ.add (RatQ.add (RatQ.add (RatQ.add Rhat eta) q4) (RatQ.mul t s2)) q4) :=
      ratq_eqv_add (ratq_eqv_add_left hsq2) hhalfT_sq
    have hperm : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.add (RatQ.add Rhat eta) q4) (RatQ.mul t s2)) q4)
        (RatQ.add (RatQ.add (RatQ.add Rhat (RatQ.mul t s2)) q2) eta) := by
      -- Rearrange `(((Rhat + eta) + q4) + t*s2) + q4` -> `((Rhat + t*s2) + (q4 + q4)) + eta`
      have hcomm4 : ∀ a b c d : RatQ,
          RatQ.eqv (RatQ.add (RatQ.add (RatQ.add a b) c) d)
                   (RatQ.add (RatQ.add (RatQ.add a d) c) b) := by
        intro a b c d
        have s1 := ratq_add_assoc_eqv (RatQ.add a b) c d
        have s2 := ratq_eqv_add_left (c := RatQ.add c d) (RatQ.add_comm_eqv a b)
        have s3 := ratq_add_assoc_eqv b a (RatQ.add c d)
        have s4 := RatQ.add_comm_eqv b (RatQ.add a (RatQ.add c d))
        have s5 := ratq_eqv_add_left (c := b) (RatQ.eqv_symm (ratq_add_assoc_eqv a c d))
        have s6 := ratq_eqv_add_left (c := b) (ratq_eqv_add_left (c := d) (RatQ.add_comm_eqv a c))
        -- simpler: move b past c then d
        have m1 := ratq_add_assoc_eqv a b c
        have m2 := ratq_eqv_add_right (a := a) (RatQ.add_comm_eqv b c)
        have m3 := RatQ.eqv_symm (ratq_add_assoc_eqv a c b)
        have mbc : RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add (RatQ.add a c) b) :=
          RatQ.eqv_trans m1 (RatQ.eqv_trans m2 m3)
        have mbcd := RatQ.eqv_trans (ratq_eqv_add_left (c := d) mbc)
                       (RatQ.eqv_trans (ratq_add_assoc_eqv (RatQ.add a c) b d)
                         (RatQ.eqv_trans (ratq_eqv_add_right (RatQ.add_comm_eqv b d))
                           (RatQ.eqv_symm (ratq_add_assoc_eqv (RatQ.add a c) d b))))
        have mcd : RatQ.eqv (RatQ.add (RatQ.add a c) d) (RatQ.add (RatQ.add a d) c) :=
          RatQ.eqv_trans (ratq_add_assoc_eqv a c d)
            (RatQ.eqv_trans (ratq_eqv_add_right (RatQ.add_comm_eqv c d))
              (RatQ.eqv_symm (ratq_add_assoc_eqv a d c)))
        exact RatQ.eqv_trans mbcd (ratq_eqv_add_left (c := b) mcd)
      -- Move `eta` to the right end: `(((Rhat + eta) + q4) + ts2) + q4`
      -- Step 1: swap `eta` and `ts2` inside `((Rhat + eta) + q4) + ts2`
      have k1 := ratq_eqv_add_left (c := q4) (hcomm4 Rhat eta q4 (RatQ.mul t s2))
      -- Now `(((Rhat + ts2) + q4) + eta) + q4` -> swap `eta` and outer `q4`
      have k2 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.add (RatQ.add Rhat (RatQ.mul t s2)) q4) eta) q4)
                         (RatQ.add (RatQ.add (RatQ.add (RatQ.add Rhat (RatQ.mul t s2)) q4) q4) eta) :=
        RatQ.eqv_trans (ratq_add_assoc_eqv _ eta q4)
          (RatQ.eqv_trans (ratq_eqv_add_right (RatQ.add_comm_eqv eta q4))
            (RatQ.eqv_symm (ratq_add_assoc_eqv _ q4 eta)))
      have k3 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.add Rhat (RatQ.mul t s2)) q4) q4)
                         (RatQ.add (RatQ.add Rhat (RatQ.mul t s2)) q2) :=
        RatQ.eqv_trans (ratq_add_assoc_eqv (RatQ.add Rhat (RatQ.mul t s2)) q4 q4)
          (ratq_eqv_add_right hq4_plus_q4)
      exact RatQ.eqv_trans k1 (RatQ.eqv_trans k2 (ratq_eqv_add_left (c := eta) k3))
    exact RatQ.eqv_trans e1 (RatQ.eqv_trans (ratq_eqv_add e2 e3)
      (RatQ.eqv_trans hre (RatQ.eqv_trans hsub2 hperm)))
  have hadd_le : RatQ.le (RatQ.add R eta) (RatQ.add (uniformUcbValue Rhat t s2) eta) :=
    ratq_le_of_eqv_left hsq1 (ratq_le_of_eqv_right hexp_add hsq_rhs)
  exact ratq_le_of_eqv_right (ratq_add_sub_cancel_eqv (uniformUcbValue Rhat t s2) eta)
    (ratq_le_sub_of_add_le hadd_le)

/-- **Optimal Threshold Identity (`cor:normalized_vapnik_UCB`):**
    At `x = alpha - t · s_alpha` (with `s_alpha² = alpha + eta` and `t/2 ≤ s_alpha`),
    `s2 = s_alpha - t/2 ≥ 0` satisfies `s2² = x + eta + t²/4` and `uniformUcbValue x t s2 = alpha`. -/
theorem cor_normalized_vapnik_optimal_x
    (alpha eta t sAlpha : RatQ)
    (hsqA : RatQ.eqv (RatQ.sq sAlpha) (RatQ.add alpha eta))
    (hge : RatQ.le (RatQ.divPos t (RatQ.ofNat 2) (by decide)) sAlpha) :
    let x := uniformOptimalEmpThreshold alpha t sAlpha
    let s2 := RatQ.sub sAlpha (RatQ.divPos t (RatQ.ofNat 2) (by decide))
    RatQ.le RatQ.zero s2 ∧
    RatQ.eqv (RatQ.sq s2) (RatQ.add (RatQ.add x eta) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide))) ∧
    RatQ.eqv (uniformUcbValue x t s2) alpha := by
  let halfT := RatQ.divPos t (RatQ.ofNat 2) (by decide)
  let x := uniformOptimalEmpThreshold alpha t sAlpha
  let s2 := RatQ.sub sAlpha halfT
  have hs2_nn : RatQ.le RatQ.zero s2 := ratq_sub_nonneg_of_le hge
  have h2halfT : RatQ.eqv (RatQ.mul (RatQ.ofNat 2) halfT) t :=
    RatQ.eqv_trans (RatQ.mul_comm_eqv _ _) (ratq_divPos_mul_cancel_eqv t (RatQ.ofNat 2) (by decide))
  have hhalfT_sq : RatQ.eqv (RatQ.sq halfT) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide)) := by
    have h4 : RatQ.eqv (RatQ.mul (RatQ.sq halfT) (RatQ.ofNat 4)) (RatQ.sq t) := by
      have h4eq : RatQ.eqv (RatQ.ofNat 4) (RatQ.mul (RatQ.ofNat 2) (RatQ.ofNat 2)) := by
        show (4 : Int) * 1 = (2 * 2) * 1; rfl
      have hs : RatQ.eqv (RatQ.mul (RatQ.mul halfT halfT) (RatQ.mul (RatQ.ofNat 2) (RatQ.ofNat 2)))
                         (RatQ.mul (RatQ.mul halfT (RatQ.ofNat 2)) (RatQ.mul halfT (RatQ.ofNat 2))) := by
        have a1 := ratq_mul_assoc_eqv halfT halfT (RatQ.mul (RatQ.ofNat 2) (RatQ.ofNat 2))
        have a2 := RatQ.eqv_symm (ratq_mul_assoc_eqv halfT (RatQ.ofNat 2) (RatQ.ofNat 2))
        have a3 : RatQ.eqv (RatQ.mul (RatQ.mul halfT (RatQ.ofNat 2)) (RatQ.ofNat 2))
                           (RatQ.mul (RatQ.mul (RatQ.ofNat 2) halfT) (RatQ.ofNat 2)) :=
          ratq_eqv_mul_left (RatQ.mul_comm_eqv halfT (RatQ.ofNat 2))
        have a4 := ratq_mul_assoc_eqv (RatQ.ofNat 2) halfT (RatQ.ofNat 2)
        have amid := RatQ.eqv_trans a2 (RatQ.eqv_trans a3 a4)
        have a5 := RatQ.eqv_trans a1 (ratq_eqv_mul_right amid)
        exact RatQ.eqv_trans a5 (RatQ.eqv_symm (ratq_mul_assoc_eqv halfT (RatQ.ofNat 2) (RatQ.mul halfT (RatQ.ofNat 2))))
      exact RatQ.eqv_trans (ratq_eqv_mul_right h4eq)
        (RatQ.eqv_trans hs (ratq_eqv_mul (ratq_divPos_mul_cancel_eqv t (RatQ.ofNat 2) (by decide))
                                        (ratq_divPos_mul_cancel_eqv t (RatQ.ofNat 2) (by decide))))
    apply RatQ.le_antisymm_eqv
    · exact (ratq_le_divPos_iff _).mpr (RatQ.le_of_eqv h4)
    · exact (ratq_divPos_le_iff _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm h4))
  have hs2_sq : RatQ.eqv (RatQ.sq s2)
      (RatQ.add (RatQ.add x eta) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide))) := by
    have e1 := ratq_right_distrib_eqv sAlpha (RatQ.neg halfT) (RatQ.sub sAlpha halfT)
    have e2 := ratq_left_distrib_sub_eqv sAlpha sAlpha halfT
    have e3 : RatQ.eqv (RatQ.mul (RatQ.neg halfT) (RatQ.sub sAlpha halfT))
                       (RatQ.add (RatQ.neg (RatQ.mul halfT sAlpha)) (RatQ.sq halfT)) :=
      RatQ.eqv_trans (ratq_neg_mul_eqv halfT (RatQ.sub sAlpha halfT))
        (RatQ.eqv_trans (ratq_eqv_neg (ratq_left_distrib_sub_eqv halfT sAlpha halfT)) (by
          let a := RatQ.mul halfT sAlpha
          let b := RatQ.sq halfT
          show (-(a.num * (b.den : Int) + (-b.num) * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
               ((-a.num) * (b.den : Int) + b.num * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
          rw [Int.neg_add, Int.neg_mul, Int.neg_mul, Int.neg_neg]))
    have h2term : RatQ.eqv (RatQ.add (RatQ.neg (RatQ.mul sAlpha halfT)) (RatQ.neg (RatQ.mul halfT sAlpha)))
                           (RatQ.neg (RatQ.mul t sAlpha)) := by
      have p1 : RatQ.eqv (RatQ.add (RatQ.mul sAlpha halfT) (RatQ.mul halfT sAlpha))
                         (RatQ.add (RatQ.mul halfT sAlpha) (RatQ.mul halfT sAlpha)) :=
        ratq_eqv_add_left (RatQ.mul_comm_eqv sAlpha halfT)
      have p2 : RatQ.eqv (RatQ.add (RatQ.mul halfT sAlpha) (RatQ.mul halfT sAlpha))
                         (RatQ.mul (RatQ.add halfT halfT) sAlpha) :=
        RatQ.eqv_symm (ratq_right_distrib_eqv halfT halfT sAlpha)
      have h11 : RatQ.eqv (RatQ.add RatQ.one RatQ.one) (RatQ.ofNat 2) := by decide
      have p3 : RatQ.eqv (RatQ.add halfT halfT) t :=
        RatQ.eqv_trans
          (RatQ.eqv_trans
            (ratq_eqv_add (RatQ.eqv_symm (ratq_one_mul_eqv halfT)) (RatQ.eqv_symm (ratq_one_mul_eqv halfT)))
            (RatQ.eqv_trans (RatQ.eqv_symm (ratq_right_distrib_eqv RatQ.one RatQ.one halfT))
              (ratq_eqv_mul_left h11)))
          h2halfT
      have c1 := RatQ.eqv_trans p1 (RatQ.eqv_trans p2 (ratq_eqv_mul_left p3))
      have hneg_add : ∀ a b : RatQ, RatQ.eqv (RatQ.add (RatQ.neg a) (RatQ.neg b)) (RatQ.neg (RatQ.add a b)) := by
        intro a b
        show ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int) =
             (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int)
        rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
      exact RatQ.eqv_trans (hneg_add _ _) (ratq_eqv_neg c1)
    have hreassoc : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.sq sAlpha) (RatQ.neg (RatQ.mul sAlpha halfT)))
                  (RatQ.add (RatQ.neg (RatQ.mul halfT sAlpha)) (RatQ.sq halfT)))
        (RatQ.add (RatQ.sub (RatQ.sq sAlpha) (RatQ.mul t sAlpha)) (RatQ.sq halfT)) := by
      have r1 := ratq_add_assoc_eqv (RatQ.sq sAlpha) (RatQ.neg (RatQ.mul sAlpha halfT))
                   (RatQ.add (RatQ.neg (RatQ.mul halfT sAlpha)) (RatQ.sq halfT))
      have r2 := RatQ.eqv_symm (ratq_add_assoc_eqv (RatQ.neg (RatQ.mul sAlpha halfT))
                   (RatQ.neg (RatQ.mul halfT sAlpha)) (RatQ.sq halfT))
      have r3 := RatQ.eqv_trans r2 (ratq_eqv_add_left h2term)
      exact RatQ.eqv_trans r1
        (RatQ.eqv_trans (ratq_eqv_add_right r3)
          (RatQ.eqv_symm (ratq_add_assoc_eqv (RatQ.sq sAlpha) (RatQ.neg (RatQ.mul t sAlpha)) (RatQ.sq halfT))))
    have hsub_eta : RatQ.eqv (RatQ.sub (RatQ.sq sAlpha) (RatQ.mul t sAlpha))
                             (RatQ.add x eta) := by
      have s1e := ratq_eqv_add_left (c := RatQ.neg (RatQ.mul t sAlpha)) hsqA
      have s2e := ratq_add_assoc_eqv alpha eta (RatQ.neg (RatQ.mul t sAlpha))
      have s3e := ratq_eqv_add_right (a := alpha) (RatQ.add_comm_eqv eta (RatQ.neg (RatQ.mul t sAlpha)))
      have s4e := RatQ.eqv_symm (ratq_add_assoc_eqv alpha (RatQ.neg (RatQ.mul t sAlpha)) eta)
      exact RatQ.eqv_trans s1e (RatQ.eqv_trans s2e (RatQ.eqv_trans s3e s4e))
    exact RatQ.eqv_trans e1 (RatQ.eqv_trans (ratq_eqv_add e2 e3)
      (RatQ.eqv_trans hreassoc (ratq_eqv_add hsub_eta hhalfT_sq)))
  have hts2 : RatQ.eqv (RatQ.mul t s2)
                       (RatQ.sub (RatQ.mul t sAlpha) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 2) (by decide))) := by
    have h1 := ratq_left_distrib_sub_eqv t sAlpha halfT
    have h2 : RatQ.eqv (RatQ.mul t halfT) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 2) (by decide)) := by
      have hm : RatQ.eqv (RatQ.mul (RatQ.mul t halfT) (RatQ.ofNat 2))
                         (RatQ.mul (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 2) (by decide)) (RatQ.ofNat 2)) :=
        RatQ.eqv_trans (ratq_mul_assoc_eqv t halfT (RatQ.ofNat 2))
          (RatQ.eqv_trans (ratq_eqv_mul_right (ratq_divPos_mul_cancel_eqv t (RatQ.ofNat 2) (by decide)))
            (RatQ.eqv_symm (ratq_divPos_mul_cancel_eqv (RatQ.sq t) (RatQ.ofNat 2) (by decide))))
      exact ratq_eqv_of_mul_pos_eqv (by decide : RatQ.lt RatQ.zero (RatQ.ofNat 2)) hm
    exact RatQ.eqv_trans h1 (ratq_eqv_sub (RatQ.eqv_refl _) h2)
  have hval : RatQ.eqv (uniformUcbValue x t s2) alpha := by
    unfold uniformUcbValue x uniformOptimalEmpThreshold
    let q2 := RatQ.divPos (RatQ.sq t) (RatQ.ofNat 2) (by decide)
    have step1 := ratq_eqv_add_left (c := q2) (ratq_eqv_add_right (a := RatQ.sub alpha (RatQ.mul t sAlpha)) hts2)
    have step2 := ratq_add_assoc_eqv (RatQ.sub alpha (RatQ.mul t sAlpha))
                    (RatQ.sub (RatQ.mul t sAlpha) q2) q2
    have step3 := ratq_eqv_add_right (a := RatQ.sub alpha (RatQ.mul t sAlpha))
                    (ratq_sub_add_cancel_eqv (RatQ.mul t sAlpha) q2)
    have step4 := ratq_sub_add_cancel_eqv alpha (RatQ.mul t sAlpha)
    exact RatQ.eqv_trans step1 (RatQ.eqv_trans step2 (RatQ.eqv_trans step3 step4))
  exact ⟨hs2_nn, hs2_sq, hval⟩

end LttRiskCert.Proofs.HbUniform
