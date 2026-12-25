/-
  LttRiskCert.Proofs.LttMaster — Pillar 1 Certified Proofs (`LT01`, `LT02`):
  - `thm_master_multiple_testing_simultaneous` (`thm:master-multiple-testing`, `eq:fwer_control`)
  - `thm_master_multiple_testing_rcp` (`def:rcp`, arbitrary data-dependent post-selection)
  - `prop_multirisk_max_pvalue` (`prop:multirisk-pvalue`, zero Bonferroni penalty across risks)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core
import LttRiskCert.Spec.LttMaster

namespace LttRiskCert.Proofs.LttMaster

open ConstellationCore
open ConstellationCore.RatQ
open LttRiskCert
open LttRiskCert.Spec

theorem isNullHyp_compl_eq_isSafeHyp {N : Nat} (R : Fin N → RatQ) (alpha : RatQ) (j : Fin N) :
    (!isNullHyp R alpha j) = isSafeHyp R alpha j := by
  unfold isNullHyp isSafeHyp
  cases hlt : RatQ.bltRat alpha (R j)
  · have hnotlt : ¬ RatQ.lt alpha (R j) := by
      intro hl
      have ht := (RatQ.bltRat_iff alpha (R j)).mpr hl
      rw [hlt] at ht
      exact Bool.noConfusion ht
    have hle : RatQ.le (R j) alpha := by
      cases Int.le_total ((R j).num * (alpha.den : Int)) (alpha.num * ((R j).den : Int)) with
      | inl h => exact h
      | inr hge =>
        cases int_lt_or_eq_of_le hge with
        | inl hl => exact False.elim (hnotlt hl)
        | inr heq => exact Int.le_of_eq heq.symm
    exact ((RatQ.bleRat_iff (R j) alpha).mpr hle).symm
  · have hlt_p : RatQ.lt alpha (R j) := (RatQ.bltRat_iff alpha (R j)).mp hlt
    cases hle : RatQ.bleRat (R j) alpha
    · rfl
    · exact False.elim (int_not_le_of_lt hlt_p ((RatQ.bleRat_iff (R j) alpha).mp hle))

private theorem not_anyFin_eq_allFin_not {n : Nat} (p : Fin n → Bool) :
    (!anyFin p) = allFin (fun i => !p i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (!(anyFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ||
            p ⟨n, Nat.lt_succ_self n⟩)) =
         (allFin (fun i : Fin n => !p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) &&
          !p ⟨n, Nat.lt_succ_self n⟩)
    rw [← ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    cases anyFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
    cases p ⟨n, Nat.lt_succ_self n⟩ <;> rfl

/-- Exact event duality: no false discovery iff every rejected hypothesis has `R(j) ≤ alpha`. -/
theorem falseDiscovery_compl_eq_allRejectedSafe {m N : Nat}
    (R : Fin N → RatQ) (alpha : RatQ) (rej : Fin m → Fin N → Bool) (ω : Fin m) :
    (!falseDiscoveryEv R alpha rej ω) = allRejectedSafeEv R alpha rej ω := by
  unfold falseDiscoveryEv allRejectedSafeEv
  rw [not_anyFin_eq_allFin_not]
  have hpoint : ∀ j : Fin N,
      (!(rej ω j && isNullHyp R alpha j)) = (!rej ω j || isSafeHyp R alpha j) := by
    intro j
    rw [← isNullHyp_compl_eq_isSafeHyp R alpha j]
    cases rej ω j <;> cases isNullHyp R alpha j <;> rfl
  have hall_congr : ∀ {k : Nat} (f g : Fin k → Bool),
      (∀ i, f i = g i) → allFin f = allFin g := by
    intro k f g hfg
    induction k with
    | zero => rfl
    | succ k ih =>
      show (allFin (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) &&
            f ⟨k, Nat.lt_succ_self k⟩) =
           (allFin (fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) &&
            g ⟨k, Nat.lt_succ_self k⟩)
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             (fun i => hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
          hfg ⟨k, Nat.lt_succ_self k⟩]
  exact hall_congr _ _ hpoint

/-- Empty rejection set `Lambda_hat(ω) = ∅` is vacuously safe (`sup_∅ = -∞`). -/
theorem empty_rejection_vacuously_safe {m N : Nat}
    (R : Fin N → RatQ) (alpha : RatQ) (rej : Fin m → Fin N → Bool) (ω : Fin m)
    (hempty : ∀ j : Fin N, rej ω j = false) :
    allRejectedSafeEv R alpha rej ω = true := by
  unfold allRejectedSafeEv
  apply (allFin_eq_true_iff _).mpr
  intro j
  rw [hempty j]
  rfl

/-- **Theorem 1 (`thm:master-multiple-testing`, `eq:fwer_control`) — Simultaneous Risk Control:**
    If an FWER-controlling algorithm satisfies `FwerControlSpec` at level `delta`, then
    `P(∀ j ∈ Lambda_hat, R(j) ≤ alpha) ≥ 1 - delta`. -/
theorem thm_master_multiple_testing_simultaneous {m N : Nat}
    (w : Fin m → RatQ) (R : Fin N → RatQ) (alpha delta : RatQ)
    (rej : Fin m → Fin N → Bool)
    (hlaw : ProbLawSpec w)
    (hfwer : FwerControlSpec w (falseDiscoveryEv R alpha rej) delta) :
    RcpSpec w (allRejectedSafeEv R alpha rej) delta := by
  have hrcp := eventProb_fwer_implies_rcp hlaw hfwer
  have heqv : RatQ.eqv (eventProb w (fun ω => !falseDiscoveryEv R alpha rej ω))
                       (eventProb w (allRejectedSafeEv R alpha rej)) :=
    eventProb_congr_eqv (fun ω => falseDiscovery_compl_eq_allRejectedSafe R alpha rej ω)
  exact ratq_le_of_eqv_right heqv hrcp

/-- **Theorem 1 (`thm:master-multiple-testing`, `def:rcp`) — Arbitrary Post-Selection RCP:**
    For ANY data-dependent post-selector `pick` choosing `pick ω ∈ Lambda_hat(ω)` whenever
    `Lambda_hat(ω) ≠ ∅`, `T_{pick}` is an `(alpha, delta)`-RCP. -/
theorem thm_master_multiple_testing_rcp {m N : Nat}
    (w : Fin m → RatQ) (R : Fin N → RatQ) (alpha delta : RatQ)
    (rej : Fin m → Fin N → Bool) (pick : Fin m → Fin N)
    (hlaw : ProbLawSpec w)
    (hfwer : FwerControlSpec w (falseDiscoveryEv R alpha rej) delta)
    (hpick : ValidPostSelector rej pick) :
    RcpSpec w (rcpSelectedSafeEv R alpha rej pick) delta := by
  have hsim := thm_master_multiple_testing_simultaneous w R alpha delta rej hlaw hfwer
  have hmono : RatQ.le (eventProb w (allRejectedSafeEv R alpha rej))
                       (eventProb w (rcpSelectedSafeEv R alpha rej pick)) := by
    apply eventProb_mono hlaw.1
    intro ω hsafe
    unfold rcpSelectedSafeEv
    cases hne : anyFin (rej ω) with
    | false => rfl
    | true =>
      have hmem : rej ω (pick ω) = true := hpick ω hne
      have hall := (allFin_eq_true_iff _).mp hsafe (pick ω)
      rw [hmem] at hall
      exact hall
  exact RatQ.le_trans hsim hmono

/-- `maxFinSucc` dominates every coordinate `l : Fin (M + 1)`. -/
theorem maxFinSucc_ge {M : Nat} (f : Fin (M + 1) → RatQ) (l : Fin (M + 1)) :
    RatQ.le (f l) (maxFinSucc f) := by
  induction M with
  | zero =>
    have hl0 : l = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l.isLt))
    rw [hl0]
    exact RatQ.le_refl _
  | succ M ih =>
    show RatQ.le (f l)
      (RatQ.maxQ (maxFinSucc (fun j : Fin (M + 1) => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                 (f ⟨M + 1, Nat.lt_succ_self (M + 1)⟩))
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l.isLt) with
    | inl hlt =>
      have hsub := ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨l.val, hlt⟩
      have hfl : f ⟨l.val, Nat.lt_succ_of_lt hlt⟩ = f l := by cases l; rfl
      rw [hfl] at hsub
      exact RatQ.le_trans hsub (RatQ.left_le_maxQ _ _)
    | inr heq =>
      have hfin : l = ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ := Fin.ext heq
      rw [hfin]
      exact RatQ.right_le_maxQ _ _

/-- **Proposition (`prop:multirisk-pvalue`, `LT02`):**
    Under composite null (`∃ l, H_{j,l}` with valid `p_{j,l}`), `p_j := max_l p_{j,l}` is a valid
    super-uniform p-value at every level `u` (discharges Tier-1 `MultiRiskValidSpec` with 0
    Bonferroni penalty across `M + 1` risks). -/
theorem prop_multirisk_max_pvalue {m M : Nat}
    (w : Fin m → RatQ) (pMat : Fin m → Fin (M + 1) → RatQ) (u : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) :
    MultiRiskValidSpec w pMat (multiriskMaxPval pMat) u := by
  intro ⟨l, hlvalid⟩
  unfold ValidPValueSpec at hlvalid ⊢
  have hmono : RatQ.le
      (eventProb w (fun ω => RatQ.bleRat (multiriskMaxPval pMat ω) u))
      (eventProb w (fun ω => RatQ.bleRat (pMat ω l) u)) := by
    apply eventProb_mono hw
    intro ω hmax
    have hle_max : RatQ.le (maxFinSucc (pMat ω)) u := (RatQ.bleRat_iff _ _).mp hmax
    have hle_l : RatQ.le (pMat ω l) u := RatQ.le_trans (maxFinSucc_ge (pMat ω) l) hle_max
    exact (RatQ.bleRat_iff _ _).mpr hle_l
  exact RatQ.le_trans hmono hlvalid

end LttRiskCert.Proofs.LttMaster
