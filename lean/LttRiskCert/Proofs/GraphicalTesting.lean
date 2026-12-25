/-
  LttRiskCert.Proofs.GraphicalTesting — Pillar 4 Certified Proofs (`LT07`, `LT08`):
  - `sgt_step_alpha_mono`, `sgt_step_budget_conserved`, `sgt_step_row_substochastic`
  - `sgt_inv_holds_all_reachable` (`ConstellationCore.Protocol.inv_holds_all_reachable`)
  - `sgt_rejected_count_mono` (`ConstellationCore.Protocol.epoch_mono_reachable`)
  - `prop_sgt_fwer_of_closed_budget` (`prop:sgt` FWER ≤ delta under arbitrary dependence)
  - `bonferroni_is_valid_sgt` & `fallback_is_valid_sgt`
  - `hamming_interior_row_sum_eq_one` & `hamming_balanced_inflow_universal` (`def:balanced_inflow`)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core
import LttRiskCert.Spec.LttMaster
import LttRiskCert.Spec.FixedSequence
import LttRiskCert.Spec.GraphicalTesting

namespace LttRiskCert.Proofs.GraphicalTesting

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open LttRiskCert
open LttRiskCert.Spec

/-! ### 1. Bretz SGT Step Invariants & Reachability (`LT07`, `alg:graphical_fwer`) -/

/-- Rejecting node `i` never decreases the error budget `alpha_j` of any remaining active node `j ≠ i`. -/
theorem sgt_step_alpha_mono {N : Nat} (st : SgtState N) (i j : Fin N) (delta : RatQ)
    (hinv : SgtValidStateSpec st.active st.alpha st.G delta)
    (hj : st.active j = true) (hne : j.val ≠ i.val) :
    RatQ.le (st.alpha j) ((sgtStepState st i).alpha j) := by
  unfold sgtStepState
  have hact : (st.active j && decide (j.val ≠ i.val)) = true := by
    rw [hj, decide_eq_true hne]; rfl
  simp only [hact]
  exact ratq_le_add_of_nonneg (RatQ.mul_nonneg (hinv.1 i) (hinv.2.2.1 i j))

theorem sgt_step_alpha_nonneg {N : Nat} (st : SgtState N) (i j : Fin N) (delta : RatQ)
    (hinv : SgtValidStateSpec st.active st.alpha st.G delta) :
    RatQ.le RatQ.zero ((sgtStepState st i).alpha j) := by
  show RatQ.le RatQ.zero (match st.active j && decide (j.val ≠ i.val) with
    | true => RatQ.add (st.alpha j) (RatQ.mul (st.alpha i) (st.G i j))
    | false => RatQ.zero)
  cases (st.active j && decide (j.val ≠ i.val)) with
  | false => exact RatQ.le_refl RatQ.zero
  | true =>
    exact ratq_le_of_eqv_left (ratq_add_zero_eqv RatQ.zero)
      (RatQ.add_le_add (hinv.1 j) (RatQ.mul_nonneg (hinv.1 i) (hinv.2.2.1 i j)))

/-- Exact Bretz budget conservation: rejecting active node `i` satisfies
    `∑_{j ∈ active'} alpha'_j ≤ ∑_{j ∈ active} alpha_j ≤ delta`. -/
theorem sgt_step_budget_conserved {N : Nat} (st : SgtState N) (i : Fin N) (delta : RatQ)
    (hinv : SgtValidStateSpec st.active st.alpha st.G delta)
    (hi : st.active i = true) :
    RatQ.le (eventProb (sgtStepState st i).alpha (sgtStepState st i).active)
            (eventProb st.alpha st.active) := by
  let st' := sgtStepState st i
  have hsplit_alpha := sumFinRatQ_split_eqv (fun j => eventWeight (st.active j) (st.alpha j)) i
  have hsplit_g := sumFinRatQ_split_eqv (fun j => eventWeight (st.active j) (st.G i j)) i
  have hterm_congr : ∀ j : Fin N,
      RatQ.eqv (eventWeight (st'.active j) (st'.alpha j))
               (RatQ.add (eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.alpha j)))
                         (RatQ.mul (st.alpha i)
                           (eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G i j))))) := by
    intro j
    show RatQ.eqv
      (eventWeight (st.active j && decide (j.val ≠ i.val))
        (match st.active j && decide (j.val ≠ i.val) with
         | true => RatQ.add (st.alpha j) (RatQ.mul (st.alpha i) (st.G i j))
         | false => RatQ.zero))
      (RatQ.add (eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.alpha j)))
                (RatQ.mul (st.alpha i)
                  (eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G i j)))))
    cases st.active j <;> cases decide (j.val ≠ i.val)
    · exact RatQ.eqv_symm (RatQ.eqv_trans (ratq_eqv_add_right (ratq_mul_zero_eqv (st.alpha i))) (ratq_add_zero_eqv RatQ.zero))
    · exact RatQ.eqv_symm (RatQ.eqv_trans (ratq_eqv_add_right (ratq_mul_zero_eqv (st.alpha i))) (ratq_add_zero_eqv RatQ.zero))
    · exact RatQ.eqv_symm (RatQ.eqv_trans (ratq_eqv_add_right (ratq_mul_zero_eqv (st.alpha i))) (ratq_add_zero_eqv RatQ.zero))
    · exact RatQ.eqv_refl _
  have hsum_eq : RatQ.eqv (eventProb st'.alpha st'.active)
      (RatQ.add (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.alpha j))))
                (RatQ.mul (st.alpha i)
                  (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G i j)))))) :=
    RatQ.eqv_trans (sumFinRatQ_congr_eqv hterm_congr)
      (RatQ.eqv_trans (sumFinRatQ_add_eqv _ _)
        (ratq_eqv_add_right (sumFinRatQ_scale_left_eqv (st.alpha i) _)))
  -- Row sum of `G i` excluding `i` equals full row sum of `G i` (since `G i i = 0`) ≤ 1
  have hg_diag : RatQ.eqv (eventWeight (st.active i) (st.G i i)) RatQ.zero := by
    rw [hi]; exact hinv.2.2.2.1 i
  have hg_rest_eq : RatQ.eqv
      (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G i j))))
      (eventProb (fun j => st.G i j) st.active) :=
    RatQ.eqv_symm (RatQ.eqv_trans hsplit_g
      (RatQ.eqv_trans (ratq_eqv_add_left hg_diag) (ratq_zero_add_eqv _)))
  have hg_rest_le1 : RatQ.le
      (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G i j))))
      RatQ.one :=
    ratq_le_of_eqv_left (RatQ.eqv_symm hg_rest_eq) (hinv.2.2.2.2 i)
  have hmul_le : RatQ.le
      (RatQ.mul (st.alpha i)
        (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G i j)))))
      (st.alpha i) :=
    ratq_le_of_eqv_right (ratq_mul_one_eqv (st.alpha i))
      (RatQ.mul_le_mul_of_nonneg_left hg_rest_le1 (hinv.1 i))
  have htot_le : RatQ.le
      (RatQ.add (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.alpha j))))
                (RatQ.mul (st.alpha i)
                  (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G i j))))))
      (RatQ.add (st.alpha i)
                (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.alpha j))))) :=
    ratq_le_of_eqv_right (RatQ.add_comm_eqv _ _) (RatQ.add_le_add (RatQ.le_refl _) hmul_le)
  have hhi_eq : eventWeight (st.active i) (st.alpha i) = st.alpha i := by rw [hi]; rfl
  rw [hhi_eq] at hsplit_alpha
  exact ratq_le_of_eqv_left (RatQ.eqv_symm hsum_eq)
    (ratq_le_of_eqv_right (RatQ.eqv_symm hsplit_alpha) htot_le)

private theorem divOneSubProd_nonneg {num p q : RatQ} (hnum : RatQ.le RatQ.zero num) :
    RatQ.le RatQ.zero (divOneSubProd num p q) := by
  unfold divOneSubProd
  split
  · exact ratq_divPos_nonneg hnum _
  · exact RatQ.le_refl RatQ.zero

private theorem divOneSubProd_eq_zero_of_false {num p q : RatQ}
    (hf : RatQ.bltRat (RatQ.mul p q) RatQ.one = false) :
    divOneSubProd num p q = RatQ.zero := by
  unfold divOneSubProd
  split
  · rename_i ht; rw [hf] at ht; exact False.elim (Bool.noConfusion ht)
  · rfl

theorem sgt_step_graph_nonneg {N : Nat} (st : SgtState N) (i k j : Fin N) (delta : RatQ)
    (hinv : SgtValidStateSpec st.active st.alpha st.G delta) :
    RatQ.le RatQ.zero ((sgtStepState st i).G k j) := by
  show RatQ.le RatQ.zero
    (match (st.active k && decide (k.val ≠ i.val)) &&
           (st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val) with
     | true => divOneSubProd (RatQ.add (st.G k j) (RatQ.mul (st.G k i) (st.G i j))) (st.G k i) (st.G i k)
     | false => RatQ.zero)
  cases ((st.active k && decide (k.val ≠ i.val)) &&
         (st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val)) with
  | false => exact RatQ.le_refl RatQ.zero
  | true =>
    have hnum : RatQ.le RatQ.zero (RatQ.add (st.G k j) (RatQ.mul (st.G k i) (st.G i j))) :=
      ratq_le_of_eqv_left (ratq_add_zero_eqv RatQ.zero)
        (RatQ.add_le_add (hinv.2.2.1 k j) (RatQ.mul_nonneg (hinv.2.2.1 k i) (hinv.2.2.1 i j)))
    exact divOneSubProd_nonneg hnum

theorem sgt_step_graph_diag_zero {N : Nat} (st : SgtState N) (i k : Fin N) :
    RatQ.eqv ((sgtStepState st i).G k k) RatQ.zero := by
  show RatQ.eqv
    (match (st.active k && decide (k.val ≠ i.val)) &&
           (st.active k && decide (k.val ≠ i.val)) && decide (k.val ≠ k.val) with
     | true => divOneSubProd (RatQ.add (st.G k k) (RatQ.mul (st.G k i) (st.G i k))) (st.G k i) (st.G i k)
     | false => RatQ.zero) RatQ.zero
  have hne : decide (k.val ≠ k.val) = false := decide_eq_false (fun h => h rfl)
  rw [hne]
  cases (st.active k && decide (k.val ≠ i.val)) <;> exact RatQ.eqv_refl RatQ.zero

/-- **Exact Bretz Row Sub-Stochasticity Preservation (`alg:graphical_fwer`):**
    Under the fractional weight update `G'_{k,j} = (G_{k,j} + G_{k,i} G_{i,j}) / (1 - G_{k,i} G_{i,k})`,
    every row sum remains `≤ 1` via exact cancellation of `(1 - G_{k,i} G_{i,k}) > 0`! -/
theorem sgt_step_row_substochastic {N : Nat} (st : SgtState N) (i k : Fin N) (delta : RatQ)
    (hinv : SgtValidStateSpec st.active st.alpha st.G delta)
    (hi : st.active i = true) :
    RatQ.le (eventProb (fun j => (sgtStepState st i).G k j) (sgtStepState st i).active) RatQ.one := by
  let st' := sgtStepState st i
  cases hkact : (st.active k && decide (k.val ≠ i.val)) with
  | false =>
    have hz : RatQ.eqv (eventProb (fun j => st'.G k j) st'.active) RatQ.zero := by
      have hcon : RatQ.eqv (eventProb (fun j => st'.G k j) st'.active)
                           (sumFinRatQ (fun _ : Fin N => RatQ.zero)) := by
        apply sumFinRatQ_congr_eqv
        intro j
        show RatQ.eqv
          (eventWeight (st.active j && decide (j.val ≠ i.val))
            (match (st.active k && decide (k.val ≠ i.val)) &&
                   (st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val) with
             | true => _
             | false => RatQ.zero))
          RatQ.zero
        rw [hkact]
        cases (st.active j && decide (j.val ≠ i.val)) <;> exact RatQ.eqv_refl RatQ.zero
      exact RatQ.eqv_trans hcon (sumFinRatQ_zero_eqv N)
    exact ratq_le_of_eqv_left (RatQ.eqv_symm hz) (by decide)
  | true =>
    have hk_active : st.active k = true := CertComb.bool_and_left hkact
    have hki_ne : k.val ≠ i.val := of_decide_eq_true (CertComb.bool_and_right hkact)
    cases hlt : RatQ.bltRat (RatQ.mul (st.G k i) (st.G i k)) RatQ.one with
    | false =>
      have hz : RatQ.eqv (eventProb (fun j => st'.G k j) st'.active) RatQ.zero := by
        have hcon : RatQ.eqv (eventProb (fun j => st'.G k j) st'.active)
                             (sumFinRatQ (fun _ : Fin N => RatQ.zero)) := by
          apply sumFinRatQ_congr_eqv
          intro j
          show RatQ.eqv
            (eventWeight (st.active j && decide (j.val ≠ i.val))
              (match (st.active k && decide (k.val ≠ i.val)) &&
                     (st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val) with
               | true => divOneSubProd (RatQ.add (st.G k j) (RatQ.mul (st.G k i) (st.G i j))) (st.G k i) (st.G i k)
               | false => RatQ.zero))
            RatQ.zero
          rw [divOneSubProd_eq_zero_of_false hlt, hkact]
          cases (st.active j && decide (j.val ≠ i.val)) <;> cases decide (k.val ≠ j.val) <;>
          exact RatQ.eqv_refl RatQ.zero
        exact RatQ.eqv_trans hcon (sumFinRatQ_zero_eqv N)
      exact ratq_le_of_eqv_left (RatQ.eqv_symm hz) (by decide)
    | true =>
      let prod := RatQ.mul (st.G k i) (st.G i k)
      let denom := RatQ.sub RatQ.one prod
      have hdenom_pos : RatQ.lt RatQ.zero denom :=
        ratq_sub_pos_of_lt ((RatQ.bltRat_iff _ _).mp hlt)
      -- Multiply the row sum by `denom > 0`, show `denom * rowSum ≤ denom`, then cancel `denom > 0`!
      have hterm_mul : ∀ j : Fin N,
          RatQ.eqv
            (RatQ.mul denom (eventWeight (st'.active j) (st'.G k j)))
            (RatQ.add
              (eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G k j))
              (RatQ.mul (st.G k i) (eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G i j)))) := by
        intro j
        show RatQ.eqv
          (RatQ.mul denom
            (eventWeight (st.active j && decide (j.val ≠ i.val))
              (match (st.active k && decide (k.val ≠ i.val)) &&
                     (st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val) with
               | true => divOneSubProd (RatQ.add (st.G k j) (RatQ.mul (st.G k i) (st.G i j))) (st.G k i) (st.G i k)
               | false => RatQ.zero)))
          (RatQ.add
            (eventWeight ((st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val)) (st.G k j))
            (RatQ.mul (st.G k i)
              (eventWeight ((st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val)) (st.G i j))))
        rw [hkact]
        cases (st.active j && decide (j.val ≠ i.val)) <;> cases decide (k.val ≠ j.val)
        · exact RatQ.eqv_trans (ratq_mul_zero_eqv denom)
            (RatQ.eqv_symm (RatQ.eqv_trans (ratq_eqv_add_right (ratq_mul_zero_eqv (st.G k i))) (ratq_add_zero_eqv RatQ.zero)))
        · exact RatQ.eqv_trans (ratq_mul_zero_eqv denom)
            (RatQ.eqv_symm (RatQ.eqv_trans (ratq_eqv_add_right (ratq_mul_zero_eqv (st.G k i))) (ratq_add_zero_eqv RatQ.zero)))
        · exact RatQ.eqv_trans (ratq_mul_zero_eqv denom)
            (RatQ.eqv_symm (RatQ.eqv_trans (ratq_eqv_add_right (ratq_mul_zero_eqv (st.G k i))) (ratq_add_zero_eqv RatQ.zero)))
        · unfold divOneSubProd
          have hsub : RatQ.eqv
              (RatQ.mul denom (match h : RatQ.bltRat (RatQ.mul (st.G k i) (st.G i k)) RatQ.one with
                | true => RatQ.divPos (RatQ.add (st.G k j) (RatQ.mul (st.G k i) (st.G i j)))
                            (RatQ.sub RatQ.one (RatQ.mul (st.G k i) (st.G i k)))
                            (ratq_sub_pos_of_lt ((RatQ.bltRat_iff _ _).mp h))
                | false => RatQ.zero))
              (RatQ.add (st.G k j) (RatQ.mul (st.G k i) (st.G i j))) := by
            split
            · exact RatQ.eqv_trans (RatQ.mul_comm_eqv denom _)
                (ratq_divPos_mul_cancel_eqv (RatQ.add (st.G k j) (RatQ.mul (st.G k i) (st.G i j))) denom _)
            · rename_i hfalse
              rw [hlt] at hfalse
              exact False.elim (Bool.noConfusion hfalse)
          exact hsub
      have hsum_mul : RatQ.eqv
          (RatQ.mul denom (eventProb (fun j => st'.G k j) st'.active))
          (RatQ.add
            (sumFinRatQ (fun j => eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G k j)))
            (RatQ.mul (st.G k i)
              (sumFinRatQ (fun j => eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G i j))))) :=
        RatQ.eqv_trans (RatQ.eqv_symm (sumFinRatQ_scale_left_eqv denom _))
          (RatQ.eqv_trans (sumFinRatQ_congr_eqv hterm_mul)
            (RatQ.eqv_trans (sumFinRatQ_add_eqv _ _)
              (ratq_eqv_add_right (sumFinRatQ_scale_left_eqv (st.G k i) _))))
      -- Bound 1: `∑_{j ∈ active' \ {k}} G k j ≤ 1 - G k i`
      have hsplit_k := sumFinRatQ_split_eqv (fun j => eventWeight (st.active j) (st.G k j)) i
      have hki_w : eventWeight (st.active i) (st.G k i) = st.G k i := by rw [hi]; rfl
      rw [hki_w] at hsplit_k
      have hbound_k_aux : RatQ.le
          (sumFinRatQ (fun j => eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G k j)))
          (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G k j)))) := by
        apply sumFinRatQ_le_sum
        intro j
        show RatQ.le (eventWeight ((st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val)) (st.G k j))
                     (eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G k j)))
        cases st.active j <;> cases decide (j.val ≠ i.val) <;> cases decide (k.val ≠ j.val)
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl RatQ.zero
        · exact hinv.2.2.1 k j
        · exact RatQ.le_refl (st.G k j)
      have hbound_k : RatQ.le
          (sumFinRatQ (fun j => eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G k j)))
          (RatQ.sub RatQ.one (st.G k i)) := by
        have h1 : RatQ.le
            (RatQ.add (st.G k i)
              (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G k j)))))
            RatQ.one :=
          ratq_le_of_eqv_left hsplit_k (hinv.2.2.2.2 k)
        have h2 : RatQ.le
            (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ i.val)) (eventWeight (st.active j) (st.G k j))))
            (RatQ.sub RatQ.one (st.G k i)) :=
          ratq_le_sub_of_add_le (ratq_le_of_eqv_left (RatQ.add_comm_eqv _ _) h1)
        exact RatQ.le_trans hbound_k_aux h2
      -- Bound 2: `∑_{j ∈ active' \ {k}} G i j ≤ 1 - G i k`
      have hsplit_i := sumFinRatQ_split_eqv (fun j => eventWeight (st.active j) (st.G i j)) k
      have hik_w : eventWeight (st.active k) (st.G i k) = st.G i k := by rw [hk_active]; rfl
      rw [hik_w] at hsplit_i
      have hbound_i_aux : RatQ.le
          (sumFinRatQ (fun j => eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G i j)))
          (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ k.val)) (eventWeight (st.active j) (st.G i j)))) := by
        apply sumFinRatQ_le_sum
        intro j
        show RatQ.le (eventWeight ((st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val)) (st.G i j))
                     (eventWeight (decide (j.val ≠ k.val)) (eventWeight (st.active j) (st.G i j)))
        have hsymm_ne : decide (k.val ≠ j.val) = decide (j.val ≠ k.val) := by
          cases hkj : decide (k.val ≠ j.val) with
          | true => exact (decide_eq_true (Ne.symm (of_decide_eq_true hkj))).symm
          | false =>
            have hnot : ¬ (k.val ≠ j.val) := of_decide_eq_false hkj
            exact (decide_eq_false (fun hjk => hnot (Ne.symm hjk))).symm
        rw [hsymm_ne]
        cases st.active j <;> cases decide (j.val ≠ i.val) <;> cases decide (j.val ≠ k.val)
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl RatQ.zero
        · exact hinv.2.2.1 i j
        · exact RatQ.le_refl RatQ.zero
        · exact RatQ.le_refl (st.G i j)
      have hbound_i : RatQ.le
          (sumFinRatQ (fun j => eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G i j)))
          (RatQ.sub RatQ.one (st.G i k)) := by
        have h1 : RatQ.le
            (RatQ.add (st.G i k)
              (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ k.val)) (eventWeight (st.active j) (st.G i j)))))
            RatQ.one :=
          ratq_le_of_eqv_left hsplit_i (hinv.2.2.2.2 i)
        have h2 : RatQ.le
            (sumFinRatQ (fun j => eventWeight (decide (j.val ≠ k.val)) (eventWeight (st.active j) (st.G i j))))
            (RatQ.sub RatQ.one (st.G i k)) :=
          ratq_le_sub_of_add_le (ratq_le_of_eqv_left (RatQ.add_comm_eqv _ _) h1)
        exact RatQ.le_trans hbound_i_aux h2
      -- Combine: `(1 - G k i) + G k i * (1 - G i k) = 1 - G k i * G i k = denom`
      have hcomb_le : RatQ.le
          (RatQ.add
            (sumFinRatQ (fun j => eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G k j)))
            (RatQ.mul (st.G k i)
              (sumFinRatQ (fun j => eventWeight (st'.active j && decide (k.val ≠ j.val)) (st.G i j)))))
          (RatQ.add (RatQ.sub RatQ.one (st.G k i)) (RatQ.mul (st.G k i) (RatQ.sub RatQ.one (st.G i k)))) :=
        RatQ.add_le_add hbound_k (RatQ.mul_le_mul_of_nonneg_left hbound_i (hinv.2.2.1 k i))
      have halg : RatQ.eqv
          (RatQ.add (RatQ.sub RatQ.one (st.G k i)) (RatQ.mul (st.G k i) (RatQ.sub RatQ.one (st.G i k))))
          denom := by
        have e1 := ratq_left_distrib_sub_eqv (st.G k i) RatQ.one (st.G i k)
        have e2 := ratq_eqv_sub (ratq_mul_one_eqv (st.G k i)) (RatQ.eqv_refl prod)
        have e3 := ratq_eqv_add_right (a := RatQ.sub RatQ.one (st.G k i)) (RatQ.eqv_trans e1 e2)
        have e4 := RatQ.eqv_symm (ratq_add_assoc_eqv (RatQ.sub RatQ.one (st.G k i)) (st.G k i) (RatQ.neg prod))
        have e5 := ratq_eqv_add_left (c := RatQ.neg prod) (ratq_sub_add_cancel_eqv RatQ.one (st.G k i))
        exact RatQ.eqv_trans e3 (RatQ.eqv_trans e4 e5)
      have hmul_le_denom : RatQ.le
          (RatQ.mul (eventProb (fun j => st'.G k j) st'.active) denom)
          (RatQ.mul RatQ.one denom) :=
        ratq_le_of_eqv_left (RatQ.mul_comm_eqv denom _)
          (ratq_le_of_eqv_right (RatQ.eqv_symm (ratq_one_mul_eqv denom))
            (ratq_le_of_eqv_left (RatQ.eqv_symm hsum_mul) (ratq_le_of_eqv_right halg hcomb_le)))
      exact ratq_le_of_mul_pos_le hdenom_pos hmul_le_denom

/-- **Reachability Theorem (`LT07`, `alg:graphical_fwer` via `ConstellationCore.Protocol`):**
    Every reachable state of `sgtTransSys N delta` preserves full `SgtValidStateSpec`
    (non-negative budgets summing to `≤ delta`, non-negative zero-diagonal row-substochastic graph). -/
theorem sgt_inv_holds_all_reachable (N : Nat) (delta : RatQ) :
    ∀ st : SgtState N, Reachable (sgtTransSys N delta) st →
      SgtValidStateSpec st.active st.alpha st.G delta := by
  refine inv_holds_all_reachable (sgtTransSys N delta)
    (fun st => SgtValidStateSpec st.active st.alpha st.G delta) ⟨?_, ?_⟩
  · intro st hinit; exact hinit
  · intro st st' hinv ⟨i, hi, heq⟩
    rw [heq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j; exact sgt_step_alpha_nonneg st i j delta hinv
    · exact RatQ.le_trans (sgt_step_budget_conserved st i delta hinv hi) hinv.2.1
    · intro k j; exact sgt_step_graph_nonneg st i k j delta hinv
    · intro k; exact sgt_step_graph_diag_zero st i k
    · intro k; exact sgt_step_row_substochastic st i k delta hinv hi

/-- Monotone progress (`ConstellationCore.Protocol.EpochMono`): SGT rejected count never rolls back. -/
theorem sgt_rejected_count_mono (N : Nat) (delta : RatQ) :
    EpochMono (sgtTransSys N delta) sgtRejectedCount := by
  intro st st' ⟨i, _, heq⟩
  rw [heq]
  unfold sgtRejectedCount sgtStepState
  have hle_count : ∀ {k : Nat} (p q : Fin k → Bool),
      (∀ j, p j = true → q j = true) → countFin p ≤ countFin q := by
    intro k p q hpq
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      show countFin (fun j : Fin k => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
           boolBit (p ⟨k, Nat.lt_succ_self k⟩) ≤
           countFin (fun j : Fin k => q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
           boolBit (q ⟨k, Nat.lt_succ_self k⟩)
      have hbit : boolBit (p ⟨k, Nat.lt_succ_self k⟩) ≤ boolBit (q ⟨k, Nat.lt_succ_self k⟩) := by
        cases hp : p ⟨k, Nat.lt_succ_self k⟩ with
        | false => exact Nat.zero_le _
        | true => rw [hpq _ hp]; exact Nat.le_refl 1
      exact Nat.add_le_add (ih _ _ (fun j hj => hpq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj)) hbit
  apply hle_count
  intro j hnot
  show (!(st.active j && decide (j.val ≠ i.val))) = true
  cases hact : st.active j with
  | false => rfl
  | true => rw [hact] at hnot; exact False.elim (Bool.noConfusion hnot)

/-- **Proposition (`prop:sgt`, Bretz Closed-Testing FWER Control):**
    Given any reachable SGT intersection budget `alphaStar` on the true nulls (`∑_{j ∈ H0} alpha*_j ≤ delta`,
    certified by `sgt_inv_holds_all_reachable`) that dominates active null thresholds along the run,
    SGT controls FWER at level `delta` under arbitrary dependence. -/
theorem prop_sgt_fwer_of_closed_budget {m N : Nat}
    (w : Fin m → RatQ) (R : Fin N → RatQ) (p : Fin m → Fin N → RatQ)
    (rej : Fin m → Fin N → Bool) (alphaStar : Fin N → RatQ) (alpha delta : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i))
    (hstar_sum : RatQ.le (eventProb alphaStar (isNullHyp R alpha)) delta)
    (hvalid : ∀ j : Fin N, isNullHyp R alpha j = true →
      ValidPValueSpec w (fun ω => p ω j) (alphaStar j))
    (hclosed : ∀ ω : Fin m, falseDiscoveryEv R alpha rej ω = true →
      ∃ j : Fin N, isNullHyp R alpha j = true ∧ RatQ.bleRat (p ω j) (alphaStar j) = true) :
    FwerControlSpec w (falseDiscoveryEv R alpha rej) delta := by
  let evs : Fin N → Fin m → Bool := fun j ω => isNullHyp R alpha j && RatQ.bleRat (p ω j) (alphaStar j)
  have hmono : RatQ.le
      (eventProb w (falseDiscoveryEv R alpha rej))
      (eventProb w (fun ω => anyFin (fun j => evs j ω))) := by
    apply eventProb_mono hw
    intro ω hfd
    match hclosed ω hfd with
    | ⟨j, hnull, hpj⟩ =>
      apply (anyFin_eq_true_iff _).mpr
      refine ⟨j, ?_⟩
      show (isNullHyp R alpha j && RatQ.bleRat (p ω j) (alphaStar j)) = true
      rw [hnull, hpj]; rfl
  have hub := eventProb_anyFin_le_sum hw evs
  have hper : ∀ j : Fin N,
      RatQ.le (eventProb w (evs j)) (eventWeight (isNullHyp R alpha j) (alphaStar j)) := by
    intro j
    cases hnull : isNullHyp R alpha j with
    | false =>
      have hz : RatQ.eqv (eventProb w (evs j)) RatQ.zero := by
        have hcon : RatQ.eqv (eventProb w (evs j)) (sumFinRatQ (fun _ : Fin m => RatQ.zero)) :=
          sumFinRatQ_congr_eqv (fun ω => by
            show RatQ.eqv (eventWeight (isNullHyp R alpha j && RatQ.bleRat (p ω j) (alphaStar j)) (w ω)) RatQ.zero
            rw [hnull]; exact RatQ.eqv_refl _)
        exact RatQ.eqv_trans hcon (sumFinRatQ_zero_eqv m)
      exact ratq_le_of_eqv_left (RatQ.eqv_symm hz) (RatQ.le_refl RatQ.zero)
    | true =>
      have hcon : RatQ.eqv (eventProb w (evs j)) (eventProb w (fun ω => RatQ.bleRat (p ω j) (alphaStar j))) :=
        eventProb_congr_eqv (fun ω => by
          show (isNullHyp R alpha j && RatQ.bleRat (p ω j) (alphaStar j)) = RatQ.bleRat (p ω j) (alphaStar j)
          rw [hnull]; rfl)
      exact ratq_le_of_eqv_left (RatQ.eqv_symm hcon) (hvalid j hnull)
  exact RatQ.le_trans hmono (RatQ.le_trans hub (RatQ.le_trans (sumFinRatQ_le_sum hper) hstar_sum))

/-! ### 2. Canonical Specializations: Bonferroni & Wiens Fallback are Valid SGT Initial States -/

theorem bonferroni_is_valid_sgt (N : Nat) (delta : RatQ) (hdelta : RatQ.le RatQ.zero delta) :
    SgtValidStateSpec (sgtInitBonferroni N delta).active
      (sgtInitBonferroni N delta).alpha (sgtInitBonferroni N delta).G delta := by
  let thr := RatQ.divPos delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ratq_divPos_nonneg hdelta (ofNat_succ_pos N)
  · have hconst : RatQ.eqv (sumFinRatQ (fun _ : Fin (N + 1) => thr)) delta :=
      RatQ.eqv_trans (sumFinRatQ_const_eqv (N + 1) thr)
        (RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.ofNat (N + 1)) thr)
          (ratq_divPos_mul_cancel_eqv delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N)))
    exact RatQ.le_of_eqv hconst
  · intro _ _; exact RatQ.le_refl RatQ.zero
  · intro _; exact RatQ.eqv_refl RatQ.zero
  · intro _
    exact ratq_le_of_eqv_left (RatQ.eqv_symm (sumFinRatQ_zero_eqv (N + 1))) (by decide)

theorem fallback_is_valid_sgt (N : Nat) (delta : RatQ) (hdelta : RatQ.le RatQ.zero delta) :
    SgtValidStateSpec (sgtInitFallback N delta).active
      (sgtInitFallback N delta).alpha (sgtInitFallback N delta).G delta := by
  let thr := RatQ.divPos delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ratq_divPos_nonneg hdelta (ofNat_succ_pos N)
  · have hconst : RatQ.eqv (sumFinRatQ (fun _ : Fin (N + 1) => thr)) delta :=
      RatQ.eqv_trans (sumFinRatQ_const_eqv (N + 1) thr)
        (RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.ofNat (N + 1)) thr)
          (ratq_divPos_mul_cancel_eqv delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N)))
    exact RatQ.le_of_eqv hconst
  · intro k j
    show RatQ.le RatQ.zero (match decide (j.val = k.val + 1) with | true => RatQ.one | false => RatQ.zero)
    cases decide (j.val = k.val + 1)
    · exact RatQ.le_refl RatQ.zero
    · decide
  · intro k
    show RatQ.eqv (match decide (k.val = k.val + 1) with | true => RatQ.one | false => RatQ.zero) RatQ.zero
    have hne : decide (k.val = k.val + 1) = false := decide_eq_false (Nat.ne_of_lt (Nat.lt_succ_self k.val))
    rw [hne]; exact RatQ.eqv_refl RatQ.zero
  · intro k
    -- At most one index `j` has `j.val = k.val + 1`, so row sum ≤ 1!
    have hsum_ind : ∀ (m c : Nat),
        RatQ.le (sumFinRatQ (fun j : Fin m =>
          match decide (j.val = c) with | true => RatQ.one | false => RatQ.zero))
          (match decide (c < m) with | true => RatQ.one | false => RatQ.zero) := by
      intro m c
      induction m with
      | zero =>
        exact RatQ.le_refl RatQ.zero
      | succ m ih =>
        show RatQ.le
          (RatQ.add (sumFinRatQ (fun j : Fin m =>
            match decide (j.val = c) with | true => RatQ.one | false => RatQ.zero))
            (match decide (m = c) with | true => RatQ.one | false => RatQ.zero))
          (match decide (c < m + 1) with | true => RatQ.one | false => RatQ.zero)
        cases Nat.lt_or_ge c m with
        | inl hlt =>
          have h1 : decide (c < m) = true := decide_eq_true hlt
          have h2 : decide (c < m + 1) = true := decide_eq_true (Nat.lt_succ_of_lt hlt)
          have h3 : decide (m = c) = false := decide_eq_false (Nat.ne_of_gt hlt)
          rw [h1] at ih
          rw [h2, h3]
          exact ratq_le_of_eqv_left (RatQ.eqv_symm (ratq_add_zero_eqv _)) ih
        | inr hge =>
          have h1 : decide (c < m) = false := decide_eq_false (Nat.not_lt_of_ge hge)
          rw [h1] at ih
          cases Nat.lt_or_eq_of_le hge with
          | inl hgt =>
            have h2 : decide (c < m + 1) = false := decide_eq_false (Nat.not_lt_of_ge hgt)
            have h3 : decide (m = c) = false := decide_eq_false (Nat.ne_of_lt hgt)
            rw [h2, h3]
            exact ratq_le_of_eqv_left (RatQ.eqv_symm (ratq_add_zero_eqv _)) ih
          | inr heq =>
            have h2 : decide (c < m + 1) = true := decide_eq_true (by rw [← heq]; exact Nat.lt_succ_self m)
            have h3 : decide (m = c) = true := decide_eq_true heq
            rw [h2, h3]
            exact ratq_le_of_eqv_right (ratq_zero_add_eqv RatQ.one) (RatQ.add_le_add ih (RatQ.le_refl RatQ.one))
    have h1 := hsum_ind (N + 1) (k.val + 1)
    cases hlt : decide (k.val + 1 < N + 1) with
    | true => rw [hlt] at h1; exact h1
    | false => rw [hlt] at h1; exact RatQ.le_trans h1 (by decide)

/-! ### 3. 2D Hamming SGT Interior Row-Stochasticity & Universal Balanced Inflow (`LT08`) -/

/-- Exact interior row-stochasticity of the Hamming SGT graph: `W_{(i,j)->(i,j+1)} + W_{(i,j)->(i+1,j)} = 1`
    for all `i ≥ 1, j ≥ 1, i + j ≤ N`. -/
theorem hamming_interior_row_sum_eq_one (N i j : Nat)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hsum : i + j ≤ N) :
    RatQ.eqv (RatQ.add (hammingWeightRight N i j) (hammingWeightUp N i j)) RatQ.one := by
  cases hs : i + j with
  | zero =>
    have h2 : 2 ≤ i + j := Nat.add_le_add hi hj
    rw [hs] at h2
    exact False.elim (Nat.not_lt_zero 1 h2)
  | succ s =>
    unfold hammingWeightRight hammingWeightUp
    rw [hs]
    have hle : decide (s + 1 ≤ N) = true := decide_eq_true (by rw [← hs]; exact hsum)
    simp only [hle]
    show (((j : Int) * ((s + 1 : Nat) : Int) + (i : Int) * ((s + 1 : Nat) : Int)) * 1) =
         (1 : Int) * (((s + 1) * (s + 1) : Nat) : Int)
    rw [Int.mul_one, Int.one_mul, ← Int.add_mul, Int.natCast_mul]
    have hji : (j : Int) + (i : Int) = ((s + 1 : Nat) : Int) := by
      rw [← Int.natCast_add, Nat.add_comm j i, hs]
    rw [hji]

private theorem hamming_weight_right_interior (N i j : Nat)
    (hpos : 0 < i + j) (hle : i + j ≤ N) :
    RatQ.eqv (RatQ.mul (hammingWeightRight N i j) (RatQ.ofNat (i + j))) (RatQ.ofNat j) := by
  cases hs : i + j with
  | zero => rw [hs] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
  | succ s =>
    unfold hammingWeightRight
    rw [hs]
    have hd : decide (s + 1 ≤ N) = true := decide_eq_true (by rw [← hs]; exact hle)
    simp only [hd]
    show ((j : Int) * ((s + 1 : Nat) : Int)) * 1 = (j : Int) * (((s + 1) * 1 : Nat) : Int)
    rw [Nat.mul_one, Int.mul_one]

private theorem hamming_weight_up_interior (N i j : Nat)
    (hpos : 0 < i + j) (hle : i + j ≤ N) :
    RatQ.eqv (RatQ.mul (hammingWeightUp N i j) (RatQ.ofNat (i + j))) (RatQ.ofNat i) := by
  cases hs : i + j with
  | zero => rw [hs] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
  | succ s =>
    unfold hammingWeightUp
    rw [hs]
    have hd : decide (s + 1 ≤ N) = true := decide_eq_true (by rw [← hs]; exact hle)
    simp only [hd]
    show ((i : Int) * ((s + 1 : Nat) : Int)) * 1 = (i : Int) * (((s + 1) * 1 : Nat) : Int)
    rw [Nat.mul_one, Int.mul_one]

/-- **Universal Balanced Inflow Theorem (`LT08`, `def:balanced_inflow`):**
    For EVERY grid dimension `N ≥ 2` and EVERY lower-right triangle node `(i, j)` with
    `1 ≤ i`, `1 ≤ j`, `i + j ≤ N + 1`, the Hamming SGT inflow satisfies
    `(i + j - 1) · hammingInflow(N, i, j) = 1` identically (discharges Tier-1 `BalancedInflowSpec`). -/
theorem hamming_balanced_inflow_universal (N : Nat) :
    BalancedInflowSpec (hammingInflow N) N := by
  intro i
  induction i with
  | zero =>
    intro j hi _ _; exact False.elim (Nat.not_lt_zero 0 hi)
  | succ i' ih_i =>
    intro j
    induction j with
    | zero =>
      intro _ hj _; exact False.elim (Nat.not_lt_zero 0 hj)
    | succ j' ih_j =>
      intro _ _ hbound
      cases i' with
      | zero =>
        cases j' with
        | zero =>
          -- `(1, 1)`: `inflow(1, 1) * 1 = 1`
          have h11 : hammingInflow N 1 1 = RatQ.one := rfl
          have h01 : (0 + 1 : Nat) = 1 := rfl
          have hsub : 1 + 1 - 1 = 1 := rfl
          rw [h01, h11, hsub]
          exact ratq_mul_one_eqv RatQ.one
        | succ j'' =>
          -- `(1, j'' + 2)`: `inflow(1, j''+1) * W_{(1, j''+1) -> (1, j''+2)} * (j'' + 2) = 1`
          have hsub_bound : 1 + (j'' + 1) ≤ N := Nat.le_of_succ_le_succ hbound
          have hih := ih_j (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le j''))
                        (Nat.le_trans hsub_bound (Nat.le_succ N))
          have hpos1 : 0 < 1 + (j'' + 1) := Nat.add_pos_left Nat.zero_lt_one (j'' + 1)
          have hw := hamming_weight_right_interior N 1 (j'' + 1) hpos1 hsub_bound
          have h1sum : 1 + (j'' + 1) = j'' + 2 := by rw [Nat.add_comm 1 (j'' + 1)]
          have h2sum : 1 + (j'' + 2) - 1 = j'' + 2 := by rw [Nat.add_comm 1 (j'' + 2)]; rfl
          have h1prev : 1 + (j'' + 1) - 1 = j'' + 1 := by rw [Nat.add_comm 1 (j'' + 1)]; rfl
          rw [h1prev] at hih
          rw [h1sum] at hw
          have h01 : (0 + 1 : Nat) = 1 := rfl
          have hj2 : (j'' + 1 + 1 : Nat) = j'' + 2 := rfl
          rw [h01, hj2, h2sum]
          have hrec : hammingInflow N 1 (j'' + 2) =
              RatQ.mul (hammingInflow N 1 (j'' + 1)) (hammingWeightRight N 1 (j'' + 1)) := rfl
          rw [hrec]
          exact RatQ.eqv_trans (ratq_mul_assoc_eqv _ _ _)
            (RatQ.eqv_trans (ratq_eqv_mul_right hw) hih)
      | succ i'' =>
        cases j' with
        | zero =>
          -- `(i'' + 2, 1)`: symmetric boundary case
          have hsub_bound : (i'' + 1) + 1 ≤ N := Nat.le_of_succ_le_succ hbound
          have hih := ih_i 1 (Nat.succ_le_succ (Nat.zero_le i'')) (Nat.le_refl 1)
                        (Nat.le_trans hsub_bound (Nat.le_succ N))
          have hw := hamming_weight_up_interior N (i'' + 1) 1
            (Nat.zero_lt_succ (i'' + 1)) hsub_bound
          have h2sum : (i'' + 2) + 1 - 1 = i'' + 2 := rfl
          have h1prev : (i'' + 1) + 1 - 1 = i'' + 1 := rfl
          rw [h1prev] at hih
          have h01 : (0 + 1 : Nat) = 1 := rfl
          have hi2 : (i'' + 1 + 1 : Nat) = i'' + 2 := rfl
          rw [h01, hi2, h2sum]
          have hrec : hammingInflow N (i'' + 2) 1 =
              RatQ.mul (hammingInflow N (i'' + 1) 1) (hammingWeightUp N (i'' + 1) 1) := rfl
          rw [hrec]
          exact RatQ.eqv_trans (ratq_mul_assoc_eqv _ _ _)
            (RatQ.eqv_trans (ratq_eqv_mul_right hw) hih)
        | succ j'' =>
          -- Interior node `(i'' + 2, j'' + 2)`: `L - 1 = i'' + j'' + 3`, `L - 2 = i'' + j'' + 2`
          let L1 := (i'' + 2) + (j'' + 2) - 1
          let L2 := (i'' + 1) + (j'' + 2) - 1
          have hL1_eq1 : (i'' + 1) + (j'' + 2) = L1 := by
            show (i'' + 1) + (j'' + 2) = (i'' + 2) + (j'' + 2) - 1
            rw [Nat.succ_add (i'' + 1) (j'' + 2)]; rfl
          have hL1_eq2 : (i'' + 2) + (j'' + 1) = L1 := by
            show (i'' + 2) + (j'' + 1) = (i'' + 2) + (j'' + 2) - 1
            rw [Nat.add_succ (i'' + 2) (j'' + 1)]; rfl
          have hL2_eq2 : (i'' + 2) + (j'' + 1) - 1 = L2 := by
            show (i'' + 2) + (j'' + 1) - 1 = (i'' + 1) + (j'' + 2) - 1
            rw [hL1_eq2, hL1_eq1]
          have hL1_le_N : L1 ≤ N := by
            have hsucc : L1 + 1 = (i'' + 2) + (j'' + 2) := by
              rw [← hL1_eq1, Nat.succ_add (i'' + 1) (j'' + 2)]
            have hle_succ : L1 + 1 ≤ N + 1 := by rw [hsucc]; exact hbound
            exact Nat.le_of_succ_le_succ hle_succ
          have hL1_pos : 0 < L1 := by
            rw [← hL1_eq1]; exact Nat.add_pos_left (Nat.zero_lt_succ i'') (j'' + 2)
          have hL2_pos : 0 < L2 := by
            show 0 < (i'' + 1) + (j'' + 2) - 1
            rw [Nat.add_succ (i'' + 1) (j'' + 1)]
            exact Nat.add_pos_left (Nat.zero_lt_succ i'') (j'' + 1)
          have hih_up := ih_i (j'' + 2) (Nat.succ_le_succ (Nat.zero_le i''))
            (Nat.succ_le_succ (Nat.zero_le (j'' + 1)))
            (Nat.le_trans (by rw [hL1_eq1]; exact hL1_le_N) (Nat.le_succ N))
          have hih_rt := ih_j (Nat.succ_le_succ (Nat.zero_le (i'' + 1)))
            (Nat.succ_le_succ (Nat.zero_le j''))
            (Nat.le_trans (by rw [hL1_eq2]; exact hL1_le_N) (Nat.le_succ N))
          rw [hL2_eq2] at hih_rt
          have hw_up := hamming_weight_up_interior N (i'' + 1) (j'' + 2)
            (by rw [hL1_eq1]; exact hL1_pos) (by rw [hL1_eq1]; exact hL1_le_N)
          have hw_rt := hamming_weight_right_interior N (i'' + 2) (j'' + 1)
            (by rw [hL1_eq2]; exact hL1_pos) (by rw [hL1_eq2]; exact hL1_le_N)
          rw [hL1_eq1] at hw_up
          rw [hL1_eq2] at hw_rt
          have hL2_rat_pos : RatQ.lt RatQ.zero (RatQ.ofNat L2) := by
            show (0 : Int) * 1 < (L2 : Int) * 1
            rw [Int.zero_mul, Int.mul_one]
            exact Int.ofNat_lt.mpr hL2_pos
          have hprod : RatQ.eqv
              (RatQ.mul (RatQ.mul (hammingInflow N (i'' + 2) (j'' + 2)) (RatQ.ofNat L1)) (RatQ.ofNat L2))
              (RatQ.mul RatQ.one (RatQ.ofNat L2)) := by
            have hrec : hammingInflow N (i'' + 2) (j'' + 2) =
                RatQ.add
                  (RatQ.mul (hammingInflow N (i'' + 1) (j'' + 2)) (hammingWeightUp N (i'' + 1) (j'' + 2)))
                  (RatQ.mul (hammingInflow N (i'' + 2) (j'' + 1)) (hammingWeightRight N (i'' + 2) (j'' + 1))) := rfl
            rw [hrec]
            have hterm1 : RatQ.eqv
                (RatQ.mul (RatQ.mul (RatQ.mul (hammingInflow N (i'' + 1) (j'' + 2))
                                              (hammingWeightUp N (i'' + 1) (j'' + 2)))
                                    (RatQ.ofNat L1))
                          (RatQ.ofNat L2))
                (RatQ.ofNat (i'' + 1)) := by
              have s1a : RatQ.eqv
                  (RatQ.mul (RatQ.mul (hammingInflow N (i'' + 1) (j'' + 2))
                                      (hammingWeightUp N (i'' + 1) (j'' + 2)))
                            (RatQ.ofNat L1))
                  (RatQ.mul (hammingInflow N (i'' + 1) (j'' + 2)) (RatQ.ofNat (i'' + 1))) :=
                RatQ.eqv_trans
                  (ratq_mul_assoc_eqv (hammingInflow N (i'' + 1) (j'' + 2))
                    (hammingWeightUp N (i'' + 1) (j'' + 2)) (RatQ.ofNat L1))
                  (ratq_eqv_mul_right (a := hammingInflow N (i'' + 1) (j'' + 2)) hw_up)
              have s1 := ratq_eqv_mul_left (c := RatQ.ofNat L2) s1a
              have s2 := ratq_mul_assoc_eqv (hammingInflow N (i'' + 1) (j'' + 2)) (RatQ.ofNat (i'' + 1)) (RatQ.ofNat L2)
              have s3 := ratq_eqv_mul_right (a := hammingInflow N (i'' + 1) (j'' + 2))
                           (RatQ.mul_comm_eqv (RatQ.ofNat (i'' + 1)) (RatQ.ofNat L2))
              have s4 := RatQ.eqv_symm (ratq_mul_assoc_eqv (hammingInflow N (i'' + 1) (j'' + 2)) (RatQ.ofNat L2) (RatQ.ofNat (i'' + 1)))
              have s5 := RatQ.eqv_trans (ratq_eqv_mul_left (c := RatQ.ofNat (i'' + 1)) hih_up)
                           (ratq_one_mul_eqv (RatQ.ofNat (i'' + 1)))
              exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4 s5)))
            have hterm2 : RatQ.eqv
                (RatQ.mul (RatQ.mul (RatQ.mul (hammingInflow N (i'' + 2) (j'' + 1))
                                              (hammingWeightRight N (i'' + 2) (j'' + 1)))
                                    (RatQ.ofNat L1))
                          (RatQ.ofNat L2))
                (RatQ.ofNat (j'' + 1)) := by
              have s1a : RatQ.eqv
                  (RatQ.mul (RatQ.mul (hammingInflow N (i'' + 2) (j'' + 1))
                                      (hammingWeightRight N (i'' + 2) (j'' + 1)))
                            (RatQ.ofNat L1))
                  (RatQ.mul (hammingInflow N (i'' + 2) (j'' + 1)) (RatQ.ofNat (j'' + 1))) :=
                RatQ.eqv_trans
                  (ratq_mul_assoc_eqv (hammingInflow N (i'' + 2) (j'' + 1))
                    (hammingWeightRight N (i'' + 2) (j'' + 1)) (RatQ.ofNat L1))
                  (ratq_eqv_mul_right (a := hammingInflow N (i'' + 2) (j'' + 1)) hw_rt)
              have s1 := ratq_eqv_mul_left (c := RatQ.ofNat L2) s1a
              have s2 := ratq_mul_assoc_eqv (hammingInflow N (i'' + 2) (j'' + 1)) (RatQ.ofNat (j'' + 1)) (RatQ.ofNat L2)
              have s3 := ratq_eqv_mul_right (a := hammingInflow N (i'' + 2) (j'' + 1))
                           (RatQ.mul_comm_eqv (RatQ.ofNat (j'' + 1)) (RatQ.ofNat L2))
              have s4 := RatQ.eqv_symm (ratq_mul_assoc_eqv (hammingInflow N (i'' + 2) (j'' + 1)) (RatQ.ofNat L2) (RatQ.ofNat (j'' + 1)))
              have s5 := RatQ.eqv_trans (ratq_eqv_mul_left (c := RatQ.ofNat (j'' + 1)) hih_rt)
                           (ratq_one_mul_eqv (RatQ.ofNat (j'' + 1)))
              exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4 s5)))
            have hdist1 := ratq_right_distrib_eqv
              (RatQ.mul (hammingInflow N (i'' + 1) (j'' + 2)) (hammingWeightUp N (i'' + 1) (j'' + 2)))
              (RatQ.mul (hammingInflow N (i'' + 2) (j'' + 1)) (hammingWeightRight N (i'' + 2) (j'' + 1)))
              (RatQ.ofNat L1)
            have hdist2 := RatQ.eqv_trans (ratq_eqv_mul_left (c := RatQ.ofNat L2) hdist1)
                             (ratq_right_distrib_eqv _ _ (RatQ.ofNat L2))
            have hadd_nat : RatQ.eqv (RatQ.add (RatQ.ofNat (i'' + 1)) (RatQ.ofNat (j'' + 1))) (RatQ.ofNat L2) := by
              have hnat_eq : (i'' + 1) + (j'' + 1) = L2 := by
                show (i'' + 1) + (j'' + 1) = (i'' + 1) + (j'' + 2) - 1
                rw [Nat.add_succ (i'' + 1) (j'' + 1)]; rfl
              show (((i'' + 1 : Nat) : Int) * 1 + ((j'' + 1 : Nat) : Int) * 1) * 1 =
                   (L2 : Int) * ((1 * 1 : Nat) : Int)
              have h11 : ((1 * 1 : Nat) : Int) = (1 : Int) := rfl
              rw [h11, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, ← Int.natCast_add, hnat_eq]
            exact RatQ.eqv_trans hdist2
              (RatQ.eqv_trans (ratq_eqv_add hterm1 hterm2)
                (RatQ.eqv_trans hadd_nat (RatQ.eqv_symm (ratq_one_mul_eqv (RatQ.ofNat L2)))))
          exact ratq_eqv_of_mul_pos_eqv hL2_rat_pos hprod

end LttRiskCert.Proofs.GraphicalTesting
