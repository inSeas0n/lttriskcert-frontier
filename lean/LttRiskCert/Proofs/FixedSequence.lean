/-
  LttRiskCert.Proofs.FixedSequence — Pillar 3 Certified Proofs (`LT05`, `LT06`):
  - `prop_bonferroni_fwer` (`prop:bonferroni`, arbitrary dependence FWER ≤ delta)
  - `prop_fixed_sequence_single_fwer` (`algo:bf_search`, `|J| = 1`, exact first-null inclusion)
  - `prop_fixed_sequence_J1_exact_eq` (`prop:fixed_sequence_J=1`, exact equality when prior non-nulls reject)
  - `prop_multistart_fixed_sequence_fwer` (`prop:bf_search`, arbitrary `|J| = K + 1` independent of grid `N`)
  - `prop_split_fixed_sequence_fwer` (Appendix Split Fixed Sequence Testing)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core
import LttRiskCert.Spec.LttMaster
import LttRiskCert.Spec.FixedSequence

namespace LttRiskCert.Proofs.FixedSequence

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open LttRiskCert
open LttRiskCert.Spec

/-- **Proposition (`prop:bonferroni`, `LT05`):**
    `A^{Bf}(p) = {j : p_j ≤ delta / (N + 1)}` controls FWER at level `delta` under arbitrary
    dependence among p-values (`0` independence assumption). -/
theorem prop_bonferroni_fwer {m N : Nat}
    (w : Fin m → RatQ) (R : Fin (N + 1) → RatQ) (p : Fin m → Fin (N + 1) → RatQ)
    (alpha delta : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i))
    (hdelta : RatQ.le RatQ.zero delta)
    (hvalid : ∀ j : Fin (N + 1), isNullHyp R alpha j = true →
      ValidPValueSpec w (fun ω => p ω j) (RatQ.divPos delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N))) :
    FwerControlSpec w (falseDiscoveryEv R alpha (bonferroniRej p delta)) delta := by
  let thr := RatQ.divPos delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N)
  have hthr_nn : RatQ.le RatQ.zero thr := ratq_divPos_nonneg hdelta (ofNat_succ_pos N)
  unfold FwerControlSpec falseDiscoveryEv bonferroniRej
  have hub := eventProb_anyFin_le_sum hw (fun j ω => RatQ.bleRat (p ω j) thr && isNullHyp R alpha j)
  have hterm : ∀ j : Fin (N + 1),
      RatQ.le (eventProb w (fun ω => RatQ.bleRat (p ω j) thr && isNullHyp R alpha j)) thr := by
    intro j
    cases hnull : isNullHyp R alpha j with
    | false =>
      have hz : RatQ.eqv (eventProb w (fun ω => RatQ.bleRat (p ω j) thr && false)) RatQ.zero := by
        have hcon : RatQ.eqv (eventProb w (fun ω => RatQ.bleRat (p ω j) thr && false))
                             (sumFinRatQ (fun _ : Fin m => RatQ.zero)) :=
          sumFinRatQ_congr_eqv (fun ω => by
            show RatQ.eqv (eventWeight (RatQ.bleRat (p ω j) thr && false) (w ω)) RatQ.zero
            cases RatQ.bleRat (p ω j) thr <;> exact RatQ.eqv_refl _)
        exact RatQ.eqv_trans hcon (sumFinRatQ_zero_eqv m)
      exact ratq_le_of_eqv_left (RatQ.eqv_symm hz) hthr_nn
    | true =>
      have hcon : RatQ.eqv (eventProb w (fun ω => RatQ.bleRat (p ω j) thr && true))
                           (eventProb w (fun ω => RatQ.bleRat (p ω j) thr)) :=
        eventProb_congr_eqv (fun ω => by cases RatQ.bleRat (p ω j) thr <;> rfl)
      exact ratq_le_of_eqv_left (RatQ.eqv_symm hcon) (hvalid j hnull)
  have hsum_le : RatQ.le
      (sumFinRatQ (fun j : Fin (N + 1) => eventProb w (fun ω => RatQ.bleRat (p ω j) thr && isNullHyp R alpha j)))
      (sumFinRatQ (fun _ : Fin (N + 1) => thr)) :=
    sumFinRatQ_le_sum hterm
  have hconst : RatQ.eqv (sumFinRatQ (fun _ : Fin (N + 1) => thr)) delta :=
    RatQ.eqv_trans (sumFinRatQ_const_eqv (N + 1) thr)
      (RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.ofNat (N + 1)) thr)
        (ratq_divPos_mul_cancel_eqv delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N)))
  exact RatQ.le_trans hub (ratq_le_of_eqv_right hconst hsum_le)

/-! ### Exact First-Null Properties of `firstTrueFrom` (`algo:bf_search`) -/

private theorem firstTrueFromAux_none_sound {N : Nat} (pred : Fin N → Bool) (start : Nat)
    (k : Nat) (hk : k ≤ N)
    (hnone : firstTrueFromAux pred start k hk = none) :
    ∀ i : Fin N, start ≤ i.val → i.val < k → pred i = false := by
  induction k with
  | zero =>
    intro i _ hlt; exact False.elim (Nat.not_lt_zero i.val hlt)
  | succ k ih =>
    unfold firstTrueFromAux at hnone
    cases hprev : firstTrueFromAux pred start k (Nat.le_of_succ_le hk) with
    | some j =>
      rw [hprev] at hnone; cases hnone
    | none =>
      rw [hprev] at hnone
      cases hcond : (decide (start ≤ k) && pred ⟨k, hk⟩) with
      | true =>
        rw [hcond] at hnone; cases hnone
      | false =>
        intro i hsi hilt
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hilt) with
        | inl hlt => exact ih (Nat.le_of_succ_le hk) hprev i hsi hlt
        | inr heq =>
          have hfin : i = ⟨k, hk⟩ := Fin.ext heq
          have hsk : decide (start ≤ k) = true := decide_eq_true (by rw [← heq]; exact hsi)
          rw [hsk] at hcond
          rw [hfin]
          cases hp : pred ⟨k, hk⟩ with
          | false => rfl
          | true => rw [hp] at hcond; exact False.elim (Bool.noConfusion hcond)

private theorem firstTrueFromAux_some_sound {N : Nat} (pred : Fin N → Bool) (start : Nat)
    (k : Nat) (hk : k ≤ N) (j : Fin N)
    (hsome : firstTrueFromAux pred start k hk = some j) :
    start ≤ j.val ∧ pred j = true ∧ (∀ i : Fin N, start ≤ i.val → i.val < j.val → pred i = false) := by
  induction k with
  | zero =>
    unfold firstTrueFromAux at hsome; cases hsome
  | succ k ih =>
    unfold firstTrueFromAux at hsome
    cases hprev : firstTrueFromAux pred start k (Nat.le_of_succ_le hk) with
    | some j0 =>
      rw [hprev] at hsome
      have hj : j0 = j := Option.some.inj hsome
      rw [hj] at hprev
      exact ih (Nat.le_of_succ_le hk) hprev
    | none =>
      rw [hprev] at hsome
      cases hcond : (decide (start ≤ k) && pred ⟨k, hk⟩) with
      | false =>
        rw [hcond] at hsome; cases hsome
      | true =>
        rw [hcond] at hsome
        have hj : ⟨k, hk⟩ = j := Option.some.inj hsome
        have hsk : start ≤ k := of_decide_eq_true (CertComb.bool_and_left hcond)
        have hpk : pred ⟨k, hk⟩ = true := CertComb.bool_and_right hcond
        rw [← hj]
        exact ⟨hsk, hpk, firstTrueFromAux_none_sound pred start k (Nat.le_of_succ_le hk) hprev⟩

/-- Exact finite-sample first-null event inclusion for single-start Fixed Sequence testing:
    if `j*` is the first null `≥ start`, any false discovery in the chain forces `p j* ≤ thr`. -/
theorem fixedSeq_falseDiscovery_implies_firstNull {N : Nat}
    (R p : Fin N → RatQ) (alpha thr : RatQ) (start : Nat) (jStar : Fin N)
    (hstart : start ≤ jStar.val)
    (hmin : ∀ i : Fin N, start ≤ i.val → i.val < jStar.val → isNullHyp R alpha i = false)
    (j : Fin N)
    (hrej : fixedSeqChainRej p thr start j = true)
    (hnull : isNullHyp R alpha j = true) :
    RatQ.bleRat (p jStar) thr = true := by
  unfold fixedSeqChainRej at hrej
  have hsj : start ≤ j.val := of_decide_eq_true (CertComb.bool_and_left hrej)
  have hall := (allFin_eq_true_iff _).mp (CertComb.bool_and_right hrej)
  have hjle : jStar.val ≤ j.val := by
    cases Nat.le_total jStar.val j.val with
    | inl hle => exact hle
    | inr hge =>
      cases Nat.lt_or_eq_of_le hge with
      | inl hlt =>
        have hf := hmin j hsj hlt
        rw [hf] at hnull
        exact False.elim (Bool.noConfusion hnull)
      | inr heq => exact Nat.le_of_eq heq.symm
  have hcheck := hall jStar
  have h1 : decide (start ≤ jStar.val) = true := decide_eq_true hstart
  have h2 : decide (jStar.val ≤ j.val) = true := decide_eq_true hjle
  rw [h1, h2] at hcheck
  exact hcheck

/-- Single-start Fixed Sequence FWER bound (`algo:bf_search`, `|J| = 1`):
    controls FWER at level `thr` for arbitrary `start` and arbitrary dependence. -/
theorem prop_fixed_sequence_single_fwer {m N : Nat}
    (w : Fin m → RatQ) (R : Fin N → RatQ) (p : Fin m → Fin N → RatQ)
    (alpha thr : RatQ) (start : Nat)
    (hw : ∀ i, RatQ.le RatQ.zero (w i))
    (hthr : RatQ.le RatQ.zero thr)
    (hvalid : ∀ j : Fin N, isNullHyp R alpha j = true →
      ValidPValueSpec w (fun ω => p ω j) thr) :
    FwerControlSpec w (falseDiscoveryEv R alpha (fun ω j => fixedSeqChainRej (p ω) thr start j)) thr := by
  unfold FwerControlSpec
  cases hfirst : firstTrueFrom (isNullHyp R alpha) start with
  | none =>
    have hzero : ∀ ω : Fin m,
        falseDiscoveryEv R alpha (fun ω j => fixedSeqChainRej (p ω) thr start j) ω = false := by
      intro ω
      apply CertComb.bool_eq_false_of_not_true
      intro ht
      match (anyFin_eq_true_iff _).mp ht with
      | ⟨j, hj⟩ =>
        have hrej : fixedSeqChainRej (p ω) thr start j = true := CertComb.bool_and_left hj
        have hnull : isNullHyp R alpha j = true := CertComb.bool_and_right hj
        have hsj : start ≤ j.val := of_decide_eq_true (CertComb.bool_and_left hrej)
        have hnone := firstTrueFromAux_none_sound (isNullHyp R alpha) start N (Nat.le_refl N) hfirst j hsj j.isLt
        rw [hnone] at hnull
        exact Bool.noConfusion hnull
    have hprob0 : RatQ.eqv
        (eventProb w (falseDiscoveryEv R alpha (fun ω j => fixedSeqChainRej (p ω) thr start j)))
        RatQ.zero :=
      RatQ.eqv_trans
        (sumFinRatQ_congr_eqv (fun ω => by rw [hzero ω]; exact RatQ.eqv_refl _))
        (sumFinRatQ_zero_eqv m)
    exact ratq_le_of_eqv_left (RatQ.eqv_symm hprob0) hthr
  | some jStar =>
    match firstTrueFromAux_some_sound (isNullHyp R alpha) start N (Nat.le_refl N) jStar hfirst with
    | ⟨hsj, hnullStar, hmin⟩ =>
      have hmono : RatQ.le
          (eventProb w (falseDiscoveryEv R alpha (fun ω j => fixedSeqChainRej (p ω) thr start j)))
          (eventProb w (fun ω => RatQ.bleRat (p ω jStar) thr)) := by
        apply eventProb_mono hw
        intro ω hfd
        match (anyFin_eq_true_iff _).mp hfd with
        | ⟨j, hj⟩ =>
          exact fixedSeq_falseDiscovery_implies_firstNull R (p ω) alpha thr start jStar
            hsj hmin j (CertComb.bool_and_left hj) (CertComb.bool_and_right hj)
      exact RatQ.le_trans hmono (hvalid jStar hnullStar)

/-- **Proposition (`prop:fixed_sequence_J=1`):**
    When `j*` is the first null (`start = 0`) and every preceding non-null `i < j*` rejects
    (`p ω i ≤ delta`), the FWER equals `P(p_{j*} ≤ delta)` identically! -/
theorem prop_fixed_sequence_J1_exact_eq {m N : Nat}
    (w : Fin m → RatQ) (R : Fin N → RatQ) (p : Fin m → Fin N → RatQ)
    (alpha delta : RatQ) (jStar : Fin N)
    (hnullStar : isNullHyp R alpha jStar = true)
    (hmin : ∀ i : Fin N, i.val < jStar.val → isNullHyp R alpha i = false)
    (hprior : ∀ (ω : Fin m) (i : Fin N), i.val < jStar.val → RatQ.bleRat (p ω i) delta = true) :
    RatQ.eqv
      (eventProb w (falseDiscoveryEv R alpha (fun ω j => fixedSeqChainRej (p ω) delta 0 j)))
      (eventProb w (fun ω => RatQ.bleRat (p ω jStar) delta)) := by
  apply eventProb_congr_eqv
  intro ω
  cases hp : RatQ.bleRat (p ω jStar) delta with
  | true =>
    apply (anyFin_eq_true_iff _).mpr
    refine ⟨jStar, ?_⟩
    have hrej : fixedSeqChainRej (p ω) delta 0 jStar = true := by
      unfold fixedSeqChainRej
      have h0 : decide (0 ≤ jStar.val) = true := decide_eq_true (Nat.zero_le _)
      rw [h0]
      show (true && allFin _) = true
      rw [show (true && allFin (fun i : Fin N =>
        !(decide (0 ≤ i.val) && decide (i.val ≤ jStar.val)) || RatQ.bleRat (p ω i) delta)) =
        allFin (fun i : Fin N =>
        !(decide (0 ≤ i.val) && decide (i.val ≤ jStar.val)) || RatQ.bleRat (p ω i) delta) from rfl]
      apply (allFin_eq_true_iff _).mpr
      intro i
      cases hle : decide (i.val ≤ jStar.val) with
      | false =>
        rw [show decide (0 ≤ i.val) = true from decide_eq_true (Nat.zero_le _)]
        rfl
      | true =>
        have hile : i.val ≤ jStar.val := of_decide_eq_true hle
        cases Nat.lt_or_eq_of_le hile with
        | inl hlt =>
          rw [hprior ω i hlt]
          cases !(decide (0 ≤ i.val) && true) <;> rfl
        | inr heq =>
          have hfin : i = jStar := Fin.ext heq
          rw [hfin, hp]
          cases !(decide (0 ≤ jStar.val) && true) <;> rfl
    show (fixedSeqChainRej (p ω) delta 0 jStar && isNullHyp R alpha jStar) = true
    rw [hrej, hnullStar]
    rfl
  | false =>
    apply CertComb.bool_eq_false_of_not_true
    intro hfd
    match (anyFin_eq_true_iff _).mp hfd with
    | ⟨j, hj⟩ =>
      have ht := fixedSeq_falseDiscovery_implies_firstNull R (p ω) alpha delta 0 jStar
        (Nat.zero_le _) (fun i _ hlt => hmin i hlt) j
        (CertComb.bool_and_left hj) (CertComb.bool_and_right hj)
      rw [hp] at ht
      exact Bool.noConfusion ht

/-- **Proposition (`prop:bf_search`, `LT06`):**
    Multi-start Fixed Sequence testing (`algo:bf_search`) over `K + 1` initializations controls
    FWER at level `delta` independently of the grid cardinality `N` and under arbitrary dependence. -/
theorem prop_multistart_fixed_sequence_fwer {m N K : Nat}
    (w : Fin m → RatQ) (R : Fin N → RatQ) (p : Fin m → Fin N → RatQ)
    (alpha delta : RatQ) (starts : Fin (K + 1) → Nat)
    (hw : ∀ i, RatQ.le RatQ.zero (w i))
    (hdelta : RatQ.le RatQ.zero delta)
    (hvalid : ∀ j : Fin N, isNullHyp R alpha j = true →
      ValidPValueSpec w (fun ω => p ω j) (RatQ.divPos delta (RatQ.ofNat (K + 1)) (ofNat_succ_pos K))) :
    FwerControlSpec w (falseDiscoveryEv R alpha (multiStartFixedSeqRej p delta starts)) delta := by
  let thr := RatQ.divPos delta (RatQ.ofNat (K + 1)) (ofNat_succ_pos K)
  have hthr_nn : RatQ.le RatQ.zero thr := ratq_divPos_nonneg hdelta (ofNat_succ_pos K)
  let chainFd : Fin (K + 1) → Fin m → Bool :=
    fun r ω => falseDiscoveryEv R alpha (fun ω' j => fixedSeqChainRej (p ω') thr (starts r) j) ω
  have hsub : RatQ.le
      (eventProb w (falseDiscoveryEv R alpha (multiStartFixedSeqRej p delta starts)))
      (eventProb w (fun ω => anyFin (fun r => chainFd r ω))) := by
    apply eventProb_mono hw
    intro ω hfd
    match (anyFin_eq_true_iff _).mp hfd with
    | ⟨j, hj⟩ =>
      have hrej := CertComb.bool_and_left hj
      have hnull := CertComb.bool_and_right hj
      match (anyFin_eq_true_iff _).mp hrej with
      | ⟨r, hr⟩ =>
        apply (anyFin_eq_true_iff _).mpr
        refine ⟨r, ?_⟩
        apply (anyFin_eq_true_iff _).mpr
        refine ⟨j, ?_⟩
        show (fixedSeqChainRej (p ω) thr (starts r) j && isNullHyp R alpha j) = true
        rw [hr, hnull]
        rfl
  have hub := eventProb_anyFin_le_sum hw chainFd
  have hper : ∀ r : Fin (K + 1), RatQ.le (eventProb w (chainFd r)) thr :=
    fun r => prop_fixed_sequence_single_fwer w R p alpha thr (starts r) hw hthr_nn hvalid
  have hsum : RatQ.le (sumFinRatQ (fun r => eventProb w (chainFd r)))
                      (sumFinRatQ (fun _ : Fin (K + 1) => thr)) :=
    sumFinRatQ_le_sum hper
  have hconst : RatQ.eqv (sumFinRatQ (fun _ : Fin (K + 1) => thr)) delta :=
    RatQ.eqv_trans (sumFinRatQ_const_eqv (K + 1) thr)
      (RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.ofNat (K + 1)) thr)
        (ratq_divPos_mul_cancel_eqv delta (RatQ.ofNat (K + 1)) (ofNat_succ_pos K)))
  exact RatQ.le_trans hsub (RatQ.le_trans hub (ratq_le_of_eqv_right hconst hsum))

/-- **Appendix — Split Fixed Sequence Testing:**
    Testing any fixed path `path` learned on an independent split `I_graph` sequentially on fresh
    `I_testing` p-values controls FWER at level `delta`. -/
theorem prop_split_fixed_sequence_fwer {m N D : Nat}
    (w : Fin m → RatQ) (R : Fin N → RatQ) (pTest : Fin m → Fin N → RatQ)
    (path : Fin D → Fin N) (alpha delta : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i))
    (hdelta : RatQ.le RatQ.zero delta)
    (hvalid : ∀ j : Fin N, isNullHyp R alpha j = true →
      ValidPValueSpec w (fun ω => pTest ω j) delta) :
    FwerControlSpec w
      (falseDiscoveryEv (fun d => R (path d)) alpha (splitFixedSeqRej pTest path delta))
      delta :=
  prop_fixed_sequence_single_fwer w (fun d => R (path d))
    (fun ω d => pTest ω (path d)) alpha delta 0 hw hdelta
    (fun d hnull => hvalid (path d) hnull)

end LttRiskCert.Proofs.FixedSequence
