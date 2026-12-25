/-
  LttRiskCert.Spec.GraphicalTesting — Pillar 4 Tier-2 Models:
  Bretz Sequential Graphical Testing (`alg:graphical_fwer`, `prop:sgt`) as an operational
  `ConstellationCore.Protocol.TransSys`, canonical specializations (Bonferroni / Fixed Sequence /
  Wiens Fallback), and 2D Hamming SGT Balanced Inflow (`def:balanced_inflow`).
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core
import LttRiskCert.Spec.LttMaster
import LttRiskCert.Spec.FixedSequence

namespace LttRiskCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open LttRiskCert

/-- State of Bretz Sequential Graphical Testing (`alg:graphical_fwer`) over `N` hypotheses. -/
structure SgtState (N : Nat) where
  active : Fin N → Bool
  alpha : Fin N → RatQ
  G : Fin N → Fin N → RatQ

/-- Safe zero-choice division `num / (1 - p · q)` when `p · q < 1`, returning `0` otherwise. -/
def divOneSubProd (num p q : RatQ) : RatQ :=
  match h : RatQ.bltRat (RatQ.mul p q) RatQ.one with
  | true =>
    RatQ.divPos num (RatQ.sub RatQ.one (RatQ.mul p q))
      (ratq_sub_pos_of_lt ((RatQ.bltRat_iff _ _).mp h))
  | false => RatQ.zero

/-- Exact operational Bretz SGT transition upon rejecting hypothesis `i` (`alg:graphical_fwer`).
    Strictly operational: embeds NO validity invariant inside the step update. -/
def sgtStepState {N : Nat} (st : SgtState N) (i : Fin N) : SgtState N where
  active := fun j => st.active j && decide (j.val ≠ i.val)
  alpha := fun j =>
    match st.active j && decide (j.val ≠ i.val) with
    | true => RatQ.add (st.alpha j) (RatQ.mul (st.alpha i) (st.G i j))
    | false => RatQ.zero
  G := fun k j =>
    match (st.active k && decide (k.val ≠ i.val)) &&
          (st.active j && decide (j.val ≠ i.val)) && decide (k.val ≠ j.val) with
    | true => divOneSubProd (RatQ.add (st.G k j) (RatQ.mul (st.G k i) (st.G i j))) (st.G k i) (st.G i k)
    | false => RatQ.zero

/-- Operational `ConstellationCore.Protocol.TransSys` for SGT (`init` satisfies `SgtValidStateSpec`;
    `step` rejects any active node `i`). -/
def sgtTransSys (N : Nat) (delta : RatQ) : TransSys (SgtState N) where
  init := fun st => SgtValidStateSpec st.active st.alpha st.G delta
  step := fun st st' => ∃ i : Fin N, st.active i = true ∧ st' = sgtStepState st i

/-- Rejected-hypothesis progress counter (`EpochMono` anti-rollback metric). -/
def sgtRejectedCount {N : Nat} (st : SgtState N) : Nat :=
  Protocol.countFin (fun j => !st.active j)

/-- Canonical Bonferroni initial SGT state (`alpha_j = delta / N`, `G = 0`). -/
def sgtInitBonferroni (N : Nat) (delta : RatQ) : SgtState (N + 1) where
  active := fun _ => true
  alpha := fun _ => RatQ.divPos delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N)
  G := fun _ _ => RatQ.zero

/-- Canonical Wiens Fallback initial SGT state (`alpha_j = delta / N`, chain edges `j -> j + 1`). -/
def sgtInitFallback (N : Nat) (delta : RatQ) : SgtState (N + 1) where
  active := fun _ => true
  alpha := fun _ => RatQ.divPos delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N)
  G := fun k j => match decide (j.val = k.val + 1) with | true => RatQ.one | false => RatQ.zero

/-! ### 2D Hamming SGT Graph & Exact Balanced Inflow (`def:balanced_inflow`) -/

/-- Exact Hamming SGT rightward edge weight `W_{(i,j) -> (i,j+1)}` (`App. SGT methods`). -/
def hammingWeightRight (N i j : Nat) : RatQ :=
  match i + j with
  | 0 => RatQ.zero
  | s + 1 =>
    match decide (s + 1 ≤ N) with
    | true => RatQ.ofIntDen (j : Int) ((s + 1 : Nat) : Int) (Int.ofNat_lt.mpr (Nat.zero_lt_succ s))
    | false =>
      match decide (i = N) with
      | true => RatQ.one
      | false => RatQ.zero

/-- Exact Hamming SGT upward edge weight `W_{(i,j) -> (i+1,j)}` (`App. SGT methods`). -/
def hammingWeightUp (N i j : Nat) : RatQ :=
  match i + j with
  | 0 => RatQ.zero
  | s + 1 =>
    match decide (s + 1 ≤ N) with
    | true => RatQ.ofIntDen (i : Int) ((s + 1 : Nat) : Int) (Int.ofNat_lt.mpr (Nat.zero_lt_succ s))
    | false =>
      match decide (i < N) with
      | true => RatQ.one
      | false => RatQ.zero

/-- Bottom-row border inflow `inflow(1, j)` (pure structural recursion on `j`, `0 Quot.sound`). -/
def hammingInflowBorderRight (N : Nat) : Nat → RatQ
  | 0 => RatQ.zero
  | 1 => RatQ.one
  | j + 2 => RatQ.mul (hammingInflowBorderRight N (j + 1)) (hammingWeightRight N 1 (j + 1))

/-- Row recurrence `inflow(iPrev + 1, j)` from `prevRow = inflow(iPrev, ·)` (pure structural recursion on `j`). -/
def hammingInflowNextRow (N : Nat) (iPrev : Nat) (prevRow : Nat → RatQ) : Nat → RatQ
  | 0 => RatQ.zero
  | 1 => RatQ.mul (prevRow 1) (hammingWeightUp N iPrev 1)
  | j + 2 =>
    RatQ.add
      (RatQ.mul (prevRow (j + 2)) (hammingWeightUp N iPrev (j + 2)))
      (RatQ.mul (hammingInflowNextRow N iPrev prevRow (j + 1)) (hammingWeightRight N (iPrev + 1) (j + 1)))

/-- Total path-product inflow into node `(i, j)` in the `N × N` Hamming SGT graph
    (pure structural recursion on `i` then `j`, `0` well-founded recursion / `0 Quot.sound`). -/
def hammingInflow (N : Nat) : Nat → Nat → RatQ
  | 0, _ => RatQ.zero
  | 1, j => hammingInflowBorderRight N j
  | i + 2, j => hammingInflowNextRow N (i + 1) (hammingInflow N (i + 1)) j

/-- Buggy naive equal-split (`1/2, 1/2`) 2D grid border inflow (pure structural recursion). -/
def naiveHalfBorderRight : Nat → RatQ
  | 0 => RatQ.zero
  | 1 => RatQ.one
  | j + 2 => RatQ.mul (naiveHalfBorderRight (j + 1)) (RatQ.mkQ 1 2)

/-- Buggy naive equal-split (`1/2, 1/2`) row recurrence (pure structural recursion). -/
def naiveHalfNextRow (prevRow : Nat → RatQ) : Nat → RatQ
  | 0 => RatQ.zero
  | 1 => RatQ.mul (prevRow 1) (RatQ.mkQ 1 2)
  | j + 2 =>
    RatQ.add
      (RatQ.mul (prevRow (j + 2)) (RatQ.mkQ 1 2))
      (RatQ.mul (naiveHalfNextRow prevRow (j + 1)) (RatQ.mkQ 1 2))

/-- Buggy naive equal-split (`1/2, 1/2`) 2D grid inflow (refuted in `W8`). -/
def naiveHalfSplitInflow : Nat → Nat → RatQ
  | 0, _ => RatQ.zero
  | 1, j => naiveHalfBorderRight j
  | i + 2, j => naiveHalfNextRow (naiveHalfSplitInflow (i + 1)) j

end LttRiskCert.Spec
