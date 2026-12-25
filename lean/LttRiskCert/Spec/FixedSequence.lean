/-
  LttRiskCert.Spec.FixedSequence — Pillar 3 Tier-2 Models:
  Bonferroni (`prop:bonferroni`), Single- & Multi-Start Fixed Sequence Testing (`algo:bf_search`,
  `prop:bf_search`, `prop:fixed_sequence_J=1`), and Split Fixed Sequence Testing.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec
import LttRiskCert.Core
import LttRiskCert.Spec.LttMaster

namespace LttRiskCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open LttRiskCert

/-- Strict positivity of `RatQ.ofNat (k + 1)`. -/
theorem ofNat_succ_pos (k : Nat) : RatQ.lt RatQ.zero (RatQ.ofNat (k + 1)) := by
  show (0 : Int) * 1 < ((k + 1 : Nat) : Int) * 1
  rw [Int.zero_mul, Int.mul_one]
  exact Int.ofNat_lt.mpr (Nat.zero_lt_succ k)

/-- Bonferroni FWER algorithm (`prop:bonferroni`): `A^{Bf}(p) = {j : p_j ≤ delta / N}`. -/
def bonferroniRej {m N : Nat} (p : Fin m → Fin (N + 1) → RatQ) (delta : RatQ)
    (ω : Fin m) (j : Fin (N + 1)) : Bool :=
  RatQ.bleRat (p ω j) (RatQ.divPos delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N))

/-- Buggy uncorrected multiple testing omitting the `1 / N` factor (`p_j ≤ delta`, refuted in `W5`). -/
def uncorrectedRej {m N : Nat} (p : Fin m → Fin N → RatQ) (delta : RatQ)
    (ω : Fin m) (j : Fin N) : Bool :=
  RatQ.bleRat (p ω j) delta

/-- Single-start Fixed Sequence chain starting at index `start` with budget `thr` (`algo:bf_search`):
    rejects `j` iff `start ≤ j` and every `i ∈ [start, j]` satisfies `p_i ≤ thr`. -/
def fixedSeqChainRej {N : Nat} (p : Fin N → RatQ) (thr : RatQ) (start : Nat) (j : Fin N) : Bool :=
  decide (start ≤ j.val) &&
  allFin (fun i : Fin N => !(decide (start ≤ i.val) && decide (i.val ≤ j.val)) || RatQ.bleRat (p i) thr)

/-- Multi-start Fixed Sequence testing (`algo:bf_search`, `prop:bf_search`) over `K + 1`
    initializations `starts : Fin (K + 1) → Nat` at per-start budget `delta / (K + 1)`. -/
def multiStartFixedSeqRej {m N K : Nat} (p : Fin m → Fin N → RatQ) (delta : RatQ)
    (starts : Fin (K + 1) → Nat) (ω : Fin m) (j : Fin N) : Bool :=
  let thr := RatQ.divPos delta (RatQ.ofNat (K + 1)) (ofNat_succ_pos K)
  anyFin (fun r : Fin (K + 1) => fixedSeqChainRej (p ω) thr (starts r) j)

/-- Split Fixed Sequence testing along a path `path : Fin D → Fin N` learned exclusively on the
    disjoint graph split `I_graph`, tested sequentially on `I_testing` at level `delta`. -/
def splitFixedSeqRej {m N D : Nat} (pTest : Fin m → Fin N → RatQ) (path : Fin D → Fin N)
    (delta : RatQ) (ω : Fin m) (d : Fin D) : Bool :=
  fixedSeqChainRej (fun idx => pTest ω (path idx)) delta 0 d

/-- Constructive search for the smallest index `j ≥ start` satisfying `pred j = true`. -/
def firstTrueFromAux {N : Nat} (pred : Fin N → Bool) (start : Nat) :
    (k : Nat) → (k ≤ N) → Option (Fin N)
  | 0, _ => none
  | k + 1, hk =>
    match firstTrueFromAux pred start k (Nat.le_of_succ_le hk) with
    | some j => some j
    | none =>
      if decide (start ≤ k) && pred ⟨k, hk⟩ then some ⟨k, hk⟩ else none

/-- Minimum index `j ≥ start` with `pred j = true`, or `none` if none exists. -/
def firstTrueFrom {N : Nat} (pred : Fin N → Bool) (start : Nat) : Option (Fin N) :=
  firstTrueFromAux pred start N (Nat.le_refl N)

end LttRiskCert.Spec
