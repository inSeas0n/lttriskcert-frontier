/-
  LttRiskCert.Core — Exact Division-Free RatQ Algebra, Fin Probability Calculus & RatInterval Bridges
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert.Spec.SecuritySpec

namespace LttRiskCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.RatInterval
open LttRiskCert.Spec

/-! ### 1. Exact `RatQ` Ring & Order Congruence Lemmas (`<= {propext}`) -/

theorem ratq_eqv_add_left {a b c : RatQ} (h : RatQ.eqv a b) :
    RatQ.eqv (RatQ.add a c) (RatQ.add b c) := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) =
       (b.num * (c.den : Int) + c.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have h1 : a.num * (b.den : Int) = b.num * (a.den : Int) := h
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have t1 : a.num * (c.den : Int) * ((b.den : Int) * (c.den : Int)) =
            b.num * (c.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    calc
      a.num * (c.den : Int) * ((b.den : Int) * (c.den : Int))
          = (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (c.den : Int) (b.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by rw [h1]
      _ = b.num * (c.den : Int) * ((a.den : Int) * (c.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (a.den : Int) (c.den : Int) (c.den : Int), ← Int.mul_assoc]
  have t2 : c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) =
            c.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    rw [Int.mul_assoc c.num (a.den : Int), Int.mul_assoc c.num (b.den : Int)]
    rw [Int.mul_left_comm (a.den : Int) (b.den : Int) (c.den : Int)]
  rw [t1, t2]

theorem ratq_eqv_add_right {a b c : RatQ} (h : RatQ.eqv b c) :
    RatQ.eqv (RatQ.add a b) (RatQ.add a c) :=
  RatQ.eqv_trans (RatQ.add_comm_eqv a b)
    (RatQ.eqv_trans (ratq_eqv_add_left h) (RatQ.add_comm_eqv c a))

theorem ratq_eqv_add {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.add a c) (RatQ.add b d) :=
  RatQ.eqv_trans (ratq_eqv_add_left hab) (ratq_eqv_add_right hcd)

theorem ratq_eqv_neg {a b : RatQ} (h : RatQ.eqv a b) :
    RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact congrArg Neg.neg h

theorem ratq_eqv_sub {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.sub a c) (RatQ.sub b d) :=
  ratq_eqv_add hab (ratq_eqv_neg hcd)

theorem ratq_eqv_mul_left {a b c : RatQ} (h : RatQ.eqv a b) :
    RatQ.eqv (RatQ.mul a c) (RatQ.mul b c) := by
  show (a.num * c.num) * ((b.den * c.den : Nat) : Int) =
       (b.num * c.num) * ((a.den * c.den : Nat) : Int)
  have h1 : a.num * (b.den : Int) = b.num * (a.den : Int) := h
  rw [Int.natCast_mul, Int.natCast_mul]
  calc
    (a.num * c.num) * ((b.den : Int) * (c.den : Int))
        = (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm c.num (b.den : Int) (c.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by rw [h1]
    _ = (b.num * c.num) * ((a.den : Int) * (c.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a.den : Int) c.num (c.den : Int), ← Int.mul_assoc]

theorem ratq_eqv_mul_right {a b c : RatQ} (h : RatQ.eqv b c) :
    RatQ.eqv (RatQ.mul a b) (RatQ.mul a c) :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv a b)
    (RatQ.eqv_trans (ratq_eqv_mul_left h) (RatQ.mul_comm_eqv c a))

theorem ratq_eqv_mul {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.mul a c) (RatQ.mul b d) :=
  RatQ.eqv_trans (ratq_eqv_mul_left hab) (ratq_eqv_mul_right hcd)

theorem ratq_le_of_eqv_left {a b c : RatQ} (heq : RatQ.eqv a b) (hle : RatQ.le a c) :
    RatQ.le b c :=
  RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm heq)) hle

theorem ratq_le_of_eqv_right {a b c : RatQ} (heq : RatQ.eqv b c) (hle : RatQ.le a b) :
    RatQ.le a c :=
  RatQ.le_trans hle (RatQ.le_of_eqv heq)

theorem ratq_add_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.add a RatQ.zero) a := by
  show (a.num * (1 : Int) + (0 : Int) * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem ratq_zero_add_eqv (a : RatQ) : RatQ.eqv (RatQ.add RatQ.zero a) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.zero a) (ratq_add_zero_eqv a)

theorem ratq_mul_one_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.one) a := by
  show (a.num * (1 : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem ratq_one_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.one a) (ratq_mul_one_eqv a)

theorem ratq_mul_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * (0 : Int)) * (1 : Int) = (0 : Int) * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem ratq_zero_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (ratq_mul_zero_eqv a)

theorem ratq_sub_self_eqv (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * (1 : Int) =
       (0 : Int) * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem ratq_add_assoc_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
       (((a.den * b.den) * c.den : Nat) : Int)
  have hden : ((a.den * (b.den * c.den) : Nat) : Int) = (((a.den * b.den) * c.den : Nat) : Int) := by
    rw [Nat.mul_assoc]
  rw [hden]
  apply congrArg (fun x => x * (((a.den * b.den) * c.den : Nat) : Int))
  rw [Int.add_mul, Int.add_mul, Int.natCast_mul, Int.natCast_mul]
  rw [Int.mul_assoc a.num (b.den : Int) (c.den : Int)]
  rw [Int.mul_assoc b.num (a.den : Int) (c.den : Int)]
  rw [Int.mul_comm (a.den : Int) (c.den : Int)]
  rw [← Int.mul_assoc b.num (c.den : Int) (a.den : Int)]
  rw [Int.mul_comm (a.den : Int) (b.den : Int)]
  rw [← Int.mul_assoc c.num (b.den : Int) (a.den : Int)]
  rw [Int.add_assoc]

theorem ratq_mul_assoc_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  show ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem ratq_left_distrib_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
       (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
       ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have h1 :
      a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    calc
      a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
          = (a.num * b.num) * ((c.den : Int) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))) := by
            rw [← Int.mul_assoc a.num b.num (c.den : Int), Int.mul_assoc (a.num * b.num) (c.den : Int)]
      _ = (a.num * b.num) * (((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))) := by
            apply congrArg (fun x => (a.num * b.num) * x)
            calc
              (c.den : Int) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))
                  = ((a.den : Int) * (c.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by
                    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
                    rw [Int.mul_left_comm (c.den : Int) ((a.den : Int) * (c.den : Int))]
              _ = ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
                    apply congrArg (fun x => ((a.den : Int) * (c.den : Int)) * x)
                    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int)), Int.mul_assoc]
      _ = a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
            rw [← Int.mul_assoc]
  have h2 :
      a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    calc
      a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
          = (a.num * c.num) * ((b.den : Int) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))) := by
            rw [← Int.mul_assoc a.num c.num (b.den : Int), Int.mul_assoc (a.num * c.num) (b.den : Int)]
      _ = (a.num * c.num) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))) := by
            apply congrArg (fun x => (a.num * c.num) * x)
            calc
              (b.den : Int) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))
                  = ((a.den : Int) * (b.den : Int)) * ((b.den : Int) * ((a.den : Int) * (c.den : Int))) := by
                    rw [Int.mul_left_comm (b.den : Int) ((a.den : Int) * (b.den : Int))]
              _ = ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
                    apply congrArg (fun x => ((a.den : Int) * (b.den : Int)) * x)
                    rw [Int.mul_left_comm (b.den : Int) (a.den : Int) (c.den : Int)]
      _ = a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
            rw [← Int.mul_assoc]
  rw [h1, h2]

theorem ratq_right_distrib_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.add a b) c)
    (RatQ.eqv_trans (ratq_left_distrib_eqv c a b)
      (ratq_eqv_add (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)))

theorem ratq_neg_mul_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  show ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem ratq_mul_neg_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv a (RatQ.neg b))
    (RatQ.eqv_trans (ratq_neg_mul_eqv b a) (ratq_eqv_neg (RatQ.mul_comm_eqv b a)))

theorem ratq_left_distrib_sub_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) :=
  RatQ.eqv_trans (ratq_left_distrib_eqv a b (RatQ.neg c))
    (ratq_eqv_add_right (ratq_mul_neg_eqv a c))

theorem ratq_add_sub_cancel_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.sub (RatQ.add a b) b) a :=
  RatQ.eqv_trans (ratq_add_assoc_eqv a b (RatQ.neg b))
    (RatQ.eqv_trans (ratq_eqv_add_right (ratq_sub_self_eqv b)) (ratq_add_zero_eqv a))

theorem ratq_sub_add_cancel_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub a b) b) a :=
  RatQ.eqv_trans (ratq_add_assoc_eqv a (RatQ.neg b) b)
    (RatQ.eqv_trans (ratq_eqv_add_right (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg b) b) (ratq_sub_self_eqv b)))
      (ratq_add_zero_eqv a))

theorem ratq_le_sub_of_add_le {a b c : RatQ} (h : RatQ.le (RatQ.add a c) b) :
    RatQ.le a (RatQ.sub b c) :=
  ratq_le_of_eqv_left (ratq_add_sub_cancel_eqv a c) (RatQ.add_le_add h (RatQ.le_refl (RatQ.neg c)))

theorem ratq_add_le_of_le_sub {a b c : RatQ} (h : RatQ.le a (RatQ.sub b c)) :
    RatQ.le (RatQ.add a c) b :=
  ratq_le_of_eqv_right (ratq_sub_add_cancel_eqv b c) (RatQ.add_le_add h (RatQ.le_refl c))

theorem ratq_sub_le_of_le_add {a b c : RatQ} (h : RatQ.le a (RatQ.add b c)) :
    RatQ.le (RatQ.sub a c) b :=
  ratq_le_of_eqv_right (ratq_add_sub_cancel_eqv b c) (RatQ.add_le_add h (RatQ.le_refl (RatQ.neg c)))

theorem ratq_le_add_of_sub_le {a b c : RatQ} (h : RatQ.le (RatQ.sub a c) b) :
    RatQ.le a (RatQ.add b c) :=
  ratq_le_of_eqv_left (ratq_sub_add_cancel_eqv a c) (RatQ.add_le_add h (RatQ.le_refl c))

theorem ratq_sub_nonneg_of_le {a b : RatQ} (h : RatQ.le a b) :
    RatQ.le RatQ.zero (RatQ.sub b a) :=
  ratq_le_sub_of_add_le (ratq_le_of_eqv_left (RatQ.eqv_symm (ratq_zero_add_eqv a)) h)

theorem ratq_le_of_sub_nonneg {a b : RatQ} (h : RatQ.le RatQ.zero (RatQ.sub b a)) :
    RatQ.le a b :=
  ratq_le_of_eqv_left (ratq_zero_add_eqv a) (ratq_add_le_of_le_sub h)

theorem ratq_sub_pos_of_lt {a b : RatQ} (h : RatQ.lt a b) :
    RatQ.lt RatQ.zero (RatQ.sub b a) := by
  show (0 : Int) * ((b.den * a.den : Nat) : Int) <
       (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * (1 : Int)
  rw [Int.zero_mul, Int.mul_one, Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_pos.mpr h

theorem ratq_le_add_of_nonneg {a b : RatQ} (hb : RatQ.le RatQ.zero b) :
    RatQ.le a (RatQ.add a b) :=
  ratq_le_of_eqv_left (ratq_add_zero_eqv a) (RatQ.add_le_add (RatQ.le_refl a) hb)

theorem ratq_divPos_mul_cancel_eqv (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  have hbpos : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have hcast : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbpos)
  show ((a.num * (b.den : Int)) * b.num) * (a.den : Int) =
       a.num * (((a.den * b.num.toNat) * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hcast]
  calc
    a.num * (b.den : Int) * b.num * (a.den : Int)
        = a.num * (((b.den : Int) * b.num) * (a.den : Int)) := by
          rw [Int.mul_assoc a.num (b.den : Int) b.num, Int.mul_assoc a.num ((b.den : Int) * b.num) (a.den : Int)]
    _ = a.num * ((a.den : Int) * b.num * (b.den : Int)) := by
          apply congrArg (fun x => a.num * x)
          rw [Int.mul_comm (b.den : Int) b.num, Int.mul_assoc b.num (b.den : Int) (a.den : Int)]
          rw [Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc, Int.mul_comm b.num (a.den : Int)]

theorem ratq_divPos_le_iff {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.le (RatQ.divPos a b hb) c ↔ RatQ.le a (RatQ.mul c b) := by
  have hbpos : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have hcast : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbpos)
  show (a.num * (b.den : Int)) * (c.den : Int) ≤ c.num * ((a.den * b.num.toNat : Nat) : Int) ↔
       a.num * ((c.den * b.den : Nat) : Int) ≤ (c.num * b.num) * (a.den : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hcast]
  have hl : (a.num * (b.den : Int)) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  have hr : c.num * ((a.den : Int) * b.num) = (c.num * b.num) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  rw [hl, hr]

theorem ratq_le_divPos_iff {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.le c (RatQ.divPos a b hb) ↔ RatQ.le (RatQ.mul c b) a := by
  have hbpos : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have hcast : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbpos)
  show c.num * ((a.den * b.num.toNat : Nat) : Int) ≤ (a.num * (b.den : Int)) * (c.den : Int) ↔
       (c.num * b.num) * (a.den : Int) ≤ a.num * ((c.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hcast]
  have hl : c.num * ((a.den : Int) * b.num) = (c.num * b.num) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  have hr : (a.num * (b.den : Int)) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  rw [hl, hr]

theorem ratq_divPos_nonneg {a b : RatQ} (ha : RatQ.le RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le RatQ.zero (RatQ.divPos a b hb) :=
  (ratq_le_divPos_iff hb).mpr (ratq_le_of_eqv_left (RatQ.eqv_symm (ratq_zero_mul_eqv b)) ha)

theorem ratq_divPos_le_divPos {a1 a2 b : RatQ} (h : RatQ.le a1 a2) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le (RatQ.divPos a1 b hb) (RatQ.divPos a2 b hb) := by
  apply (ratq_divPos_le_iff hb).mpr
  exact ratq_le_of_eqv_right (RatQ.eqv_symm (ratq_divPos_mul_cancel_eqv a2 b hb)) h

theorem ratq_divPos_add_eqv (a b c : RatQ) (hc : RatQ.lt RatQ.zero c) :
    RatQ.eqv (RatQ.add (RatQ.divPos a c hc) (RatQ.divPos b c hc)) (RatQ.divPos (RatQ.add a b) c hc) := by
  have h1 : RatQ.eqv (RatQ.mul (RatQ.add (RatQ.divPos a c hc) (RatQ.divPos b c hc)) c)
                     (RatQ.add a b) :=
    RatQ.eqv_trans (ratq_right_distrib_eqv (RatQ.divPos a c hc) (RatQ.divPos b c hc) c)
      (ratq_eqv_add (ratq_divPos_mul_cancel_eqv a c hc) (ratq_divPos_mul_cancel_eqv b c hc))
  apply RatQ.le_antisymm_eqv
  · exact (ratq_le_divPos_iff hc).mpr (RatQ.le_of_eqv h1)
  · exact (ratq_divPos_le_iff hc).mpr (RatQ.le_of_eqv (RatQ.eqv_symm h1))

theorem ratq_le_of_mul_pos_le {a b c : RatQ} (hc : RatQ.lt RatQ.zero c)
    (h : RatQ.le (RatQ.mul a c) (RatQ.mul b c)) : RatQ.le a b := by
  have h1 : RatQ.le a (RatQ.divPos (RatQ.mul b c) c hc) := (ratq_le_divPos_iff hc).mpr h
  have h2 : RatQ.eqv (RatQ.divPos (RatQ.mul b c) c hc) b := by
    apply RatQ.le_antisymm_eqv
    · exact (ratq_divPos_le_iff hc).mpr (RatQ.le_refl _)
    · exact (ratq_le_divPos_iff hc).mpr (RatQ.le_refl _)
  exact ratq_le_of_eqv_right h2 h1

theorem ratq_eqv_of_mul_pos_eqv {a b c : RatQ} (hc : RatQ.lt RatQ.zero c)
    (h : RatQ.eqv (RatQ.mul a c) (RatQ.mul b c)) : RatQ.eqv a b :=
  RatQ.le_antisymm_eqv
    (ratq_le_of_mul_pos_le hc (RatQ.le_of_eqv h))
    (ratq_le_of_mul_pos_le hc (RatQ.le_of_eqv (RatQ.eqv_symm h)))

theorem ratq_le_total (a b : RatQ) : RatQ.le a b ∨ RatQ.le b a := by
  cases Int.le_total (a.num * (b.den : Int)) (b.num * (a.den : Int)) with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr h

theorem ratq_minQ_le_iff {a b u : RatQ} :
    RatQ.le (RatQ.minQ a b) u ↔ RatQ.le a u ∨ RatQ.le b u := by
  constructor
  · intro h
    unfold RatQ.minQ at h
    cases hle : RatQ.bleRat a b
    · rw [hle] at h; exact Or.inr h
    · rw [hle] at h; exact Or.inl h
  · intro h
    cases h with
    | inl ha => exact RatQ.le_trans (RatQ.minQ_le_left a b) ha
    | inr hb => exact RatQ.le_trans (RatQ.minQ_le_right a b) hb

theorem ratq_maxQ_le_iff {a b u : RatQ} :
    RatQ.le (RatQ.maxQ a b) u ↔ RatQ.le a u ∧ RatQ.le b u := by
  constructor
  · intro h
    exact ⟨RatQ.le_trans (RatQ.left_le_maxQ a b) h, RatQ.le_trans (RatQ.right_le_maxQ a b) h⟩
  · intro ⟨ha, hb⟩
    unfold RatQ.maxQ
    cases hle : RatQ.bleRat a b
    · exact ha
    · exact hb

theorem ratq_sq_le_sq_of_nonneg {a b : RatQ} (ha : RatQ.le RatQ.zero a)
    (hab : RatQ.le a b) : RatQ.le (RatQ.sq a) (RatQ.sq b) := by
  have hb : RatQ.le RatQ.zero b := RatQ.le_trans ha hab
  exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hab ha)
    (RatQ.mul_le_mul_of_nonneg_left hab hb)

theorem int_lt_or_eq_of_le {x y : Int} (h : x ≤ y) : x < y ∨ x = y := by
  have hnn : (0 : Int) ≤ y - x := Int.sub_nonneg.mpr h
  cases hd : y - x with
  | ofNat k =>
    cases k with
    | zero =>
      apply Or.inr
      have hsub0 : y - x = 0 := hd
      have h1 : (y - x) + x = 0 + x := congrArg (fun z => z + x) hsub0
      rw [Int.sub_add_cancel, Int.zero_add] at h1
      exact h1.symm
    | succ k =>
      apply Or.inl
      have h1 : x + ((k + 1 : Nat) : Int) = y := by
        have hs : (y - x) + x = ((k + 1 : Nat) : Int) + x := congrArg (fun z => z + x) hd
        rw [Int.sub_add_cancel, Int.add_comm] at hs
        exact hs.symm
      have hle1 : (1 : Int) ≤ ((k + 1 : Nat) : Int) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le k))
      have hadd := Int.add_le_add_left hle1 x
      rw [h1] at hadd
      exact hadd
  | negSucc k =>
    rw [hd] at hnn
    exact False.elim (Int.not_le_of_gt (Int.negSucc_lt_zero k) hnn)

theorem int_not_le_of_lt {x y : Int} (hlt : x < y) (hle : y ≤ x) : False :=
  Int.lt_irrefl x (Int.lt_of_lt_of_le hlt hle)

theorem ratq_le_of_sq_le_nonneg {a b : RatQ} (hb : RatQ.le RatQ.zero b)
    (hsq : RatQ.le (RatQ.sq a) (RatQ.sq b)) : RatQ.le a b := by
  cases ratq_le_total a b with
  | inl h => exact h
  | inr hba =>
    have ha : RatQ.le RatQ.zero a := RatQ.le_trans hb hba
    cases int_lt_or_eq_of_le hba with
    | inr heq => exact RatQ.le_of_eqv (RatQ.eqv_symm heq)
    | inl hlt =>
      have hdiff_pos : RatQ.lt RatQ.zero (RatQ.sub a b) := ratq_sub_pos_of_lt hlt
      have hsum_pos : RatQ.lt RatQ.zero (RatQ.add a b) :=
        RatQ.lt_of_lt_of_le (RatQ.lt_of_le_of_lt hb hlt) (ratq_le_add_of_nonneg hb)
      have hprod_pos : RatQ.lt RatQ.zero (RatQ.mul (RatQ.sub a b) (RatQ.add a b)) := by
        have hp1 : (0 : Int) < (RatQ.sub a b).num := RatQ.pos_num_of_zero_lt hdiff_pos
        have hp2 : (0 : Int) < (RatQ.add a b).num := RatQ.pos_num_of_zero_lt hsum_pos
        show (0 : Int) * (((RatQ.sub a b).den * (RatQ.add a b).den : Nat) : Int) <
             ((RatQ.sub a b).num * (RatQ.add a b).num) * (1 : Int)
        rw [Int.zero_mul, Int.mul_one]
        exact Int.mul_pos hp1 hp2
      have hprod_eq : RatQ.eqv (RatQ.mul (RatQ.sub a b) (RatQ.add a b))
                               (RatQ.sub (RatQ.sq a) (RatQ.sq b)) := by
        have h1 := ratq_right_distrib_eqv a (RatQ.neg b) (RatQ.add a b)
        have h2 := ratq_left_distrib_eqv a a b
        have h3 := RatQ.eqv_trans (ratq_neg_mul_eqv b (RatQ.add a b))
                     (ratq_eqv_neg (ratq_left_distrib_eqv b a b))
        have h4 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.sq a) (RatQ.mul a b))
                                     (RatQ.neg (RatQ.add (RatQ.mul b a) (RatQ.sq b))))
                           (RatQ.sub (RatQ.sq a) (RatQ.sq b)) := by
          have hneg_add : ∀ x y : RatQ, RatQ.eqv (RatQ.neg (RatQ.add x y)) (RatQ.add (RatQ.neg x) (RatQ.neg y)) := by
            intro x y
            show (-(x.num * (y.den : Int) + y.num * (x.den : Int))) * ((x.den * y.den : Nat) : Int) =
                 ((-x.num) * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
            rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
          have hc1 : RatQ.eqv
              (RatQ.add (RatQ.add (RatQ.sq a) (RatQ.mul a b))
                        (RatQ.neg (RatQ.add (RatQ.mul b a) (RatQ.sq b))))
              (RatQ.add (RatQ.add (RatQ.sq a) (RatQ.mul a b))
                        (RatQ.add (RatQ.neg (RatQ.mul b a)) (RatQ.neg (RatQ.sq b)))) :=
            ratq_eqv_add_right (hneg_add (RatQ.mul b a) (RatQ.sq b))
          have hc2 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.sq a) (RatQ.mul a b))
                                        (RatQ.add (RatQ.neg (RatQ.mul b a)) (RatQ.neg (RatQ.sq b))))
                              (RatQ.sub (RatQ.sq a) (RatQ.sq b)) := by
            have ha1 := ratq_add_assoc_eqv (RatQ.sq a) (RatQ.mul a b)
                          (RatQ.add (RatQ.neg (RatQ.mul b a)) (RatQ.neg (RatQ.sq b)))
            have ha2 := RatQ.eqv_symm (ratq_add_assoc_eqv (RatQ.mul a b) (RatQ.neg (RatQ.mul b a)) (RatQ.neg (RatQ.sq b)))
            have hmid : RatQ.eqv (RatQ.add (RatQ.mul a b) (RatQ.neg (RatQ.mul b a))) RatQ.zero :=
              RatQ.eqv_trans (ratq_eqv_add_right (ratq_eqv_neg (RatQ.mul_comm_eqv b a)))
                (ratq_sub_self_eqv (RatQ.mul a b))
            have htail : RatQ.eqv (RatQ.add (RatQ.mul a b) (RatQ.add (RatQ.neg (RatQ.mul b a)) (RatQ.neg (RatQ.sq b))))
                                  (RatQ.neg (RatQ.sq b)) :=
              RatQ.eqv_trans ha2
                (RatQ.eqv_trans (ratq_eqv_add_left hmid) (ratq_zero_add_eqv (RatQ.neg (RatQ.sq b))))
            exact RatQ.eqv_trans ha1 (ratq_eqv_add_right htail)
          exact RatQ.eqv_trans hc1 hc2
        exact RatQ.eqv_trans h1 (RatQ.eqv_trans (ratq_eqv_add h2 h3) h4)
      have hdiff_le : RatQ.le (RatQ.sub (RatQ.sq a) (RatQ.sq b)) RatQ.zero :=
        ratq_sub_le_of_le_add (ratq_le_of_eqv_right (RatQ.eqv_symm (ratq_zero_add_eqv (RatQ.sq b))) hsq)
      have hcontra : RatQ.lt RatQ.zero RatQ.zero :=
        RatQ.lt_of_lt_of_le (RatQ.lt_of_lt_of_le hprod_pos (RatQ.le_of_eqv hprod_eq)) hdiff_le
      exact False.elim (Int.lt_irrefl _ hcontra)

/-! ### 2. `LinAlg.sumFinRatQ` Exact Calculus & Finite-Support Probability Lemmas -/

theorem sumFinRatQ_congr_eqv {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i, RatQ.eqv (f i) (g i)) :
    RatQ.eqv (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    show RatQ.eqv
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
      (RatQ.add (sumFinRatQ (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (g ⟨n, Nat.lt_succ_self n⟩))
    exact ratq_eqv_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinRatQ_le_sum {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i, RatQ.le (f i) (g i)) :
    RatQ.le (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    show RatQ.le
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
      (RatQ.add (sumFinRatQ (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (g ⟨n, Nat.lt_succ_self n⟩))
    exact RatQ.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinRatQ_add_eqv {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.add (f i) (g i)))
             (RatQ.add (sumFinRatQ f) (sumFinRatQ g)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (ratq_add_zero_eqv RatQ.zero)
  | succ n ih =>
    let f' : Fin n → RatQ := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let g' : Fin n → RatQ := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let fn := f ⟨n, Nat.lt_succ_self n⟩
    let gn := g ⟨n, Nat.lt_succ_self n⟩
    show RatQ.eqv (RatQ.add (sumFinRatQ (fun i => RatQ.add (f' i) (g' i))) (RatQ.add fn gn))
                  (RatQ.add (RatQ.add (sumFinRatQ f') fn) (RatQ.add (sumFinRatQ g') gn))
    have h1 : RatQ.eqv
        (RatQ.add (sumFinRatQ (fun i => RatQ.add (f' i) (g' i))) (RatQ.add fn gn))
        (RatQ.add (RatQ.add (sumFinRatQ f') (sumFinRatQ g')) (RatQ.add fn gn)) :=
      ratq_eqv_add_left (ih f' g')
    have h4swap : ∀ a b c d : RatQ,
        RatQ.eqv (RatQ.add (RatQ.add a b) (RatQ.add c d))
                 (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
      intro a b c d
      have s1 := ratq_add_assoc_eqv a b (RatQ.add c d)
      have s2 := RatQ.eqv_symm (ratq_add_assoc_eqv b c d)
      have s3 : RatQ.eqv (RatQ.add (RatQ.add b c) d) (RatQ.add (RatQ.add c b) d) :=
        ratq_eqv_add_left (RatQ.add_comm_eqv b c)
      have s4 := ratq_add_assoc_eqv c b d
      have smid := RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4)
      have s5 := RatQ.eqv_trans s1 (ratq_eqv_add_right smid)
      exact RatQ.eqv_trans s5 (RatQ.eqv_symm (ratq_add_assoc_eqv a c (RatQ.add b d)))
    exact RatQ.eqv_trans h1 (h4swap (sumFinRatQ f') (sumFinRatQ g') fn gn)

theorem sumFinRatQ_scale_left_eqv {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul c (f i))) (RatQ.mul c (sumFinRatQ f)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (ratq_mul_zero_eqv c)
  | succ n ih =>
    let f' : Fin n → RatQ := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let fn := f ⟨n, Nat.lt_succ_self n⟩
    show RatQ.eqv (RatQ.add (sumFinRatQ (fun i => RatQ.mul c (f' i))) (RatQ.mul c fn))
                  (RatQ.mul c (RatQ.add (sumFinRatQ f') fn))
    exact RatQ.eqv_trans (ratq_eqv_add_left (ih f'))
      (RatQ.eqv_symm (ratq_left_distrib_eqv c (sumFinRatQ f') fn))

theorem sumFinRatQ_zero_eqv (n : Nat) :
    RatQ.eqv (sumFinRatQ (fun _ : Fin n => RatQ.zero)) RatQ.zero := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    show RatQ.eqv (RatQ.add (sumFinRatQ (fun _ : Fin n => RatQ.zero)) RatQ.zero) RatQ.zero
    exact RatQ.eqv_trans (ratq_add_zero_eqv _) ih

theorem sumFinRatQ_const_eqv (n : Nat) (c : RatQ) :
    RatQ.eqv (sumFinRatQ (fun _ : Fin n => c)) (RatQ.mul (RatQ.ofNat n) c) := by
  induction n with
  | zero => exact RatQ.eqv_symm (ratq_zero_mul_eqv c)
  | succ n ih =>
    show RatQ.eqv (RatQ.add (sumFinRatQ (fun _ : Fin n => c)) c)
                  (RatQ.mul (RatQ.ofNat (n + 1)) c)
    have h1 : RatQ.eqv (RatQ.add (sumFinRatQ (fun _ : Fin n => c)) c)
                       (RatQ.add (RatQ.mul (RatQ.ofNat n) c) (RatQ.mul RatQ.one c)) :=
      ratq_eqv_add ih (RatQ.eqv_symm (ratq_one_mul_eqv c))
    have h2 : RatQ.eqv (RatQ.add (RatQ.mul (RatQ.ofNat n) c) (RatQ.mul RatQ.one c))
                       (RatQ.mul (RatQ.add (RatQ.ofNat n) RatQ.one) c) :=
      RatQ.eqv_symm (ratq_right_distrib_eqv (RatQ.ofNat n) RatQ.one c)
    have hsucc : RatQ.eqv (RatQ.add (RatQ.ofNat n) RatQ.one) (RatQ.ofNat (n + 1)) := by
      show (((n : Int) * 1 + 1 * 1) * 1) = ((n + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
      have h11 : ((1 * 1 : Nat) : Int) = (1 : Int) := rfl
      rw [h11, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.natCast_add]; rfl
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (ratq_eqv_mul_left hsucc))

theorem sumFinRatQ_swap_eqv {m n : Nat} (f : Fin m → Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => sumFinRatQ (fun j => f i j)))
             (sumFinRatQ (fun j => sumFinRatQ (fun i => f i j))) := by
  induction m with
  | zero => exact RatQ.eqv_symm (sumFinRatQ_zero_eqv n)
  | succ m ih =>
    let f' : Fin m → Fin n → RatQ := fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j
    let flast : Fin n → RatQ := fun j => f ⟨m, Nat.lt_succ_self m⟩ j
    show RatQ.eqv
      (RatQ.add (sumFinRatQ (fun i => sumFinRatQ (fun j => f' i j))) (sumFinRatQ flast))
      (sumFinRatQ (fun j => RatQ.add (sumFinRatQ (fun i => f' i j)) (flast j)))
    exact RatQ.eqv_trans (ratq_eqv_add_left (ih f'))
      (RatQ.eqv_symm (sumFinRatQ_add_eqv (fun j => sumFinRatQ (fun i => f' i j)) flast))

theorem sumFinRatQ_single_le {n : Nat} {f : Fin n → RatQ}
    (hnonneg : ∀ i, RatQ.le RatQ.zero (f i)) (k : Fin n) :
    RatQ.le (f k) (sumFinRatQ f) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k.val k.isLt)
  | succ n ih =>
    show RatQ.le (f k)
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with
    | inl hlt =>
      have hsub := ih (fun i => hnonneg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hlt⟩
      have hfk : f ⟨k.val, Nat.lt_succ_of_lt hlt⟩ = f k := by
        cases k; rfl
      rw [hfk] at hsub
      exact RatQ.le_trans hsub (ratq_le_add_of_nonneg (hnonneg ⟨n, Nat.lt_succ_self n⟩))
    | inr heq =>
      have hfk : f ⟨n, Nat.lt_succ_self n⟩ = f k :=
        congrArg f (Fin.ext heq.symm)
      rw [hfk]
      have hprev : RatQ.le RatQ.zero
          (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) :=
        sumFinRatQ_nonneg (fun i => hnonneg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      exact ratq_le_of_eqv_right (RatQ.add_comm_eqv _ _) (ratq_le_add_of_nonneg hprev)

/-- Exact split of `sumFinRatQ` extracting a single index `k : Fin n`. -/
theorem sumFinRatQ_split_eqv {n : Nat} (f : Fin n → RatQ) (k : Fin n) :
    RatQ.eqv (sumFinRatQ f)
      (RatQ.add (f k)
        (sumFinRatQ (fun i : Fin n => eventWeight (decide (i.val ≠ k.val)) (f i)))) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k.val k.isLt)
  | succ n ih =>
    let f' : Fin n → RatQ := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let fn := f ⟨n, Nat.lt_succ_self n⟩
    show RatQ.eqv
      (RatQ.add (sumFinRatQ f') fn)
      (RatQ.add (f k)
        (RatQ.add (sumFinRatQ (fun i : Fin n => eventWeight (decide (i.val ≠ k.val)) (f' i)))
                  (eventWeight (decide (n ≠ k.val)) fn)))
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with
    | inl hlt =>
      have hne : n ≠ k.val := Nat.ne_of_gt hlt
      have hdec : decide (n ≠ k.val) = true := decide_eq_true hne
      rw [hdec]
      have hih := ih f' ⟨k.val, hlt⟩
      have hfk : f' ⟨k.val, hlt⟩ = f k := by cases k; rfl
      rw [hfk] at hih
      exact RatQ.eqv_trans (ratq_eqv_add_left hih)
        (ratq_add_assoc_eqv (f k)
          (sumFinRatQ (fun i : Fin n => eventWeight (decide (i.val ≠ k.val)) (f' i))) fn)
    | inr heq =>
      have hfk : f k = fn := congrArg f (Fin.ext heq)
      rw [hfk]
      have hdec_last : decide (n ≠ k.val) = false := decide_eq_false (fun h => h heq.symm)
      rw [hdec_last]
      have hcongr : RatQ.eqv (sumFinRatQ f')
          (sumFinRatQ (fun i : Fin n => eventWeight (decide (i.val ≠ k.val)) (f' i))) := by
        apply sumFinRatQ_congr_eqv
        intro i
        have hlt_ik : i.val ≠ k.val := by
          rw [heq]; exact Nat.ne_of_lt i.isLt
        rw [decide_eq_true hlt_ik]
        exact RatQ.eqv_refl _
      exact RatQ.eqv_trans (RatQ.add_comm_eqv (sumFinRatQ f') fn)
        (ratq_eqv_add_right
          (RatQ.eqv_trans hcongr (RatQ.eqv_symm (ratq_add_zero_eqv _))))

/-! ### 3. Boolean `Fin` Combinators & Exact Probability Calculus -/

def anyFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p =>
    anyFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) || p ⟨n, Nat.lt_succ_self n⟩

def allFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p =>
    allFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && p ⟨n, Nat.lt_succ_self n⟩

theorem anyFin_eq_true_iff {n : Nat} (p : Fin n → Bool) :
    anyFin p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; exact False.elim (Bool.noConfusion h)
    · intro ⟨i, _⟩; exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ n ih =>
    constructor
    · intro h
      cases CertComb.bool_or_cases h with
      | inl hprev =>
        match (ih _).mp hprev with
        | ⟨i, hi⟩ => exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      | inr hlast => exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    · intro ⟨i, hi⟩
      show (anyFin (fun j : Fin n => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ||
            p ⟨n, Nat.lt_succ_self n⟩) = true
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt =>
        have hprev : anyFin (fun j : Fin n => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = true :=
          (ih _).mpr ⟨⟨i.val, hlt⟩, by cases i; exact hi⟩
        rw [hprev]; rfl
      | inr heq =>
        have hlast : p ⟨n, Nat.lt_succ_self n⟩ = true := by
          rw [congrArg p (Fin.ext heq.symm)]; exact hi
        rw [hlast]
        cases anyFin (fun j : Fin n => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) <;> rfl

theorem allFin_eq_true_iff {n : Nat} (p : Fin n → Bool) :
    allFin p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
    · intro _; rfl
  | succ n ih =>
    constructor
    · intro h i
      have hprev := CertComb.bool_and_left h
      have hlast := CertComb.bool_and_right h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt =>
        have hi := (ih _).mp hprev ⟨i.val, hlt⟩
        cases i; exact hi
      | inr heq =>
        have hfin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
        rw [hfin]; exact hlast
    · intro hall
      show (allFin (fun j : Fin n => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) &&
            p ⟨n, Nat.lt_succ_self n⟩) = true
      rw [(ih _).mpr (fun j => hall ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩),
          hall ⟨n, Nat.lt_succ_self n⟩]
      rfl

theorem eventWeight_nonneg {w : RatQ} (hw : RatQ.le RatQ.zero w) (b : Bool) :
    RatQ.le RatQ.zero (eventWeight b w) := by
  cases b with
  | true => exact hw
  | false => exact RatQ.le_refl RatQ.zero

theorem eventWeight_mono {w : RatQ} (hw : RatQ.le RatQ.zero w) {a b : Bool}
    (h : a = true → b = true) :
    RatQ.le (eventWeight a w) (eventWeight b w) := by
  cases a with
  | false => exact eventWeight_nonneg hw b
  | true =>
    rw [h rfl]
    exact RatQ.le_refl w

theorem eventWeight_or_le_add {w : RatQ} (hw : RatQ.le RatQ.zero w) (a b : Bool) :
    RatQ.le (eventWeight (a || b) w) (RatQ.add (eventWeight a w) (eventWeight b w)) := by
  cases a <;> cases b
  · exact RatQ.le_of_eqv (RatQ.eqv_symm (ratq_add_zero_eqv RatQ.zero))
  · exact RatQ.le_of_eqv (RatQ.eqv_symm (ratq_zero_add_eqv w))
  · exact RatQ.le_of_eqv (RatQ.eqv_symm (ratq_add_zero_eqv w))
  · exact ratq_le_add_of_nonneg hw

theorem eventWeight_compl_add_eqv (w : RatQ) (b : Bool) :
    RatQ.eqv (RatQ.add (eventWeight b w) (eventWeight (!b) w)) w := by
  cases b with
  | true => exact ratq_add_zero_eqv w
  | false => exact ratq_zero_add_eqv w

theorem eventProb_nonneg {m : Nat} {w : Fin m → RatQ}
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) (ev : Fin m → Bool) :
    RatQ.le RatQ.zero (eventProb w ev) :=
  sumFinRatQ_nonneg (fun i => eventWeight_nonneg (hw i) (ev i))

theorem eventProb_mono {m : Nat} {w : Fin m → RatQ}
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) {ev1 ev2 : Fin m → Bool}
    (h : ∀ i, ev1 i = true → ev2 i = true) :
    RatQ.le (eventProb w ev1) (eventProb w ev2) :=
  sumFinRatQ_le_sum (fun i => eventWeight_mono (hw i) (h i))

theorem eventProb_congr_eqv {m : Nat} {w : Fin m → RatQ} {ev1 ev2 : Fin m → Bool}
    (h : ∀ i, ev1 i = ev2 i) :
    RatQ.eqv (eventProb w ev1) (eventProb w ev2) :=
  sumFinRatQ_congr_eqv (fun i => by rw [h i]; exact RatQ.eqv_refl _)

theorem eventProb_compl_eqv {m : Nat} {w : Fin m → RatQ}
    (hlaw : ProbLawSpec w) (ev : Fin m → Bool) :
    RatQ.eqv (RatQ.add (eventProb w ev) (eventProb w (fun i => !ev i))) RatQ.one := by
  have h1 := RatQ.eqv_symm (sumFinRatQ_add_eqv (fun i => eventWeight (ev i) (w i))
                                               (fun i => eventWeight (!ev i) (w i)))
  have h2 := sumFinRatQ_congr_eqv (fun i => eventWeight_compl_add_eqv (w i) (ev i))
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 hlaw.2)

theorem eventProb_fwer_implies_rcp {m : Nat} {w : Fin m → RatQ}
    (hlaw : ProbLawSpec w) {fdEv : Fin m → Bool} {delta : RatQ}
    (hfwer : FwerControlSpec w fdEv delta) :
    RcpSpec w (fun i => !fdEv i) delta := by
  have hsum : RatQ.eqv (RatQ.add (eventProb w fdEv) (eventProb w (fun i => !fdEv i))) RatQ.one :=
    eventProb_compl_eqv hlaw fdEv
  have h1 : RatQ.le RatQ.one (RatQ.add delta (eventProb w (fun i => !fdEv i))) :=
    ratq_le_of_eqv_left hsum (RatQ.add_le_add hfwer (RatQ.le_refl _))
  exact ratq_sub_le_of_le_add (ratq_le_of_eqv_right (RatQ.add_comm_eqv _ _) h1)

theorem eventProb_or_le_add {m : Nat} {w : Fin m → RatQ}
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) (ev1 ev2 : Fin m → Bool) :
    RatQ.le (eventProb w (fun i => ev1 i || ev2 i))
            (RatQ.add (eventProb w ev1) (eventProb w ev2)) :=
  ratq_le_of_eqv_right (sumFinRatQ_add_eqv _ _)
    (sumFinRatQ_le_sum (fun i => eventWeight_or_le_add (hw i) (ev1 i) (ev2 i)))

/-- Arbitrary finite union bound over `N` events on `Fin m` (`0` choice, `<= {propext}`). -/
theorem eventProb_anyFin_le_sum {m N : Nat} {w : Fin m → RatQ}
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) (evs : Fin N → Fin m → Bool) :
    RatQ.le (eventProb w (fun i => anyFin (fun j => evs j i)))
            (sumFinRatQ (fun j => eventProb w (evs j))) := by
  induction N with
  | zero =>
    exact RatQ.le_of_eqv (sumFinRatQ_zero_eqv m)
  | succ N ih =>
    let evs' : Fin N → Fin m → Bool := fun j i => evs ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i
    let evLast : Fin m → Bool := fun i => evs ⟨N, Nat.lt_succ_self N⟩ i
    have hor : RatQ.le (eventProb w (fun i => anyFin (fun j => evs' j i) || evLast i))
                       (RatQ.add (eventProb w (fun i => anyFin (fun j => evs' j i)))
                                 (eventProb w evLast)) :=
      eventProb_or_le_add hw (fun i => anyFin (fun j => evs' j i)) evLast
    exact RatQ.le_trans hor (RatQ.add_le_add (ih evs') (RatQ.le_refl _))

/-- Nested-event disjunction equals at most the max of the two probabilities (zero factor-of-2 loss). -/
theorem eventProb_nested_or_le_max {m : Nat} {w : Fin m → RatQ}
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) {ev1 ev2 : Fin m → Bool}
    (hnested : (∀ i, ev1 i = true → ev2 i = true) ∨ (∀ i, ev2 i = true → ev1 i = true)) :
    RatQ.le (eventProb w (fun i => ev1 i || ev2 i))
            (RatQ.maxQ (eventProb w ev1) (eventProb w ev2)) := by
  cases hnested with
  | inl h12 =>
    have hle : RatQ.le (eventProb w (fun i => ev1 i || ev2 i)) (eventProb w ev2) := by
      apply eventProb_mono hw
      intro i hor
      cases CertComb.bool_or_cases hor with
      | inl h1 => exact h12 i h1
      | inr h2 => exact h2
    exact RatQ.le_trans hle (RatQ.right_le_maxQ _ _)
  | inr h21 =>
    have hle : RatQ.le (eventProb w (fun i => ev1 i || ev2 i)) (eventProb w ev1) := by
      apply eventProb_mono hw
      intro i hor
      cases CertComb.bool_or_cases hor with
      | inl h1 => exact h1
      | inr h2 => exact h21 i h2
    exact RatQ.le_trans hle (RatQ.left_le_maxQ _ _)

/-- Pillar 13 `RatInterval` upper-threshold certification gate: `x ∈ iv ∧ iv.hi ≤ thr → x ≤ thr`. -/
theorem interval_upper_cert_sound (iv : QInterval) (x thr : RatQ)
    (hmem : RatInterval.contains iv x) (hhi : RatQ.le iv.hi thr) :
    RatQ.le x thr :=
  RatQ.le_trans hmem.2 hhi

end LttRiskCert
