/-
  LttRiskCert.Spec.SecuritySpec — Tier-1 Normative Declarative Specification
  Imports ONLY vendored `Vendor.ConstellationCoreSingle` (zero Tier-2 project imports).
  Pure `Prop` declarations with zero `ite` branches inside `Prop` and zero orphaned specs.
  Grounded verbatim in Angelopoulos, Bates, Candes, Jordan & Lei (arXiv:2110.01052 / AoAS 2025).
-/
import Vendor.ConstellationCoreSingle

namespace LttRiskCert.Spec

open ConstellationCore

/-- Mask a rational weight by a boolean event without `ite` or `Classical.choice`. -/
def eventWeight (b : Bool) (w : RatQ) : RatQ :=
  match b with
  | true => w
  | false => RatQ.zero

/-- Exact finite-support probability mass of a boolean event under rational weights `w`. -/
def eventProb {m : Nat} (w : Fin m → RatQ) (ev : Fin m → Bool) : RatQ :=
  LinAlg.sumFinRatQ (fun i => eventWeight (ev i) (w i))

/-- Valid finite-support probability law (`w ≥ 0` and `∑ w = 1`). -/
def ProbLawSpec {m : Nat} (w : Fin m → RatQ) : Prop :=
  (∀ i : Fin m, RatQ.le RatQ.zero (w i)) ∧ RatQ.eqv (LinAlg.sumFinRatQ w) RatQ.one

/-- Valid super-uniform p-value at level `u` (`P(p ≤ u) ≤ u`). -/
def ValidPValueSpec {m : Nat} (w : Fin m → RatQ) (p : Fin m → RatQ) (u : RatQ) : Prop :=
  RatQ.le (eventProb w (fun i => RatQ.bleRat (p i) u)) u

/-- FWER control at level `delta` (`def:fwer-algo`): `P(false discovery) ≤ delta`. -/
def FwerControlSpec {m : Nat} (w : Fin m → RatQ) (fdEv : Fin m → Bool) (delta : RatQ) : Prop :=
  RatQ.le (eventProb w fdEv) delta

/-- `(alpha, delta)`-risk-controlling prediction (`def:rcp`): `P(risk ≤ alpha) ≥ 1 - delta`. -/
def RcpSpec {m : Nat} (w : Fin m → RatQ) (safeEv : Fin m → Bool) (delta : RatQ) : Prop :=
  RatQ.le (RatQ.sub RatQ.one delta) (eventProb w safeEv)

/-- Multi-risk composite-null validity (`prop:multirisk-pvalue`):
    if at least one risk `l` has a valid p-value `p_l`, then `p_max` is valid at `u`. -/
def MultiRiskValidSpec {m M : Nat} (w : Fin m → RatQ)
    (pMat : Fin m → Fin M → RatQ) (pMax : Fin m → RatQ) (u : RatQ) : Prop :=
  (∃ l : Fin M, ValidPValueSpec w (fun i => pMat i l) u) →
    ValidPValueSpec w pMax u

/-- Comonotone Hoeffding-Bentkus min-p-value validity (`cor:hb-p-value`). -/
def ComonotoneMinValidSpec {m : Nat} (w : Fin m → RatQ)
    (p1 p2 pMin : Fin m → RatQ) (u : RatQ) : Prop :=
  ValidPValueSpec w p1 u → ValidPValueSpec w p2 u → ValidPValueSpec w pMin u

/-- Uniform upper confidence bound risk control (`thm:master-uniform`). -/
def UniformUcbRcpSpec {m : Nat} (w : Fin m → RatQ)
    (ubHolds safeEv : Fin m → Bool) (delta : RatQ) : Prop :=
  RatQ.le (RatQ.sub RatQ.one delta) (eventProb w ubHolds) →
    (∀ i : Fin m, ubHolds i = true → safeEv i = true) →
    RcpSpec w safeEv delta

/-- Bretz Sequential Graphical Testing state validity (`alg:graphical_fwer`, `prop:sgt`):
    active budgets nonnegative & bounded by `delta`, edge weights nonnegative, zero diagonal,
    and active row sums ≤ 1. -/
def SgtValidStateSpec {N : Nat} (active : Fin N → Bool)
    (alpha : Fin N → RatQ) (G : Fin N → Fin N → RatQ) (delta : RatQ) : Prop :=
  (∀ i : Fin N, RatQ.le RatQ.zero (alpha i)) ∧
  RatQ.le (eventProb alpha active) delta ∧
  (∀ k j : Fin N, RatQ.le RatQ.zero (G k j)) ∧
  (∀ k : Fin N, RatQ.eqv (G k k) RatQ.zero) ∧
  (∀ k : Fin N, RatQ.le (eventProb (fun j => G k j) active) RatQ.one)

/-- Hamming SGT balanced inflow (`def:balanced_inflow`): `(i + j - 1) · inflow(i, j) = 1`. -/
def BalancedInflowSpec (inflow : Nat → Nat → RatQ) (N : Nat) : Prop :=
  ∀ i j : Nat, 1 ≤ i → 1 ≤ j → i + j ≤ N + 1 →
    RatQ.eqv (RatQ.mul (inflow i j) (RatQ.ofNat (i + j - 1))) RatQ.one

/-- Anti-Goodhart Dual-TCB dominance (`LT10`): ex-vendor Tier-1 ≤ 5% implies inclusive ≤ 5%. -/
def AntiGoodhartDualTcbSpec (tier1 owned vendor : Nat) : Prop :=
  tier1 * 100 ≤ 5 * owned → tier1 * 100 ≤ 5 * (owned + vendor)

end LttRiskCert.Spec
