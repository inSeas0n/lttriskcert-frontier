import LttRiskCert
open ConstellationCore LttRiskCert.Spec
theorem neg_08 : RatQ.beqRat (RatQ.mul (naiveHalfSplitInflow 2 2) (RatQ.ofNat 3)) RatQ.one = true := by decide
