import LttRiskCert
open ConstellationCore LttRiskCert.Spec
theorem neg_03 : RatQ.beqRat (hbUnclampedPinsker (RatQ.mkQ 9 10) (RatQ.mkQ 1 10)) RatQ.zero = true := by decide
