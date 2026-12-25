import LttRiskCert
open ConstellationCore LttRiskCert.Spec LttRiskCert.BugInjection
theorem neg_02 : RatQ.bleRat (maxFinSucc w2Pvals) (RatQ.mkQ 1 10) = true := by decide
