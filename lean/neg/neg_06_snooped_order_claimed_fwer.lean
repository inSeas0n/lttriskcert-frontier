import LttRiskCert
open ConstellationCore LttRiskCert.Spec LttRiskCert.BugInjection
theorem neg_06 : RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w6Risks (RatQ.mkQ 1 10) (uncorrectedRej w6Pvals (RatQ.mkQ 1 5)))) (RatQ.mkQ 1 5) = true := by decide
