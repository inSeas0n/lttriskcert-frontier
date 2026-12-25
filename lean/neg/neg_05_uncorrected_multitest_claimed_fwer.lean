import LttRiskCert
open ConstellationCore LttRiskCert.Spec LttRiskCert.BugInjection
theorem neg_05 : RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w5Risks (RatQ.mkQ 1 10) (uncorrectedRej w5Pvals (RatQ.mkQ 1 5)))) (RatQ.mkQ 1 5) = true := by decide
