import LttRiskCert
open ConstellationCore LttRiskCert.Spec LttRiskCert.BugInjection
theorem neg_01 : RatQ.bleRat (RatQ.sub RatQ.one (RatQ.mkQ 1 10)) (eventProb w1Weights (allRejectedSafeEv w1Risks (RatQ.mkQ 1 10) w1Rej)) = true := by decide
