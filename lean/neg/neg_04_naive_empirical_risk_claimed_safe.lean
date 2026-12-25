import LttRiskCert
open ConstellationCore LttRiskCert.Spec LttRiskCert.BugInjection
theorem neg_04 : RatQ.bleRat (RatQ.sub RatQ.one (RatQ.mkQ 1 10)) (eventProb w4Weights (allRejectedSafeEv w4Risks (RatQ.mkQ 1 10) w4NaiveRej)) = true := by decide
