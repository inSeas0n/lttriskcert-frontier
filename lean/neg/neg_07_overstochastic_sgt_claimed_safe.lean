import LttRiskCert
open ConstellationCore LttRiskCert.Spec LttRiskCert.BugInjection
theorem neg_07 : sgtMiniViolated ⟨RatQ.mkQ 3 20, RatQ.mkQ 1 10, 1⟩ = false := by decide
