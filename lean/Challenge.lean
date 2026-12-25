/-
  Challenge — Palomar 5-Kernel Replay Mirror for `#100 LttRiskCert-Frontier` (`arXiv:2110.01052`)
  Restates all headline theorems as anonymous `example`s across Pillars P1–P5 and BugInjection,
  and pins axioms strictly `<= {propext}` (0 Classical.choice, 0 Quot.sound, 0 sorryAx).
-/
import LttRiskCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open ConstellationCore.RatInterval
open ConstellationCore.CertComb
open ConstellationCore.WireJson
open ConstellationCore.PairwiseWitness
open ConstellationCore.BugCert
open LttRiskCert
open LttRiskCert.Spec
open LttRiskCert.Proofs.LttMaster
open LttRiskCert.Proofs.HbUniform
open LttRiskCert.Proofs.FixedSequence
open LttRiskCert.Proofs.GraphicalTesting
open LttRiskCert.BugInjection
open LttRiskCert.Proofs.CompositionalSafety

/-! ### Pillar 1: Master LTT Multiple-Testing Reduction & Multi-Risk Max p-Value (`LT01`, `LT02`) -/

/-- Headline 1 (`thm:master-multiple-testing`, `eq:fwer_control`): FWER ≤ delta ⇒ P(∀ j ∈ Lambda_hat, R(j) ≤ alpha) ≥ 1 - delta. -/
example {m N : Nat} (w : Fin m → RatQ) (R : Fin N → RatQ) (alpha delta : RatQ)
    (rej : Fin m → Fin N → Bool)
    (hlaw : ProbLawSpec w)
    (hfwer : FwerControlSpec w (falseDiscoveryEv R alpha rej) delta) :
    RcpSpec w (allRejectedSafeEv R alpha rej) delta :=
  thm_master_multiple_testing_simultaneous w R alpha delta rej hlaw hfwer

/-- Headline 2 (`def:rcp`, arbitrary data-dependent post-selection): any valid selector in `Lambda_hat` is an `(alpha, delta)`-RCP. -/
example {m N : Nat} (w : Fin m → RatQ) (R : Fin N → RatQ) (alpha delta : RatQ)
    (rej : Fin m → Fin N → Bool) (pick : Fin m → Fin N)
    (hlaw : ProbLawSpec w)
    (hfwer : FwerControlSpec w (falseDiscoveryEv R alpha rej) delta)
    (hpick : ValidPostSelector rej pick) :
    RcpSpec w (rcpSelectedSafeEv R alpha rej pick) delta :=
  thm_master_multiple_testing_rcp w R alpha delta rej pick hlaw hfwer hpick

/-- Headline 3 (`sup_∅ = -∞` empty rejection convention): empty `Lambda_hat` is vacuously safe. -/
example {m N : Nat} (R : Fin N → RatQ) (alpha : RatQ) (rej : Fin m → Fin N → Bool) (ω : Fin m)
    (hempty : ∀ j : Fin N, rej ω j = false) :
    allRejectedSafeEv R alpha rej ω = true :=
  empty_rejection_vacuously_safe R alpha rej ω hempty

/-- Headline 4 (`prop:multirisk-pvalue`, `LT02`): `p_j = max_l p_{j,l}` controls Type-I error with zero Bonferroni penalty. -/
example {m M : Nat} (w : Fin m → RatQ) (pMat : Fin m → Fin (M + 1) → RatQ) (u : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) :
    MultiRiskValidSpec w pMat (multiriskMaxPval pMat) u :=
  prop_multirisk_max_pvalue w pMat u hw

/-! ### Pillar 2: Hoeffding-Bentkus Comonotone Min, Padé KL & Uniform UCB (`LT03`, `LT04`) -/

/-- Headline 5 (`cor:hb-p-value`, `LT03`): comonotone `min(p_H, p_B)` is valid with zero factor-of-2 loss. -/
example {m : Nat} (w S p1 p2 : Fin m → RatQ) (u : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) (hcom : ComonotoneOn S p1 p2) :
    ComonotoneMinValidSpec w p1 p2 (hbMinPval p1 p2) u :=
  hb_comonotone_min_valid w S p1 p2 u hw hcom

/-- Headline 6 (`eq:hb-p-value` clamping): `R_hat ≥ alpha` yields exact zero Pinsker KL and p-value `1`. -/
example (n : Nat) {rHat alpha : RatQ} (hge : RatQ.le alpha rHat) :
    RatQ.eqv (hbPinskerLower rHat alpha) RatQ.zero ∧
    RatQ.eqv (hbHoeffdingRatUpper n rHat alpha) RatQ.one :=
  ⟨hbPinskerLower_eq_zero_of_ge hge, hbHoeffdingRatUpper_eq_one_of_ge n hge⟩

/-- Headline 7 (`ConstellationCore.Protocol.log_tangent_sandwich`): Padé tangent sandwich on clamped relative risk gap. -/
example (rHat alpha : RatQ) (hα : RatQ.lt RatQ.zero alpha) :
    RatQ.le (Protocol.logLowerNonneg (hbRelGap rHat alpha hα))
            (Protocol.padeLogNonneg (hbRelGap rHat alpha hα)) ∧
    RatQ.le (Protocol.padeLogNonneg (hbRelGap rHat alpha hα))
            (hbRelGap rHat alpha hα) :=
  hbRelGap_pade_sandwich rHat alpha hα

/-- Headline 8 (Pillar 13 `RatInterval`): outward Hoeffding interval certification gate soundness. -/
example (n : Nat) (rHat alpha thr pExact : RatQ)
    (hmem : RatInterval.contains (hbHoeffdingInterval n rHat alpha) pExact)
    (hgate : checkUniformUcbCert (hbHoeffdingInterval n rHat alpha) thr = true) :
    RatQ.le pExact thr :=
  hbHoeffdingInterval_cert_sound n rHat alpha thr pExact hmem hgate

/-- Headline 9 (`thm:master-uniform`): uniform `1 - delta` UCB certifies `(alpha, delta)`-RCP. -/
example {m : Nat} (w : Fin m → RatQ) (ubHolds safeEv : Fin m → Bool) (delta : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) :
    UniformUcbRcpSpec w ubHolds safeEv delta :=
  thm_master_uniform_rcp w ubHolds safeEv delta hw

/-- Headline 10 (`cor:normalized_vapnik_UCB`, `LT04`): exact self-normalized UCB algebraic inversion. -/
example (R Rhat eta t s1 s2 : RatQ)
    (hs1 : RatQ.le RatQ.zero s1) (hs2 : RatQ.le RatQ.zero s2) (ht : RatQ.le RatQ.zero t)
    (hsq1 : RatQ.eqv (RatQ.sq s1) (RatQ.add R eta))
    (hsq2 : RatQ.eqv (RatQ.sq s2) (RatQ.add (RatQ.add Rhat eta) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide))))
    (hineq : RatQ.le (RatQ.sub R (RatQ.mul t s1)) Rhat) :
    RatQ.le R (uniformUcbValue Rhat t s2) :=
  cor_normalized_vapnik_ucb_inversion R Rhat eta t s1 s2 hs1 hs2 ht hsq1 hsq2 hineq

/-- Headline 11 (`cor:normalized_vapnik_UCB`): optimal empirical threshold `x(eta; delta) = alpha - t·s_alpha` solves `s2² = x + eta + t²/4` and `UCB = alpha`. -/
example (alpha eta t sAlpha : RatQ)
    (hsqA : RatQ.eqv (RatQ.sq sAlpha) (RatQ.add alpha eta))
    (hge : RatQ.le (RatQ.divPos t (RatQ.ofNat 2) (by decide)) sAlpha) :
    let x := uniformOptimalEmpThreshold alpha t sAlpha
    let s2 := RatQ.sub sAlpha (RatQ.divPos t (RatQ.ofNat 2) (by decide))
    RatQ.le RatQ.zero s2 ∧
    RatQ.eqv (RatQ.sq s2) (RatQ.add (RatQ.add x eta) (RatQ.divPos (RatQ.sq t) (RatQ.ofNat 4) (by decide))) ∧
    RatQ.eqv (uniformUcbValue x t s2) alpha :=
  cor_normalized_vapnik_optimal_x alpha eta t sAlpha hsqA hge

/-! ### Pillar 3: Bonferroni, Multi-Start Fixed Sequence & Split Fixed Sequence (`LT05`, `LT06`) -/

/-- Headline 12 (`prop:bonferroni`, `LT05`): Bonferroni FWER control under arbitrary dependence. -/
example {m N : Nat} (w : Fin m → RatQ) (R : Fin (N + 1) → RatQ) (p : Fin m → Fin (N + 1) → RatQ)
    (alpha delta : RatQ) (hw : ∀ i, RatQ.le RatQ.zero (w i)) (hdelta : RatQ.le RatQ.zero delta)
    (hvalid : ∀ j : Fin (N + 1), isNullHyp R alpha j = true →
      ValidPValueSpec w (fun ω => p ω j) (RatQ.divPos delta (RatQ.ofNat (N + 1)) (ofNat_succ_pos N))) :
    FwerControlSpec w (falseDiscoveryEv R alpha (bonferroniRej p delta)) delta :=
  prop_bonferroni_fwer w R p alpha delta hw hdelta hvalid

/-- Headline 13 (`algo:bf_search`, `|J| = 1`): single-start Fixed Sequence FWER bound. -/
example {m N : Nat} (w : Fin m → RatQ) (R : Fin N → RatQ) (p : Fin m → Fin N → RatQ)
    (alpha thr : RatQ) (start : Nat)
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) (hthr : RatQ.le RatQ.zero thr)
    (hvalid : ∀ j : Fin N, isNullHyp R alpha j = true → ValidPValueSpec w (fun ω => p ω j) thr) :
    FwerControlSpec w (falseDiscoveryEv R alpha (fun ω j => fixedSeqChainRej (p ω) thr start j)) thr :=
  prop_fixed_sequence_single_fwer w R p alpha thr start hw hthr hvalid

/-- Headline 14 (`prop:fixed_sequence_J=1`): exact equality `FWER = P(p_{j*} ≤ delta)` when prior non-nulls reject. -/
example {m N : Nat} (w : Fin m → RatQ) (R : Fin N → RatQ) (p : Fin m → Fin N → RatQ)
    (alpha delta : RatQ) (jStar : Fin N)
    (hnullStar : isNullHyp R alpha jStar = true)
    (hmin : ∀ i : Fin N, i.val < jStar.val → isNullHyp R alpha i = false)
    (hprior : ∀ (ω : Fin m) (i : Fin N), i.val < jStar.val → RatQ.bleRat (p ω i) delta = true) :
    RatQ.eqv
      (eventProb w (falseDiscoveryEv R alpha (fun ω j => fixedSeqChainRej (p ω) delta 0 j)))
      (eventProb w (fun ω => RatQ.bleRat (p ω jStar) delta)) :=
  prop_fixed_sequence_J1_exact_eq w R p alpha delta jStar hnullStar hmin hprior

/-- Headline 15 (`prop:bf_search`, `LT06`): multi-start Fixed Sequence FWER control independent of `N`. -/
example {m N K : Nat} (w : Fin m → RatQ) (R : Fin N → RatQ) (p : Fin m → Fin N → RatQ)
    (alpha delta : RatQ) (starts : Fin (K + 1) → Nat)
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) (hdelta : RatQ.le RatQ.zero delta)
    (hvalid : ∀ j : Fin N, isNullHyp R alpha j = true →
      ValidPValueSpec w (fun ω => p ω j) (RatQ.divPos delta (RatQ.ofNat (K + 1)) (ofNat_succ_pos K))) :
    FwerControlSpec w (falseDiscoveryEv R alpha (multiStartFixedSeqRej p delta starts)) delta :=
  prop_multistart_fixed_sequence_fwer w R p alpha delta starts hw hdelta hvalid

/-- Headline 16 (Appendix Split Fixed Sequence): independent graph-split path controls FWER on `I_testing`. -/
example {m N D : Nat} (w : Fin m → RatQ) (R : Fin N → RatQ) (pTest : Fin m → Fin N → RatQ)
    (path : Fin D → Fin N) (alpha delta : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i)) (hdelta : RatQ.le RatQ.zero delta)
    (hvalid : ∀ j : Fin N, isNullHyp R alpha j = true → ValidPValueSpec w (fun ω => pTest ω j) delta) :
    FwerControlSpec w
      (falseDiscoveryEv (fun d => R (path d)) alpha (splitFixedSeqRej pTest path delta)) delta :=
  prop_split_fixed_sequence_fwer w R pTest path alpha delta hw hdelta hvalid

/-! ### Pillar 4: Bretz SGT Reachability, Specializations & Hamming Balanced Inflow (`LT07`, `LT08`) -/

/-- Headline 17 (`alg:graphical_fwer`, `LT07` via `Protocol.TransSys`): every reachable SGT state preserves budget & row sub-stochasticity. -/
example (N : Nat) (delta : RatQ) :
    ∀ st : SgtState N, Reachable (sgtTransSys N delta) st →
      SgtValidStateSpec st.active st.alpha st.G delta :=
  sgt_inv_holds_all_reachable N delta

/-- Headline 18 (`EpochMono`): SGT rejected count is monotone non-decreasing (zero rollback). -/
example (N : Nat) (delta : RatQ) :
    EpochMono (sgtTransSys N delta) sgtRejectedCount :=
  sgt_rejected_count_mono N delta

/-- Headline 19 (`prop:sgt`): SGT closed-testing intersection budget controls FWER ≤ delta under arbitrary dependence. -/
example {m N : Nat} (w : Fin m → RatQ) (R : Fin N → RatQ) (p : Fin m → Fin N → RatQ)
    (rej : Fin m → Fin N → Bool) (alphaStar : Fin N → RatQ) (alpha delta : RatQ)
    (hw : ∀ i, RatQ.le RatQ.zero (w i))
    (hstar_sum : RatQ.le (eventProb alphaStar (isNullHyp R alpha)) delta)
    (hvalid : ∀ j : Fin N, isNullHyp R alpha j = true → ValidPValueSpec w (fun ω => p ω j) (alphaStar j))
    (hclosed : ∀ ω : Fin m, falseDiscoveryEv R alpha rej ω = true →
      ∃ j : Fin N, isNullHyp R alpha j = true ∧ RatQ.bleRat (p ω j) (alphaStar j) = true) :
    FwerControlSpec w (falseDiscoveryEv R alpha rej) delta :=
  prop_sgt_fwer_of_closed_budget w R p rej alphaStar alpha delta hw hstar_sum hvalid hclosed

/-- Headline 20 (Bonferroni & Wiens Fallback SGT specializations): both satisfy `SgtValidStateSpec`. -/
example (N : Nat) (delta : RatQ) (hdelta : RatQ.le RatQ.zero delta) :
    SgtValidStateSpec (sgtInitBonferroni N delta).active (sgtInitBonferroni N delta).alpha (sgtInitBonferroni N delta).G delta ∧
    SgtValidStateSpec (sgtInitFallback N delta).active (sgtInitFallback N delta).alpha (sgtInitFallback N delta).G delta :=
  ⟨bonferroni_is_valid_sgt N delta hdelta, fallback_is_valid_sgt N delta hdelta⟩

/-- Headline 21 (`def:balanced_inflow`, `LT08`): universal Hamming SGT balanced inflow `(i+j-1) · inflow(N,i,j) = 1`. -/
example (N : Nat) : BalancedInflowSpec (hammingInflow N) N :=
  hamming_balanced_inflow_universal N

/-- Headline 22 (`App. SGT`): exact interior row-stochasticity `W_right + W_up = 1` for all `i + j ≤ N`. -/
example (N i j : Nat) (hi : 1 ≤ i) (hj : 1 ≤ j) (hsum : i + j ≤ N) :
    RatQ.eqv (RatQ.add (hammingWeightRight N i j) (hammingWeightUp N i j)) RatQ.one :=
  hamming_interior_row_sum_eq_one N i j hi hj hsum

/-! ### Pillar 5: Compositional Crown, Dual-TCB & 8 Constructive `BugCert` Disproofs (`LT09`, `LT10`, `W1`–`W8`) -/

/-- Headline 23 (`LT10`): Anti-Goodhart Dual-TCB dominance. -/
example (tier1 owned vendor : Nat) : AntiGoodhartDualTcbSpec tier1 owned vendor :=
  anti_goodhart_dual_tcb_dominance tier1 owned vendor

/-- Headline 24 (`W1`–`W8` constructive disproofs + `obsSys` separation + `PairwiseWitness` + `BugCert`). -/
example :
    (∀ tier1 owned vendor : Nat, AntiGoodhartDualTcbSpec tier1 owned vendor) ∧
    BugCert.allSlotsPass eightBugCertSlots = true ∧
    PairwiseWitness.checkAllNatPairs caseIdDistinct allEightWitnesses = true ∧
    (¬ (∀ c : LttWitnessCase, lttCaseSafe c = true)) ∧
    ((∀ st, Protocol.Reachable (BugCert.obsSys sgtMiniInit sgtMiniCleanStep sgtMiniViolated) st →
        BugCert.noViolation st) ∧
     ¬ (∀ st, Protocol.Reachable (BugCert.obsSys sgtMiniInit sgtMiniBuggyStep sgtMiniViolated) st →
        BugCert.noViolation st)) ∧
    (checkDualTcbExVendor 51 1000 = false ∧ checkDualTcbInclusive 51 1000 4806 = true) :=
  lttriskcert_frontier_complete_pack

/-- Headline 25 (`W2` multi-risk min trap separation). -/
example :
    RatQ.bleRat (maxFinSucc w2Pvals) (RatQ.mkQ 1 10) = false ∧
    RatQ.bleRat (minFinSucc w2Pvals) (RatQ.mkQ 1 10) = true :=
  ⟨bug_w2_multirisk_min_disproof.1, bug_w2_multirisk_min_disproof.2.1⟩

/-- Headline 26 (`W5` uncorrected multi-test & `W6` snooped-order separation). -/
example :
    (RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w5Risks (RatQ.mkQ 1 10) (bonferroniRej w5Pvals (RatQ.mkQ 1 5)))) (RatQ.mkQ 1 5) = true ∧
     RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w5Risks (RatQ.mkQ 1 10) (uncorrectedRej w5Pvals (RatQ.mkQ 1 5)))) (RatQ.mkQ 1 5) = false) ∧
    (RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w6Risks (RatQ.mkQ 1 10) (fun ω j => fixedSeqChainRej (w6Pvals ω) (RatQ.mkQ 1 5) 0 j))) (RatQ.mkQ 1 5) = true ∧
     RatQ.bleRat (eventProb w5Weights (falseDiscoveryEv w6Risks (RatQ.mkQ 1 10) (uncorrectedRej w6Pvals (RatQ.mkQ 1 5)))) (RatQ.mkQ 1 5) = false) :=
  ⟨bug_w5_uncorrected_multitest_disproof, bug_w6_snooped_or_skip_disproof⟩

/-- Headline 27 (`W8` naive half-split imbalance vs. Hamming balanced inflow). -/
example :
    RatQ.eqv (RatQ.mul (hammingInflow 4 1 3) (RatQ.ofNat 3)) RatQ.one ∧
    RatQ.eqv (RatQ.mul (hammingInflow 4 2 2) (RatQ.ofNat 3)) RatQ.one ∧
    RatQ.beqRat (RatQ.mul (naiveHalfSplitInflow 1 3) (RatQ.ofNat 3)) RatQ.one = false ∧
    RatQ.beqRat (RatQ.mul (naiveHalfSplitInflow 2 2) (RatQ.ofNat 3)) RatQ.one = false :=
  bug_w8_naive_half_split_imbalanced_disproof

/-- Headline 28 (`CertComb` + `WireJson` LF-hygiene). -/
example (cs : List Char) :
    WireJson.noRawCrLfChars (WireJson.escapeJsonChars cs) = true :=
  ltt_wirejson_lf_hygiene cs

/-! ### Palomar `#guard_msgs` Axiom Pins (Strictly `<= {propext}`) -/
/-- info: 'LttRiskCert.eventProb_fwer_implies_rcp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.eventProb_fwer_implies_rcp
/-- info: 'LttRiskCert.eventProb_anyFin_le_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.eventProb_anyFin_le_sum
/-- info: 'LttRiskCert.eventProb_nested_or_le_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.eventProb_nested_or_le_max
/-- info: 'LttRiskCert.interval_upper_cert_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.interval_upper_cert_sound
/-- info: 'LttRiskCert.Spec.ofNat_succ_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Spec.ofNat_succ_pos
/-- info: 'LttRiskCert.Proofs.LttMaster.isNullHyp_compl_eq_isSafeHyp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.LttMaster.isNullHyp_compl_eq_isSafeHyp
/-- info: 'LttRiskCert.Proofs.LttMaster.falseDiscovery_compl_eq_allRejectedSafe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.LttMaster.falseDiscovery_compl_eq_allRejectedSafe
/-- info: 'LttRiskCert.Proofs.LttMaster.empty_rejection_vacuously_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.LttMaster.empty_rejection_vacuously_safe
/-- info: 'LttRiskCert.Proofs.LttMaster.thm_master_multiple_testing_simultaneous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.LttMaster.thm_master_multiple_testing_simultaneous
/-- info: 'LttRiskCert.Proofs.LttMaster.thm_master_multiple_testing_rcp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.LttMaster.thm_master_multiple_testing_rcp
/-- info: 'LttRiskCert.Proofs.LttMaster.maxFinSucc_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.LttMaster.maxFinSucc_ge
/-- info: 'LttRiskCert.Proofs.LttMaster.prop_multirisk_max_pvalue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.LttMaster.prop_multirisk_max_pvalue
/-- info: 'LttRiskCert.Proofs.HbUniform.hb_comonotone_nested_events' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.hb_comonotone_nested_events
/-- info: 'LttRiskCert.Proofs.HbUniform.hb_comonotone_min_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.hb_comonotone_min_valid
/-- info: 'LttRiskCert.Proofs.HbUniform.hbPinskerLower_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.hbPinskerLower_nonneg
/-- info: 'LttRiskCert.Proofs.HbUniform.hbPinskerLower_eq_zero_of_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.hbPinskerLower_eq_zero_of_ge
/-- info: 'LttRiskCert.Proofs.HbUniform.hbRelGap_pade_sandwich' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.hbRelGap_pade_sandwich
/-- info: 'LttRiskCert.Proofs.HbUniform.expNegRatUpper_le_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.expNegRatUpper_le_one
/-- info: 'LttRiskCert.Proofs.HbUniform.hbHoeffdingRatUpper_eq_one_of_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.hbHoeffdingRatUpper_eq_one_of_ge
/-- info: 'LttRiskCert.Proofs.HbUniform.hbHoeffdingInterval_cert_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.hbHoeffdingInterval_cert_sound
/-- info: 'LttRiskCert.Proofs.HbUniform.thm_master_uniform_rcp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.thm_master_uniform_rcp
/-- info: 'LttRiskCert.Proofs.HbUniform.cor_normalized_vapnik_ucb_inversion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.cor_normalized_vapnik_ucb_inversion
/-- info: 'LttRiskCert.Proofs.HbUniform.cor_normalized_vapnik_optimal_x' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.HbUniform.cor_normalized_vapnik_optimal_x
/-- info: 'LttRiskCert.Proofs.FixedSequence.prop_bonferroni_fwer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.FixedSequence.prop_bonferroni_fwer
/-- info: 'LttRiskCert.Proofs.FixedSequence.fixedSeq_falseDiscovery_implies_firstNull' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.FixedSequence.fixedSeq_falseDiscovery_implies_firstNull
/-- info: 'LttRiskCert.Proofs.FixedSequence.prop_fixed_sequence_single_fwer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.FixedSequence.prop_fixed_sequence_single_fwer
/-- info: 'LttRiskCert.Proofs.FixedSequence.prop_fixed_sequence_J1_exact_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.FixedSequence.prop_fixed_sequence_J1_exact_eq
/-- info: 'LttRiskCert.Proofs.FixedSequence.prop_multistart_fixed_sequence_fwer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.FixedSequence.prop_multistart_fixed_sequence_fwer
/-- info: 'LttRiskCert.Proofs.FixedSequence.prop_split_fixed_sequence_fwer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.FixedSequence.prop_split_fixed_sequence_fwer
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.sgt_step_alpha_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.sgt_step_alpha_mono
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.sgt_step_alpha_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.sgt_step_alpha_nonneg
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.sgt_step_budget_conserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.sgt_step_budget_conserved
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.sgt_step_graph_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.sgt_step_graph_nonneg
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.sgt_step_graph_diag_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.sgt_step_graph_diag_zero
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.sgt_step_row_substochastic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.sgt_step_row_substochastic
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.sgt_inv_holds_all_reachable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.sgt_inv_holds_all_reachable
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.sgt_rejected_count_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.sgt_rejected_count_mono
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.prop_sgt_fwer_of_closed_budget' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.prop_sgt_fwer_of_closed_budget
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.bonferroni_is_valid_sgt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.bonferroni_is_valid_sgt
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.fallback_is_valid_sgt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.fallback_is_valid_sgt
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.hamming_interior_row_sum_eq_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.hamming_interior_row_sum_eq_one
/-- info: 'LttRiskCert.Proofs.GraphicalTesting.hamming_balanced_inflow_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.GraphicalTesting.hamming_balanced_inflow_universal
/-- info: 'LttRiskCert.BugInjection.bug_w1_invalid_pvalue_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bug_w1_invalid_pvalue_disproof
/-- info: 'LttRiskCert.BugInjection.bug_w1_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bug_w1_nonvacuous
/-- info: 'LttRiskCert.BugInjection.bug_w2_multirisk_min_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bug_w2_multirisk_min_disproof
/-- info: 'LttRiskCert.BugInjection.bug_w3_unclamped_kl_and_noncomonotone_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bug_w3_unclamped_kl_and_noncomonotone_disproof
/-- info: 'LttRiskCert.BugInjection.bug_w4_naive_empirical_risk_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bug_w4_naive_empirical_risk_disproof
/-- info: 'LttRiskCert.BugInjection.bug_w5_uncorrected_multitest_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bug_w5_uncorrected_multitest_disproof
/-- info: 'LttRiskCert.BugInjection.bug_w6_snooped_or_skip_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bug_w6_snooped_or_skip_disproof
/-- info: 'LttRiskCert.BugInjection.bug_w7_sgt_obsSys_clean_and_buggy_separate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bug_w7_sgt_obsSys_clean_and_buggy_separate
/-- info: 'LttRiskCert.BugInjection.bug_w8_naive_half_split_imbalanced_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bug_w8_naive_half_split_imbalanced_disproof
/-- info: 'LttRiskCert.BugInjection.pairwise_eight_witnesses_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.pairwise_eight_witnesses_distinct
/-- info: 'LttRiskCert.BugInjection.bugcert_all_eight_slots_pass' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.bugcert_all_eight_slots_pass
/-- info: 'LttRiskCert.BugInjection.anti_goodhart_vendor_gaming_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.BugInjection.anti_goodhart_vendor_gaming_disproof
/-- info: 'LttRiskCert.Proofs.CompositionalSafety.anti_goodhart_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.CompositionalSafety.anti_goodhart_dual_tcb_dominance
/-- info: 'LttRiskCert.Proofs.CompositionalSafety.ltt_certcomb_risk_threshold_zip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.CompositionalSafety.ltt_certcomb_risk_threshold_zip
/-- info: 'LttRiskCert.Proofs.CompositionalSafety.ltt_wirejson_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.CompositionalSafety.ltt_wirejson_lf_hygiene
/-- info: 'LttRiskCert.Proofs.CompositionalSafety.ltt_parity_table_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.CompositionalSafety.ltt_parity_table_sound
/-- info: 'LttRiskCert.Proofs.CompositionalSafety.ltt_four_pillar_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.Proofs.CompositionalSafety.ltt_four_pillar_crown
/-- info: 'LttRiskCert.lttriskcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LttRiskCert.lttriskcert_frontier_complete_pack
