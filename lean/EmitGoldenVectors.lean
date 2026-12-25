/-
  EmitGoldenVectors — Exact Rational Golden-Vector Emitter for LttRiskCert (`arXiv:2110.01052`)
  Uses `ConstellationCore.WireJson` to emit 144 balanced vectors (8 families × 18: 9 accept, 9 reject)
  with reduced rational `[num, den]` pairs matching Python `fractions.Fraction` bit-for-bit.
  Honors `--stdout` for deterministic CI diffing against `artifacts/golden_vectors.json`.
-/
import Vendor.ConstellationCoreSingle
import LttRiskCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open LttRiskCert
open LttRiskCert.Spec
open LttRiskCert.BugInjection

private def reduceRat (r : RatQ) : Int × Nat :=
  let g := Nat.gcd r.num.natAbs r.den
  if g == 0 then (r.num, r.den)
  else (r.num / (g : Int), r.den / g)

private def jRat (r : RatQ) : String :=
  let (n, d) := reduceRat r
  "[" ++ jInt n ++ "," ++ jNat d ++ "]"

private def jRatList (xs : List RatQ) : String :=
  jArr (xs.map jRat)

private def mkQPos (n : Int) (d : Nat) : RatQ :=
  if h : 0 < d then ⟨n, d, h⟩ else RatQ.zero

private def mkVec (id family : String) (expectedOk : Bool) (paramsJson : String) (outJson : String) : String :=
  jObj [
    jField "id" (jStr id),
    jField "family" (jStr family),
    jField "expected_ok" (jBool expectedOk),
    jField "params" paramsJson,
    jField "expected_output" outJson
  ]

/-! ### Family 1 (18): Master LTT FWER-to-RCP Compliance (`LT01`, `W1`) -/
private def buildF1 : List String :=
  let specs : List (String × Int × Nat × Int × Nat × Int × Nat) := [
    ("F1_01", 1, 10, 1, 10, 0, 1),
    ("F1_02", 1, 10, 1, 10, 1, 20),
    ("F1_03", 1, 10, 1, 10, 1, 10),
    ("F1_04", 1, 5,  1, 20, 1, 25),
    ("F1_05", 1, 5,  1, 5,  1, 5),
    ("F1_06", 3, 20, 1, 10, 3, 50),
    ("F1_07", 1, 4,  3, 20, 1, 10),
    ("F1_08", 1, 10, 1, 4,  1, 5),
    ("F1_09", 1, 20, 1, 10, 9, 100),
    ("F1_10", 1, 10, 1, 10, 1, 2),
    ("F1_11", 1, 10, 1, 10, 11, 100),
    ("F1_12", 1, 5,  1, 20, 1, 10),
    ("F1_13", 1, 10, 1, 5,  3, 10),
    ("F1_14", 3, 20, 1, 10, 1, 4),
    ("F1_15", 1, 4,  3, 20, 1, 5),
    ("F1_16", 1, 10, 1, 10, 3, 20),
    ("F1_17", 1, 20, 1, 20, 1, 5),
    ("F1_18", 1, 10, 1, 4,  1, 2)
  ]
  specs.map fun (vid, an, ad, dn, dd, fn, fd) =>
    let a := mkQPos an ad
    let d := mkQPos dn dd
    let fp := mkQPos fn fd
    let ok := lttCaseSafe ⟨0, a, d, fp, true⟩
    let rcpLb := RatQ.sub RatQ.one fp
    let target := RatQ.sub RatQ.one d
    let params := jObj [jField "alpha" (jRat a), jField "delta" (jRat d), jField "fwer" (jRat fp)]
    let out := jObj [jField "rcp_holds" (jBool ok), jField "rcp_prob" (jRat rcpLb), jField "target_prob" (jRat target)]
    mkVec vid "F1_master_ltt_rcp" ok params out

/-! ### Family 2 (18): Multi-Risk Max vs. Min p-Value Aggregation (`LT02`, `W2`) -/
private def maxListRat : List RatQ → RatQ
  | [] => RatQ.zero
  | [x] => x
  | x :: xs => RatQ.maxQ x (maxListRat xs)

private def minListRat : List RatQ → RatQ
  | [] => RatQ.one
  | [x] => x
  | x :: xs => RatQ.minQ x (minListRat xs)

private def buildF2 : List String :=
  let specs : List (String × List (Int × Nat) × Int × Nat) := [
    ("F2_01", [(1, 100), (1, 50), (1, 20)], 1, 10),
    ("F2_02", [(1, 20), (1, 20)], 1, 20),
    ("F2_03", [(0, 1), (1, 100), (3, 100)], 1, 20),
    ("F2_04", [(1, 10), (1, 10), (1, 10)], 1, 10),
    ("F2_05", [(1, 40), (3, 80), (1, 20)], 1, 10),
    ("F2_06", [(1, 50), (1, 25)], 1, 20),
    ("F2_07", [(0, 1), (0, 1), (1, 10)], 1, 10),
    ("F2_08", [(1, 30), (2, 30), (3, 30)], 1, 10),
    ("F2_09", [(1, 200), (1, 100), (1, 50), (1, 25)], 1, 20),
    ("F2_10", [(0, 1), (1, 1)], 1, 10),
    ("F2_11", [(1, 100), (1, 5)], 1, 10),
    ("F2_12", [(1, 50), (1, 50), (11, 100)], 1, 10),
    ("F2_13", [(0, 1), (3, 20), (1, 100)], 1, 10),
    ("F2_14", [(1, 20), (1, 4)], 1, 20),
    ("F2_15", [(1, 100), (1, 2), (1, 100)], 1, 10),
    ("F2_16", [(1, 10), (1, 5)], 1, 10),
    ("F2_17", [(0, 1), (1, 3), (2, 3)], 1, 5),
    ("F2_18", [(1, 1000), (1, 100), (3, 10)], 1, 5)
  ]
  specs.map fun (vid, ps, un, ud) =>
    let pList := ps.map (fun (n, d) => mkQPos n d)
    let u := mkQPos un ud
    let pMax := maxListRat pList
    let pMin := minListRat pList
    let ok := RatQ.bleRat pMax u
    let buggyMinRej := RatQ.bleRat pMin u
    let params := jObj [jField "p_risks" (jRatList pList), jField "u" (jRat u)]
    let out := jObj [
      jField "max_reject" (jBool ok),
      jField "p_max" (jRat pMax),
      jField "p_min" (jRat pMin),
      jField "buggy_min_reject" (jBool buggyMinRej)
    ]
    mkVec vid "F2_multirisk_max_pvalue" ok params out

/-! ### Family 3 (18): Hoeffding-Bentkus Clamped Pinsker KL & Rational Upper Bound (`LT03`, `W3`) -/
private def buildF3 : List String :=
  let specs : List (String × Nat × Int × Nat × Int × Nat × Int × Nat) := [
    ("F3_01", 200, 0, 1,   1, 5,  1, 10),
    ("F3_02", 500, 1, 20,  1, 5,  1, 10),
    ("F3_03", 1000, 1, 20, 3, 20, 1, 10),
    ("F3_04", 300, 0, 1,   1, 4,  1, 20),
    ("F3_05", 400, 1, 10,  3, 10, 1, 20),
    ("F3_06", 100, 0, 1,   3, 10, 1, 10),
    ("F3_07", 800, 1, 20,  1, 4,  1, 50),
    ("F3_08", 250, 1, 50,  1, 4,  1, 10),
    ("F3_09", 600, 1, 10,  7, 20, 1, 50),
    ("F3_10", 100, 9, 10,  1, 10, 1, 10),
    ("F3_11", 500, 1, 5,   1, 5,  1, 10),
    ("F3_12", 500, 1, 4,   1, 5,  1, 10),
    ("F3_13", 50,  1, 10,  1, 5,  1, 10),
    ("F3_14", 20,  0, 1,   1, 10, 1, 10),
    ("F3_15", 100, 3, 20,  1, 5,  1, 10),
    ("F3_16", 200, 1, 2,   1, 10, 1, 20),
    ("F3_17", 400, 3, 10,  1, 5,  1, 10),
    ("F3_18", 10,  1, 20,  1, 5,  1, 20)
  ]
  specs.map fun (vid, n, rn, rd, an, ad, dn, dd) =>
    let rHat := mkQPos rn rd
    let a := mkQPos an ad
    let d := mkQPos dn dd
    let clamped := clampedEmpRisk rHat a
    let kl := hbPinskerLower rHat a
    let klBug := hbUnclampedPinsker rHat a
    let pUp := hbHoeffdingRatUpper n rHat a
    let ok := RatQ.bleRat pUp d
    let params := jObj [jField "n" (jNat n), jField "r_hat" (jRat rHat), jField "alpha" (jRat a), jField "delta" (jRat d)]
    let out := jObj [
      jField "reject" (jBool ok),
      jField "clamped_risk" (jRat clamped),
      jField "pinsker_kl" (jRat kl),
      jField "unclamped_kl" (jRat klBug),
      jField "p_hoeffding_upper" (jRat pUp)
    ]
    mkVec vid "F3_hb_clamped_kl" ok params out

/-! ### Family 4 (18): Uniform Self-Normalized UCB & Optimal Threshold (`LT04`, `W4`) -/
private def buildF4 : List String :=
  -- Exact rational squares: (rHat, t, s2, alpha) where s2 is exact rational witness
  let specs : List (String × Int × Nat × Int × Nat × Int × Nat × Int × Nat) := [
    ("F4_01", 1, 20, 1, 10, 1, 4,  1, 10),
    ("F4_02", 0, 1,  1, 10, 1, 20, 1, 10),
    ("F4_03", 1, 10, 1, 10, 1, 2,  1, 5),
    ("F4_04", 1, 25, 1, 20, 1, 5,  1, 10),
    ("F4_05", 3, 50, 1, 10, 3, 10, 1, 10),
    ("F4_06", 1, 10, 1, 5,  1, 4,  1, 5),
    ("F4_07", 0, 1,  1, 5,  1, 10, 1, 10),
    ("F4_08", 1, 20, 1, 20, 1, 4,  1, 10),
    ("F4_09", 3, 20, 1, 10, 2, 5,  1, 5),
    ("F4_10", 9, 100, 1, 5, 2, 5,  1, 10),
    ("F4_11", 1, 10, 1, 10, 1, 2,  1, 10),
    ("F4_12", 1, 5,  1, 10, 1, 2,  1, 5),
    ("F4_13", 3, 20, 1, 5,  1, 2,  1, 5),
    ("F4_14", 1, 10, 1, 4,  1, 2,  1, 5),
    ("F4_15", 2, 25, 1, 5,  3, 10, 1, 10),
    ("F4_16", 1, 5,  1, 5,  3, 5,  1, 4),
    ("F4_17", 1, 20, 1, 2,  1, 2,  1, 5),
    ("F4_18", 9, 100, 1, 10, 1, 2, 1, 10)
  ]
  specs.map fun (vid, rn, rd, tn, td, sn, sd, an, ad) =>
    let rHat := mkQPos rn rd
    let t := mkQPos tn td
    let s2 := mkQPos sn sd
    let a := mkQPos an ad
    let ucb := uniformUcbValue rHat t s2
    let ok := RatQ.bleRat ucb a
    let naiveOk := RatQ.bleRat rHat a
    let params := jObj [jField "r_hat" (jRat rHat), jField "t" (jRat t), jField "s2" (jRat s2), jField "alpha" (jRat a)]
    let out := jObj [jField "ucb_cert" (jBool ok), jField "ucb_value" (jRat ucb), jField "naive_emp_ok" (jBool naiveOk)]
    mkVec vid "F4_uniform_ucb" ok params out

/-! ### Family 5 (18): Bonferroni FWER Control (`LT05`, `W5`) -/
private def bonfRejList (ps : List RatQ) (delta : RatQ) : List Bool :=
  let n := ps.length
  if h : 0 < n then
    let thr := RatQ.divPos delta (RatQ.ofNat n) (by
      show (0 : Int) * 1 < (n : Int) * 1
      rw [Int.zero_mul, Int.mul_one]
      exact Int.ofNat_lt.mpr h)
    ps.map (fun p => RatQ.bleRat p thr)
  else []

private def buildF5 : List String :=
  let specs : List (String × List (Int × Nat) × Int × Nat) := [
    ("F5_01", [(1, 50), (1, 10), (1, 2)], 1, 10),
    ("F5_02", [(1, 100), (1, 40), (1, 40), (1, 2)], 1, 10),
    ("F5_03", [(1, 20), (1, 20)], 1, 10),
    ("F5_04", [(0, 1), (1, 1), (1, 1)], 1, 20),
    ("F5_05", [(1, 30), (1, 30), (1, 30)], 1, 10),
    ("F5_06", [(1, 100), (1, 100), (1, 100), (1, 100), (1, 100)], 1, 20),
    ("F5_07", [(1, 15), (1, 2), (1, 2)], 1, 5),
    ("F5_08", [(1, 80), (1, 10), (1, 10), (1, 10)], 1, 20),
    ("F5_09", [(1, 10), (1, 2)], 1, 5),
    ("F5_10", [(1, 20), (1, 20), (1, 20)], 1, 10),
    ("F5_11", [(1, 10), (1, 10), (1, 10)], 1, 5),
    ("F5_12", [(1, 15), (1, 15)], 1, 10),
    ("F5_13", [(1, 25), (1, 25), (1, 25), (1, 25)], 1, 10),
    ("F5_14", [(1, 10), (1, 5), (1, 2)], 1, 10),
    ("F5_15", [(3, 100), (3, 100), (3, 100), (3, 100)], 1, 10),
    ("F5_16", [(1, 12), (1, 12), (1, 12)], 1, 5),
    ("F5_17", [(1, 40), (1, 40), (1, 40), (1, 40), (1, 40)], 1, 10),
    ("F5_18", [(1, 8), (1, 8)], 1, 5)
  ]
  specs.map fun (vid, ps, dn, dd) =>
    let pList := ps.map (fun (n, d) => mkQPos n d)
    let d := mkQPos dn dd
    let rejs := bonfRejList pList d
    let anyRej := rejs.any id
    let rejIndices := (List.range rejs.length).filter (fun idx => rejs.getD idx false)
    let params := jObj [jField "p_values" (jRatList pList), jField "delta" (jRat d)]
    let out := jObj [jField "any_rejected" (jBool anyRej), jField "rejected_indices" (jNatList rejIndices)]
    mkVec vid "F5_bonferroni" anyRej params out

/-! ### Family 6 (18): Single- & Multi-Start Fixed Sequence Testing (`LT06`, `W6`) -/
private def fsChainRun (ps : List RatQ) (thr : RatQ) (start : Nat) : List Nat :=
  let rec go (idx fuel : Nat) (acc : List Nat) : List Nat :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      if idx < ps.length then
        if RatQ.bleRat (ps.getD idx RatQ.one) thr then
          go (idx + 1) fuel' (idx :: acc)
        else acc.reverse
      else acc.reverse
  go start ps.length []

private def multiStartRun (ps : List RatQ) (delta : RatQ) (starts : List Nat) : List Nat :=
  let k := starts.length
  if h : 0 < k then
    let thr := RatQ.divPos delta (RatQ.ofNat k) (by
      show (0 : Int) * 1 < (k : Int) * 1
      rw [Int.zero_mul, Int.mul_one]
      exact Int.ofNat_lt.mpr h)
    let allHits := starts.flatMap (fun s => fsChainRun ps thr s)
    (List.range ps.length).filter (fun idx => allHits.any (fun h => h == idx))
  else []

private def buildF6 : List String :=
  let specs : List (String × List (Int × Nat) × Int × Nat × List Nat) := [
    ("F6_01", [(1, 20), (1, 20), (1, 2), (1, 20)], 1, 10, [0]),
    ("F6_02", [(1, 10), (1, 10), (1, 10)], 1, 10, [0]),
    ("F6_03", [(1, 2), (1, 20), (1, 20), (1, 2)], 1, 10, [0, 1]),
    ("F6_04", [(1, 2), (1, 2), (1, 20), (1, 20)], 1, 10, [0, 2]),
    ("F6_05", [(1, 20), (1, 2), (1, 20), (1, 20)], 1, 10, [0, 2]),
    ("F6_06", [(0, 1), (1, 10), (1, 2)], 1, 10, [0]),
    ("F6_07", [(1, 30), (1, 30), (1, 2), (1, 30), (1, 30)], 1, 10, [0, 2, 3]),
    ("F6_08", [(1, 5), (1, 5), (1, 5), (1, 2)], 1, 5, [0]),
    ("F6_09", [(1, 2), (1, 10), (1, 10)], 1, 5, [0, 1]),
    ("F6_10", [(1, 2), (1, 20), (1, 20)], 1, 10, [0]),
    ("F6_11", [(1, 5), (1, 100), (1, 100)], 1, 10, [0]),
    ("F6_12", [(1, 15), (1, 15), (1, 15)], 1, 10, [0, 1]),
    ("F6_13", [(1, 2), (1, 2), (1, 2)], 1, 10, [0, 1, 2]),
    ("F6_14", [(1, 10), (1, 10), (1, 10)], 1, 10, [0, 2]),
    ("F6_15", [(1, 4), (1, 100), (1, 100), (1, 100)], 1, 5, [0]),
    ("F6_16", [(1, 20), (1, 20), (1, 20)], 1, 10, [0, 1, 2]),
    ("F6_17", [(1, 2), (1, 10), (1, 2)], 1, 10, [0, 2]),
    ("F6_18", [(3, 20), (1, 100), (1, 100)], 1, 10, [0])
  ]
  specs.map fun (vid, ps, dn, dd, starts) =>
    let pList := ps.map (fun (n, d) => mkQPos n d)
    let d := mkQPos dn dd
    let rejs := multiStartRun pList d starts
    let anyRej := !rejs.isEmpty
    let params := jObj [jField "p_values" (jRatList pList), jField "delta" (jRat d), jField "starts" (jNatList starts)]
    let out := jObj [jField "any_rejected" (jBool anyRej), jField "rejected_indices" (jNatList rejs)]
    mkVec vid "F6_fixed_sequence" anyRej params out

/-! ### Family 7 (18): Bretz SGT 3-Node Step Update & Budget Conservation (`LT07`, `W7`) -/
private def buildF7 : List String :=
  -- (a0, a1, a2, g01, g02, g10, g12, g20, g21, delta) — rejects node 0
  let specs : List (String × (Int × Nat) × (Int × Nat) × (Int × Nat) ×
                    (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)) := [
    ("F7_01", (1, 10), (0, 1),  (0, 1),  (1, 2), (1, 2), (0, 1), (1, 1), (0, 1), (1, 1), (1, 10)),
    ("F7_02", (1, 20), (1, 20), (0, 1),  (1, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (1, 10)),
    ("F7_03", (1, 30), (1, 30), (1, 30), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 10)),
    ("F7_04", (1, 10), (0, 1),  (0, 1),  (1, 3), (2, 3), (1, 2), (1, 2), (1, 4), (3, 4), (1, 10)),
    ("F7_05", (1, 20), (1, 40), (1, 40), (1, 4), (1, 4), (1, 3), (1, 3), (1, 3), (1, 3), (1, 10)),
    ("F7_06", (1, 10), (1, 10), (0, 1),  (0, 1), (1, 1), (1, 2), (1, 2), (0, 1), (1, 1), (1, 5)),
    ("F7_07", (1, 25), (1, 25), (1, 50), (3, 5), (2, 5), (1, 4), (3, 4), (1, 2), (1, 2), (1, 10)),
    ("F7_08", (1, 10), (0, 1),  (0, 1),  (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 10)),
    ("F7_09", (1, 15), (1, 30), (0, 1),  (2, 5), (3, 5), (1, 5), (4, 5), (2, 5), (3, 5), (1, 10)),
    -- Reject / over-stochastic cases (row0 sum > 1 => post budget > delta or row sum > 1)
    ("F7_10", (1, 10), (0, 1),  (0, 1),  (3, 4), (3, 4), (0, 1), (1, 1), (0, 1), (1, 1), (1, 10)),
    ("F7_11", (1, 10), (0, 1),  (0, 1),  (1, 1), (1, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 10)),
    ("F7_12", (1, 20), (1, 20), (0, 1),  (3, 5), (3, 5), (0, 1), (1, 1), (0, 1), (1, 1), (1, 10)),
    ("F7_13", (1, 10), (0, 1),  (0, 1),  (2, 3), (2, 3), (1, 2), (1, 2), (1, 2), (1, 2), (1, 10)),
    ("F7_14", (1, 5),  (0, 1),  (0, 1),  (4, 5), (2, 5), (0, 1), (1, 1), (0, 1), (1, 1), (1, 5)),
    ("F7_15", (1, 30), (1, 30), (1, 30), (3, 4), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 10)),
    ("F7_16", (1, 10), (0, 1),  (0, 1),  (1, 1), (1, 10), (0, 1), (1, 1), (0, 1), (1, 1), (1, 10)),
    ("F7_17", (1, 20), (1, 40), (1, 40), (7, 10), (7, 10), (1, 4), (3, 4), (1, 4), (3, 4), (1, 10)),
    ("F7_18", (1, 10), (1, 20), (1, 20), (3, 5), (3, 5), (1, 2), (1, 2), (1, 2), (1, 2), (1, 5))
  ]
  specs.map fun (vid, a0p, a1p, a2p, g01p, g02p, g10p, g12p, g20p, g21p, dp) =>
    let a0 := mkQPos a0p.1 a0p.2; let a1 := mkQPos a1p.1 a1p.2; let a2 := mkQPos a2p.1 a2p.2
    let g01 := mkQPos g01p.1 g01p.2; let g02 := mkQPos g02p.1 g02p.2
    let g10 := mkQPos g10p.1 g10p.2; let g12 := mkQPos g12p.1 g12p.2
    let g20 := mkQPos g20p.1 g20p.2; let g21 := mkQPos g21p.1 g21p.2
    let d := mkQPos dp.1 dp.2
    let st0 : SgtState 3 := {
      active := fun _ => true
      alpha := fun i => match i.val with | 0 => a0 | 1 => a1 | _ => a2
      G := fun k j => match k.val, j.val with
        | 0, 1 => g01 | 0, 2 => g02
        | 1, 0 => g10 | 1, 2 => g12
        | 2, 0 => g20 | 2, 1 => g21
        | _, _ => RatQ.zero
    }
    let st1 := sgtStepState st0 ⟨0, by decide⟩
    let a1' := st1.alpha ⟨1, by decide⟩
    let a2' := st1.alpha ⟨2, by decide⟩
    let g12' := st1.G ⟨1, by decide⟩ ⟨2, by decide⟩
    let g21' := st1.G ⟨2, by decide⟩ ⟨1, by decide⟩
    let budPost := RatQ.add a1' a2'
    let ok := RatQ.bleRat (RatQ.add g01 g02) RatQ.one && RatQ.bleRat budPost d &&
              RatQ.bleRat g12' RatQ.one && RatQ.bleRat g21' RatQ.one
    let params := jObj [
      jField "alphas" (jRatList [a0, a1, a2]),
      jField "edges" (jRatList [g01, g02, g10, g12, g20, g21]),
      jField "delta" (jRat d)
    ]
    let out := jObj [
      jField "sgt_valid" (jBool ok),
      jField "alpha_post" (jRatList [a1', a2']),
      jField "g12_post" (jRat g12'),
      jField "g21_post" (jRat g21'),
      jField "budget_post" (jRat budPost)
    ]
    mkVec vid "F7_sgt_bretz_step" ok params out

/-! ### Family 8 (18): Hamming Balanced Inflow vs. Naive Half-Split & Dual-TCB (`LT08`, `LT10`, `W8`) -/
private def buildF8 : List String :=
  -- mode = "hamming" (9 accept) vs "naive_half" / "dual_tcb_fail" (9 reject)
  let hamSpecs : List (String × Nat × Nat × Nat) := [
    ("F8_01", 4, 1, 1),
    ("F8_02", 4, 1, 2),
    ("F8_03", 4, 2, 1),
    ("F8_04", 4, 1, 3),
    ("F8_05", 4, 2, 2),
    ("F8_06", 4, 3, 1),
    ("F8_07", 5, 2, 3),
    ("F8_08", 6, 3, 3),
    ("F8_09", 6, 2, 4)
  ]
  let badSpecs : List (String × Nat × Nat × Nat) := [
    ("F8_10", 4, 1, 3),
    ("F8_11", 4, 2, 2),
    ("F8_12", 4, 3, 1),
    ("F8_13", 5, 1, 4),
    ("F8_14", 5, 2, 3),
    ("F8_15", 5, 3, 2),
    ("F8_16", 6, 2, 4),
    ("F8_17", 6, 3, 3),
    ("F8_18", 6, 1, 5)
  ]
  let goodVecs := hamSpecs.map fun (vid, N, i, j) =>
    let inf := hammingInflow N i j
    let denom := i + j - 1
    let ok := RatQ.beqRat (RatQ.mul inf (RatQ.ofNat denom)) RatQ.one
    let params := jObj [jField "mode" (jStr "hamming"), jField "N" (jNat N), jField "i" (jNat i), jField "j" (jNat j)]
    let out := jObj [jField "balanced" (jBool ok), jField "inflow" (jRat inf), jField "target_inv_denom" (jNat denom)]
    mkVec vid "F8_hamming_inflow" ok params out
  let badVecs := badSpecs.map fun (vid, N, i, j) =>
    let inf := naiveHalfSplitInflow i j
    let denom := i + j - 1
    let ok := RatQ.beqRat (RatQ.mul inf (RatQ.ofNat denom)) RatQ.one
    let params := jObj [jField "mode" (jStr "naive_half"), jField "N" (jNat N), jField "i" (jNat i), jField "j" (jNat j)]
    let out := jObj [jField "balanced" (jBool ok), jField "inflow" (jRat inf), jField "target_inv_denom" (jNat denom)]
    mkVec vid "F8_hamming_inflow" ok params out
  goodVecs ++ badVecs

private def renderAllVectors : String :=
  let all := buildF1 ++ buildF2 ++ buildF3 ++ buildF4 ++ buildF5 ++ buildF6 ++ buildF7 ++ buildF8
  let body := jObj [
    jField "schema_version" (jStr "lttriskcert.golden_vectors.v1"),
    jField "paper" (jStr "arXiv:2110.01052"),
    jField "total_vectors" (jNat all.length),
    jField "families" (jNat 8),
    jField "vectors" (renderJsonArray all)
  ]
  body ++ "\n"

def main (args : List String) : IO Unit := do
  let payload := renderAllVectors
  if args.any (fun a => a == "--stdout") then
    IO.print payload
  else
    IO.FS.writeFile "../artifacts/golden_vectors.json" payload
    IO.println s!"Wrote ../artifacts/golden_vectors.json (144 vectors)"
