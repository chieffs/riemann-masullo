module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `39 / 8 ≤ s ≤ 79 / 16`: interval 9 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [7/16, 15/32]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = 167/65536`, `χ`, `f`, `f₀₀`
(basis `C2`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 9 of `cert_K8.json`. -/
private def lcChi_09 : List Piece :=
  [⟨-2, 0, [64969 / 1048576, 1249705 / 2097152, 2549283 / 1048576, 24439945 / 4194304,
      4330375 / 524288, 57990303 / 8388608, 56170653 / 16777216, 3628053 / 4194304,
      12335895 / 134217728]⟩,
   ⟨0, 1, [64969 / 1048576, 1733197 / 2097152, (-13462803 / 2097152), 88513905 / 4194304,
      (-168738465 / 4194304), 368038251 / 8388608, (-14001141 / 524288),
      35459853 / 4194304, (-145862145 / 134217728)]⟩,
   ⟨1, 2, [9441 / 1048576, 1844253 / 2097152, (-13462803 / 2097152), 88513905 / 4194304,
      (-168738465 / 4194304), 368038251 / 8388608, (-14001141 / 524288),
      35459853 / 4194304, (-145862145 / 134217728)]⟩]

/-- `f` of interval 9 of `cert_K8.json`. -/
private def lcF_09 : List Piece :=
  [⟨-2, 0, [(-803727 / 524288), 14936655 / 1048576, 47223141 / 1048576, 91641185 / 2097152,
      (-242029235 / 8388608), (-455316561 / 4194304), (-104835885 / 1048576),
      (-338048997 / 8388608), (-824304195 / 134217728)]⟩,
   ⟨0, 1, [(-803727 / 524288), 37048991 / 2097152, (-304342359 / 4194304),
      393250295 / 2097152, (-2438563645 / 8388608), 2233925127 / 8388608,
      (-2364838707 / 16777216), 667701177 / 16777216, (-622129365 / 134217728)]⟩,
   ⟨1, 2, [(-234505 / 262144), 35710123 / 2097152, (-304342359 / 4194304),
      393250295 / 2097152, (-2438563645 / 8388608), 2233925127 / 8388608,
      (-2364838707 / 16777216), 667701177 / 16777216, (-622129365 / 134217728)]⟩]

/-- `f₀₀` of interval 9 of `cert_K8.json`. -/
private def lcG_09 : List Piece :=
  [⟨-2, 0, [(-804089 / 524288), (-864409 / 524288), (-26594493 / 2097152),
      (-138955235 / 2097152), (-307396285 / 2097152), (-1440814221 / 8388608),
      (-1856891421 / 16777216), (-620234901 / 16777216), (-335720385 / 67108864)]⟩,
   ⟨0, 1, [(-804089 / 524288), 3913687 / 2097152, (-67136199 / 4194304), 87048025 / 1048576,
      (-776421275 / 4194304), 910827981 / 4194304, (-2330581407 / 16777216),
      96111873 / 2097152, (-410096115 / 67108864)]⟩,
   ⟨1, 2, [(-83267 / 131072), 2029603 / 2097152, (-67136199 / 4194304), 87048025 / 1048576,
      (-776421275 / 4194304), 910827981 / 4194304, (-2330581407 / 16777216),
      96111873 / 2097152, (-410096115 / 67108864)]⟩]

/-- The closed form `P(7/16)` of interval 9 is at most its claim. -/
private theorem lcPa_09 :
    closedForm (psiPieces (167 / 65536)) 1 (-(7 / 16)) ≤ ((54047209 / 1000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 14 cb_encl_39_8 (by decide +kernel)

/-- The closed form `P(15/32)` of interval 9 is at most its claim. -/
private theorem lcPb_09 :
    closedForm (psiPieces (167 / 65536)) 1 (-(15 / 32)) ≤ ((125790063 / 2500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 15 cb_encl_79_16 (by decide +kernel)

/-- The closed form `R(7/16)` of interval 9 is at most its claim. -/
private theorem lcRa_09 :
    closedForm lcChi_09 8 (7 / 16) ≤ ((391853991 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 2 cb_encl_137_8 (by decide +kernel)

/-- The closed form `R(15/32)` of interval 9 is at most its claim. -/
private theorem lcRb_09 :
    closedForm lcChi_09 8 (15 / 32) ≤ ((429751697 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 1 cb_encl_273_16 (by decide +kernel)

/-- The closed form `N(7/16)` of interval 9 is at most its claim. -/
private theorem lcNa_09 :
    closedForm lcF_09 8 (7 / 16) ≤ ((187277034501 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 2 cb_encl_137_8 (by decide +kernel)

/-- The closed form `N(15/32)` of interval 9 is at most its claim. -/
private theorem lcNb_09 :
    closedForm lcF_09 8 (15 / 32) ≤ ((100202346559 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 1 cb_encl_273_16 (by decide +kernel)

/-- The closed form `N0(7/16)` of interval 9 is at most its claim. -/
private theorem lcN0a_09 :
    closedForm lcG_09 8 (7 / 16) ≤ ((3198511197 / 500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 2 cb_encl_137_8 (by decide +kernel)

/-- The closed form `N0(15/32)` of interval 9 is at most its claim. -/
private theorem lcN0b_09 :
    closedForm lcG_09 8 (15 / 32) ≤ ((3384831277 / 500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 1 cb_encl_273_16 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `39 / 8 ≤ s ≤ 79 / 16` with `3 < s ≤ 5`
(interval 9 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 9 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert09 (s : ℝ) (hsa : 39 / 8 ≤ s) (hsb : s ≤ 79 / 16) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (167 / 65536)) (χ := lcChi_09) (f := lcF_09) (f00 := lcG_09)
    (δa := (7 / 16)) (δb := (15 / 32))
    (Pa := 54047209 / 1000000000)
    (Pb := 125790063 / 2500000000)
    (Ra := 391853991 / 10000000000)
    (Rb := 429751697 / 10000000000)
    (Na := 187277034501 / 10000000000)
    (Nb := 100202346559 / 5000000000)
    (N0a := 3198511197 / 500000000)
    (N0b := 3384831277 / 500000000)
    (D := 18332239578367 / 1966080000000000) (N := 100202346559 / 5000000000)
    (N₀ := 3384831277 / 500000000) (Ec := 174567 / 50000) (η₀ := 155 / 1024)
    (L := 81 / 5000) (F := 171 / 1250)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ ↦ by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_09 (by decide +kernel) lcPb_09
    (by decide +kernel) lcRa_09 (by decide +kernel) lcRb_09
    (by decide +kernel) lcNa_09 (by decide +kernel) lcNb_09
    (by decide +kernel) lcN0a_09 (by decide +kernel) lcN0b_09
    8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
