module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `23 / 8 ≤ s ≤ 25 / 8`: interval 0 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [-9/16, -7/16]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = -1/2`, `χ`, `f`, `f₀₀`
(basis `FULL`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 0 of `cert_K8.json`. -/
private def lcChi_00 : List Piece :=
  [⟨-2, 0, [(-1156463 / 524288), (-19992871 / 524288), (-458683167 / 2097152),
      (-1289309765 / 2097152), (-4036194995 / 4194304), (-7378505127 / 8388608),
      (-7824536181 / 16777216), (-2228480397 / 16777216), (-2108511405 / 134217728)]⟩,
   ⟨0, 1, [5222919 / 1048576, (-37759413 / 524288), 475355319 / 1048576,
      (-1536343155 / 1048576), 1372840245 / 524288, (-22472200989 / 8388608),
      6500698281 / 4194304, (-3955320369 / 8388608), 7871607315 / 134217728]⟩,
   ⟨1, 2, [(-23259573 / 1048576), (-23518167 / 524288), 475355319 / 1048576,
      (-1536343155 / 1048576), 1372840245 / 524288, (-22472200989 / 8388608),
      6500698281 / 4194304, (-3955320369 / 8388608), 7871607315 / 134217728]⟩]

/-- `f` of interval 0 of `cert_K8.json`. -/
private def lcF_00 : List Piece :=
  [⟨-2, 0, [(-7609309 / 524288), (-182198353 / 1048576), (-470727309 / 524288),
      (-309358865 / 131072), (-7296794785 / 2097152), (-12572072037 / 4194304),
      (-12542565189 / 8388608), (-6699321057 / 16777216), (-2958356115 / 67108864)]⟩,
   ⟨0, 1, [22430755 / 2097152, (-183605313 / 1048576), 2208259455 / 2097152,
      (-1652909065 / 524288), 44081620695 / 8388608, (-21286959183 / 4194304),
      47176644207 / 16777216, (-6949381725 / 8388608), 13495449825 / 134217728]⟩,
   ⟨1, 2, [(-9838649 / 2097152), (-167470611 / 1048576), 2208259455 / 2097152,
      (-1652909065 / 524288), 44081620695 / 8388608, (-21286959183 / 4194304),
      47176644207 / 16777216, (-6949381725 / 8388608), 13495449825 / 134217728]⟩]

/-- `f₀₀` of interval 0 of `cert_K8.json`. -/
private def lcG_00 : List Piece :=
  [⟨-2, 0, [(-2194367 / 1048576), (-3376241 / 524288), 16147737 / 2097152,
      229032085 / 2097152, 2492850955 / 8388608, 1610592669 / 4194304,
      1102517955 / 4194304, 770162679 / 8388608, 432348345 / 33554432]⟩,
   ⟨0, 1, [(-4221201 / 2097152), 3761919 / 1048576, 36511935 / 1048576, (-57367035 / 262144),
      4368524685 / 8388608, (-5290453791 / 8388608), 3451015029 / 8388608,
      (-36129951 / 262144), 312592995 / 16777216]⟩,
   ⟨1, 2, [(-10145277 / 2097152), 6723957 / 1048576, 36511935 / 1048576,
      (-57367035 / 262144), 4368524685 / 8388608, (-5290453791 / 8388608),
      3451015029 / 8388608, (-36129951 / 262144), 312592995 / 16777216]⟩]

/-- The closed form `P(-9/16)` of interval 0 is at most its claim. -/
private theorem lcPa_00 :
    closedForm (psiPieces (-1 / 2)) 1 (-(-9 / 16)) ≤ ((4760433117 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 1 14 cb_encl_23_8 (by decide +kernel)

/-- The closed form `P(-7/16)` of interval 0 is at most its claim. -/
private theorem lcPb_00 :
    closedForm (psiPieces (-1 / 2)) 1 (-(-7 / 16)) ≤ ((8244900473 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 2 2 cb_encl_25_8 (by decide +kernel)

/-- The closed form `R(-9/16)` of interval 0 is at most its claim. -/
private theorem lcRa_00 :
    closedForm lcChi_00 8 (-9 / 16) ≤ ((2187249751 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 18 2 cb_encl_153_8 (by decide +kernel)

/-- The closed form `R(-7/16)` of interval 0 is at most its claim. -/
private theorem lcRb_00 :
    closedForm lcChi_00 8 (-7 / 16) ≤ ((294578249 / 500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 14 cb_encl_151_8 (by decide +kernel)

/-- The closed form `N(-9/16)` of interval 0 is at most its claim. -/
private theorem lcNa_00 :
    closedForm lcF_00 8 (-9 / 16) ≤ ((19777042963 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 18 2 cb_encl_153_8 (by decide +kernel)

/-- The closed form `N(-7/16)` of interval 0 is at most its claim. -/
private theorem lcNb_00 :
    closedForm lcF_00 8 (-7 / 16) ≤ ((25239179801 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 14 cb_encl_151_8 (by decide +kernel)

/-- The closed form `N0(-9/16)` of interval 0 is at most its claim. -/
private theorem lcN0a_00 :
    closedForm lcG_00 8 (-9 / 16) ≤ ((2980764857 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 18 2 cb_encl_153_8 (by decide +kernel)

/-- The closed form `N0(-7/16)` of interval 0 is at most its claim. -/
private theorem lcN0b_00 :
    closedForm lcG_00 8 (-7 / 16) ≤ ((8456321661 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 14 cb_encl_151_8 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `23 / 8 ≤ s ≤ 25 / 8` with `3 < s ≤ 5`
(interval 0 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 0 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert00 (s : ℝ) (_hsa : 23 / 8 ≤ s) (hsb : s ≤ 25 / 8) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (-1 / 2)) (χ := lcChi_00) (f := lcF_00) (f00 := lcG_00)
    (δa := (-9 / 16)) (δb := (-7 / 16))
    (Pa := 4760433117 / 5000000000)
    (Pb := 8244900473 / 10000000000)
    (Ra := 2187249751 / 5000000000)
    (Rb := 294578249 / 500000000)
    (Na := 19777042963 / 10000000000)
    (Nb := 25239179801 / 10000000000)
    (N0a := 2980764857 / 2000000000)
    (N0b := 8456321661 / 5000000000)
    (D := 178186120630933 / 655360000000000) (N := 25239179801 / 10000000000)
    (N₀ := 8456321661 / 5000000000) (Ec := 25 / 16) (η₀ := 89 / 1024)
    (L := 429 / 10000) (F := 459 / 1250)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun h ↦ absurd h (by norm_num))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_00 (by decide +kernel) lcPb_00
    (by decide +kernel) lcRa_00 (by decide +kernel) lcRb_00
    (by decide +kernel) lcNa_00 (by decide +kernel) lcNb_00
    (by decide +kernel) lcN0a_00 (by decide +kernel) lcN0b_00
    0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
