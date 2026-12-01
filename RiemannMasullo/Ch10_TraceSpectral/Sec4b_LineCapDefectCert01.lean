module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `25 / 8 ≤ s ≤ 13 / 4`: interval 1 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [-7/16, -3/8]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = -12075/32768`, `χ`, `f`, `f₀₀`
(basis `FULL`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 1 of `cert_K8.json`. -/
private def lcChi_01 : List Piece :=
  [⟨-2, 0, [(-1025685 / 524288), (-35200743 / 1048576), (-50312415 / 262144),
      (-1129734355 / 2097152), (-883354675 / 1048576), (-6454472031 / 8388608),
      (-3419819865 / 8388608), (-973268439 / 8388608), (-230044815 / 16777216)]⟩,
   ⟨0, 1, [36191 / 8192, (-32486027 / 524288), 810396087 / 2097152, (-2610962435 / 2097152),
      4657149035 / 2097152, (-19035380385 / 8388608), 22009909845 / 16777216,
      (-6693044787 / 16777216), 3329256645 / 67108864]⟩,
   ⟨1, 2, [(-311177 / 16384), (-20212139 / 524288), 810396087 / 2097152,
      (-2610962435 / 2097152), 4657149035 / 2097152, (-19035380385 / 8388608),
      22009909845 / 16777216, (-6693044787 / 16777216), 3329256645 / 67108864]⟩]

/-- `f` of interval 1 of `cert_K8.json`. -/
private def lcF_01 : List Piece :=
  [⟨-2, 0, [(-14203625 / 1048576), (-41339903 / 262144), (-1699718691 / 2097152),
      (-4460032945 / 2097152), (-6566246855 / 2097152), (-22597292277 / 8388608),
      (-5627889267 / 4194304), (-750245925 / 2097152), (-661305645 / 16777216)]⟩,
   ⟨0, 1, [5168457 / 524288, (-166959307 / 1048576), 1998847161 / 2097152,
      (-5969971675 / 2097152), 39737381985 / 8388608, (-38328574221 / 8388608),
      21213161739 / 8388608, (-12487325565 / 16777216), 12114370125 / 134217728]⟩,
   ⟨1, 2, [(-2058545 / 524288), (-152505303 / 1048576), 1998847161 / 2097152,
      (-5969971675 / 2097152), 39737381985 / 8388608, (-38328574221 / 8388608),
      21213161739 / 8388608, (-12487325565 / 16777216), 12114370125 / 134217728]⟩]

/-- `f₀₀` of interval 1 of `cert_K8.json`. -/
private def lcG_01 : List Piece :=
  [⟨-2, 0, [(-2101747 / 1048576), (-2877461 / 524288), 20239713 / 2097152,
      222400255 / 2097152, 2345813295 / 8388608, 748226493 / 2097152,
      2034541047 / 8388608, 707461755 / 8388608, 1583698545 / 134217728]⟩,
   ⟨0, 1, [(-4054871 / 2097152), 1544383 / 524288, 35567541 / 1048576,
      (-428638505 / 2097152), 4031059655 / 8388608, (-4853822463 / 8388608),
      788897571 / 2097152, (-1054817907 / 8388608), 284729445 / 16777216]⟩,
   ⟨1, 2, [(-9437307 / 2097152), 361249 / 65536, 35567541 / 1048576, (-428638505 / 2097152),
      4031059655 / 8388608, (-4853822463 / 8388608), 788897571 / 2097152,
      (-1054817907 / 8388608), 284729445 / 16777216]⟩]

/-- The closed form `P(-7/16)` of interval 1 is at most its claim. -/
private theorem lcPa_01 :
    closedForm (psiPieces (-12075 / 32768)) 1 (-(-7 / 16)) ≤ ((1393527401 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 2 2 cb_encl_25_8 (by decide +kernel)

/-- The closed form `P(-3/8)` of interval 1 is at most its claim. -/
private theorem lcPb_01 :
    closedForm (psiPieces (-12075 / 32768)) 1 (-(-3 / 8)) ≤ ((757384679 / 1250000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 2 4 cb_encl_13_4 (by decide +kernel)

/-- The closed form `R(-7/16)` of interval 1 is at most its claim. -/
private theorem lcRa_01 :
    closedForm lcChi_01 8 (-7 / 16) ≤ ((5116489677 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 14 cb_encl_151_8 (by decide +kernel)

/-- The closed form `R(-3/8)` of interval 1 is at most its claim. -/
private theorem lcRb_01 :
    closedForm lcChi_01 8 (-3 / 8) ≤ ((6007911993 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 12 cb_encl_75_4 (by decide +kernel)

/-- The closed form `N(-7/16)` of interval 1 is at most its claim. -/
private theorem lcNa_01 :
    closedForm lcF_01 8 (-7 / 16) ≤ ((25243686351 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 14 cb_encl_151_8 (by decide +kernel)

/-- The closed form `N(-3/8)` of interval 1 is at most its claim. -/
private theorem lcNb_01 :
    closedForm lcF_01 8 (-3 / 8) ≤ ((3655294941 / 1250000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 12 cb_encl_75_4 (by decide +kernel)

/-- The closed form `N0(-7/16)` of interval 1 is at most its claim. -/
private theorem lcN0a_01 :
    closedForm lcG_01 8 (-7 / 16) ≤ ((16913331229 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 14 cb_encl_151_8 (by decide +kernel)

/-- The closed form `N0(-3/8)` of interval 1 is at most its claim. -/
private theorem lcN0b_01 :
    closedForm lcG_01 8 (-3 / 8) ≤ ((3636690401 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 12 cb_encl_75_4 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `25 / 8 ≤ s ≤ 13 / 4` with `3 < s ≤ 5`
(interval 1 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 1 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert01 (s : ℝ) (hsa : 25 / 8 ≤ s) (hsb : s ≤ 13 / 4) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (-12075 / 32768)) (χ := lcChi_01) (f := lcF_01) (f00 := lcG_01)
    (δa := (-7 / 16)) (δb := (-3 / 8))
    (Pa := 1393527401 / 2000000000)
    (Pb := 757384679 / 1250000000)
    (Ra := 5116489677 / 10000000000)
    (Rb := 6007911993 / 10000000000)
    (Na := 25243686351 / 10000000000)
    (Nb := 3655294941 / 1250000000)
    (N0a := 16913331229 / 10000000000)
    (N0b := 3636690401 / 2000000000)
    (D := 141980694425453 / 983040000000000) (N := 3655294941 / 1250000000)
    (N₀ := 3636690401 / 2000000000) (Ec := 13 / 8) (η₀ := 25 / 256)
    (L := 273 / 5000) (F := 2943 / 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun h ↦ absurd h (by norm_num))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_01 (by decide +kernel) lcPb_01
    (by decide +kernel) lcRa_01 (by decide +kernel) lcRb_01
    (by decide +kernel) lcNa_01 (by decide +kernel) lcNb_01
    (by decide +kernel) lcN0a_01 (by decide +kernel) lcN0b_01
    0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
