module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `7 / 2 ≤ s ≤ 15 / 4`: interval 3 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [-1/4, -1/8]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = -375/4096`, `χ`, `f`, `f₀₀`
(basis `FULL`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 3 of `cert_K8.json`. -/
private def lcChi_03 : List Piece :=
  [⟨-2, 0, [(-233147 / 524288), (-1854589 / 262144), (-1282833 / 32768), (-56804925 / 524288),
      (-1409334325 / 8388608), (-1278151875 / 8388608), (-672575673 / 8388608),
      (-11879439 / 524288), (-356801445 / 134217728)]⟩,
   ⟨0, 1, [1478585 / 1048576, (-6625909 / 524288), 145415445 / 2097152,
      (-460232805 / 2097152), 3257456895 / 8388608, (-829216647 / 2097152),
      3829803285 / 16777216, (-1164339891 / 16777216), 1158988545 / 134217728]⟩,
   ⟨1, 2, [(-5129027 / 1048576), (-3322103 / 524288), 145415445 / 2097152,
      (-460232805 / 2097152), 3257456895 / 8388608, (-829216647 / 2097152),
      3829803285 / 16777216, (-1164339891 / 16777216), 1158988545 / 134217728]⟩]

/-- `f` of interval 3 of `cert_K8.json`. -/
private def lcF_03 : List Piece :=
  [⟨-2, 0, [(-1751581 / 262144), (-25282233 / 524288), (-472856001 / 2097152),
      (-602351535 / 1048576), (-6925940385 / 8388608), (-5811136065 / 8388608),
      (-5625965961 / 16777216), (-725205195 / 8388608), (-613879695 / 67108864)]⟩,
   ⟨0, 1, [3720685 / 1048576, (-49312323 / 1048576), 564121947 / 2097152,
      (-412277635 / 524288), 10830973895 / 8388608, (-10341581355 / 8388608),
      1418880309 / 2097152, (-1658059689 / 8388608), 798770115 / 33554432]⟩,
   ⟨1, 2, [(-18091 / 1048576), (-45573547 / 1048576), 564121947 / 2097152,
      (-412277635 / 524288), 10830973895 / 8388608, (-10341581355 / 8388608),
      1418880309 / 2097152, (-1658059689 / 8388608), 798770115 / 33554432]⟩]

/-- `f₀₀` of interval 3 of `cert_K8.json`. -/
private def lcG_03 : List Piece :=
  [⟨-2, 0, [(-1676717 / 1048576), (-2041343 / 1048576), 8281047 / 1048576, 24879075 / 524288,
      231454405 / 2097152, 557910045 / 4194304, 1467651339 / 16777216,
      249601209 / 8388608, 137483775 / 33554432]⟩,
   ⟨0, 1, [(-1658817 / 1048576), 1339099 / 1048576, 30666243 / 2097152,
      (-158427555 / 2097152), 1416120685 / 8388608, (-1663026183 / 8388608),
      1065270591 / 8388608, (-705064503 / 16777216), 755694225 / 134217728]⟩,
   ⟨1, 2, [(-2536049 / 1048576), 2216331 / 1048576, 30666243 / 2097152,
      (-158427555 / 2097152), 1416120685 / 8388608, (-1663026183 / 8388608),
      1065270591 / 8388608, (-705064503 / 16777216), 755694225 / 134217728]⟩]

/-- The closed form `P(-1/4)` of interval 3 is at most its claim. -/
private theorem lcPa_03 :
    closedForm (psiPieces (-375 / 4096)) 1 (-(-1 / 4)) ≤ ((1808018421 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 2 8 cb_encl_7_2 (by decide +kernel)

/-- The closed form `P(-1/8)` of interval 3 is at most its claim. -/
private theorem lcPb_03 :
    closedForm (psiPieces (-375 / 4096)) 1 (-(-1 / 8)) ≤ ((31035173 / 125000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 2 12 cb_encl_15_4 (by decide +kernel)

/-- The closed form `R(-1/4)` of interval 3 is at most its claim. -/
private theorem lcRa_03 :
    closedForm lcChi_03 8 (-1 / 4) ≤ ((2400422481 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 8 cb_encl_37_2 (by decide +kernel)

/-- The closed form `R(-1/8)` of interval 3 is at most its claim. -/
private theorem lcRb_03 :
    closedForm lcChi_03 8 (-1 / 8) ≤ ((3407321563 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 4 cb_encl_73_4 (by decide +kernel)

/-- The closed form `N(-1/4)` of interval 3 is at most its claim. -/
private theorem lcNa_03 :
    closedForm lcF_03 8 (-1 / 4) ≤ ((9851894937 / 2500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 8 cb_encl_37_2 (by decide +kernel)

/-- The closed form `N(-1/8)` of interval 3 is at most its claim. -/
private theorem lcNb_03 :
    closedForm lcF_03 8 (-1 / 8) ≤ ((13264878207 / 2500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 4 cb_encl_73_4 (by decide +kernel)

/-- The closed form `N0(-1/4)` of interval 3 is at most its claim. -/
private theorem lcN0a_03 :
    closedForm lcG_03 8 (-1 / 4) ≤ ((1059986709 / 500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 8 cb_encl_37_2 (by decide +kernel)

/-- The closed form `N0(-1/8)` of interval 3 is at most its claim. -/
private theorem lcN0b_03 :
    closedForm lcG_03 8 (-1 / 8) ≤ ((25093018921 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 4 cb_encl_73_4 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `7 / 2 ≤ s ≤ 15 / 4` with `3 < s ≤ 5`
(interval 3 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 3 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert03 (s : ℝ) (hsa : 7 / 2 ≤ s) (hsb : s ≤ 15 / 4) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (-375 / 4096)) (χ := lcChi_03) (f := lcF_03) (f00 := lcG_03)
    (δa := (-1 / 4)) (δb := (-1 / 8))
    (Pa := 1808018421 / 5000000000)
    (Pb := 31035173 / 125000000)
    (Ra := 2400422481 / 10000000000)
    (Rb := 3407321563 / 10000000000)
    (Na := 9851894937 / 2500000000)
    (Nb := 13264878207 / 2500000000)
    (N0a := 1059986709 / 500000000)
    (N0b := 25093018921 / 10000000000)
    (D := 64242638092009 / 1966080000000000) (N := 13264878207 / 2500000000)
    (N₀ := 25093018921 / 10000000000) (Ec := 15 / 8) (η₀ := 115 / 1024)
    (L := 437 / 10000) (F := 1737 / 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun h ↦ absurd h (by norm_num))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_03 (by decide +kernel) lcPb_03
    (by decide +kernel) lcRa_03 (by decide +kernel) lcRb_03
    (by decide +kernel) lcNa_03 (by decide +kernel) lcNb_03
    (by decide +kernel) lcN0a_03 (by decide +kernel) lcN0b_03
    0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
