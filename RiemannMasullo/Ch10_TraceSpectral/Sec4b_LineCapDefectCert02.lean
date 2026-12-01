module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `13 / 4 ≤ s ≤ 7 / 2`: interval 2 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [-3/8, -1/4]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = -8307/32768`, `χ`, `f`, `f₀₀`
(basis `FULL`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 2 of `cert_K8.json`. -/
private def lcChi_02 : List Piece :=
  [⟨-2, 0, [(-347623 / 262144), (-11668017 / 524288), (-264299655 / 2097152),
      (-738697905 / 2097152), (-288045695 / 524288), (-4200198093 / 8388608),
      (-4441466337 / 16777216), (-1261318773 / 16777216), (-594947925 / 67108864)]⟩,
   ⟨0, 1, [1627427 / 524288, (-41235095 / 1048576), 249830289 / 1048576,
      (-1597652905 / 2097152), 5674814355 / 4194304, (-11568144861 / 8388608),
      26086599 / 32768, (-507291213 / 2097152), 504497565 / 16777216]⟩,
   ⟨1, 2, [(-6418157 / 524288), (-25143927 / 1048576), 249830289 / 1048576,
      (-1597652905 / 2097152), 5674814355 / 4194304, (-11568144861 / 8388608),
      26086599 / 32768, (-507291213 / 2097152), 504497565 / 16777216]⟩]

/-- `f` of interval 2 of `cert_K8.json`. -/
private def lcF_02 : List Piece :=
  [⟨-2, 0, [(-5752235 / 524288), (-121198767 / 1048576), (-38184735 / 65536),
      (-3184835805 / 2097152), (-18659361035 / 8388608), (-15970503087 / 8388608),
      (-7908826695 / 8388608), (-1047262359 / 4194304), (-3663426195 / 134217728)]⟩,
   ⟨0, 1, [7919583 / 1048576, (-30582623 / 262144), 1444914369 / 2097152,
      (-4286064335 / 2097152), 14200468975 / 4194304, (-27299129697 / 8388608),
      7532564655 / 4194304, (-1105695591 / 2097152), 4280632785 / 67108864]⟩,
   ⟨1, 2, [(-2234545 / 1048576), (-28044091 / 262144), 1444914369 / 2097152,
      (-4286064335 / 2097152), 14200468975 / 4194304, (-27299129697 / 8388608),
      7532564655 / 4194304, (-1105695591 / 2097152), 4280632785 / 67108864]⟩]

/-- `f₀₀` of interval 2 of `cert_K8.json`. -/
private def lcG_02 : List Piece :=
  [⟨-2, 0, [(-951115 / 524288), (-1895725 / 524288), 24509583 / 2097152, 189725335 / 2097152,
      235260445 / 1048576, 584608563 / 2097152, 3131950437 / 16777216,
      1078468677 / 16777216, 1198808325 / 134217728]⟩,
   ⟨0, 1, [(-3702755 / 2097152), 241403 / 131072, 60478695 / 2097152, (-336669545 / 2097152),
      3088917825 / 8388608, (-3675035637 / 8388608), 593096427 / 2097152,
      (-1578503355 / 16777216), 424613475 / 33554432]⟩,
   ⟨1, 2, [(-7689951 / 2097152), 1962411 / 524288, 60478695 / 2097152,
      (-336669545 / 2097152), 3088917825 / 8388608, (-3675035637 / 8388608),
      593096427 / 2097152, (-1578503355 / 16777216), 424613475 / 33554432]⟩]

/-- The closed form `P(-3/8)` of interval 2 is at most its claim. -/
private theorem lcPa_02 :
    closedForm (psiPieces (-8307 / 32768)) 1 (-(-3 / 8)) ≤ ((277087817 / 500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 2 4 cb_encl_13_4 (by decide +kernel)

/-- The closed form `P(-1/4)` of interval 2 is at most its claim. -/
private theorem lcPb_02 :
    closedForm (psiPieces (-8307 / 32768)) 1 (-(-1 / 4)) ≤ ((4076968639 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 2 8 cb_encl_7_2 (by decide +kernel)

/-- The closed form `R(-3/8)` of interval 2 is at most its claim. -/
private theorem lcRa_02 :
    closedForm lcChi_02 8 (-3 / 8) ≤ ((4012166787 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 12 cb_encl_75_4 (by decide +kernel)

/-- The closed form `R(-1/4)` of interval 2 is at most its claim. -/
private theorem lcRb_02 :
    closedForm lcChi_02 8 (-1 / 4) ≤ ((1126659649 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 8 cb_encl_37_2 (by decide +kernel)

/-- The closed form `N(-3/8)` of interval 2 is at most its claim. -/
private theorem lcNa_02 :
    closedForm lcF_02 8 (-3 / 8) ≤ ((1822446077 / 625000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 12 cb_encl_75_4 (by decide +kernel)

/-- The closed form `N(-1/4)` of interval 2 is at most its claim. -/
private theorem lcNb_02 :
    closedForm lcF_02 8 (-1 / 4) ≤ ((8003692911 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 8 cb_encl_37_2 (by decide +kernel)

/-- The closed form `N0(-3/8)` of interval 2 is at most its claim. -/
private theorem lcN0a_02 :
    closedForm lcG_02 8 (-3 / 8) ≤ ((3634050631 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 12 cb_encl_75_4 (by decide +kernel)

/-- The closed form `N0(-1/4)` of interval 2 is at most its claim. -/
private theorem lcN0b_02 :
    closedForm lcG_02 8 (-1 / 4) ≤ ((10636665827 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 8 cb_encl_37_2 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `13 / 4 ≤ s ≤ 7 / 2` with `3 < s ≤ 5`
(interval 2 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 2 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert02 (s : ℝ) (hsa : 13 / 4 ≤ s) (hsb : s ≤ 7 / 2) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (-8307 / 32768)) (χ := lcChi_02) (f := lcF_02) (f00 := lcG_02)
    (δa := (-3 / 8)) (δb := (-1 / 4))
    (Pa := 277087817 / 500000000)
    (Pb := 4076968639 / 10000000000)
    (Ra := 4012166787 / 10000000000)
    (Rb := 1126659649 / 2000000000)
    (Na := 1822446077 / 625000000)
    (Nb := 8003692911 / 2000000000)
    (N0a := 3634050631 / 2000000000)
    (N0b := 10636665827 / 5000000000)
    (D := 24876169331809 / 245760000000000) (N := 8003692911 / 2000000000)
    (N₀ := 10636665827 / 5000000000) (Ec := 7 / 4) (η₀ := 79 / 1024)
    (L := 73 / 2500) (F := 2523 / 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun h ↦ absurd h (by norm_num))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_02 (by decide +kernel) lcPb_02
    (by decide +kernel) lcRa_02 (by decide +kernel) lcRb_02
    (by decide +kernel) lcNa_02 (by decide +kernel) lcNb_02
    (by decide +kernel) lcN0a_02 (by decide +kernel) lcN0b_02
    0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
