module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `9 / 2 ≤ s ≤ 19 / 4`: interval 7 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [1/4, 3/8]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = 583/65536`, `χ`, `f`, `f₀₀`
(basis `C2`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 7 of `cert_K8.json`. -/
private def lcChi_07 : List Piece :=
  [⟨-2, 0, [95685 / 1048576, 2355603 / 2097152, 5762679 / 1048576, 60442565 / 4194304,
      180314015 / 8388608, 157086027 / 8388608, 158064291 / 16777216,
      42491163 / 16777216, 37741275 / 134217728]⟩,
   ⟨0, 1, [95685 / 1048576, 216769 / 131072, (-57602313 / 4194304), 197569985 / 4194304,
      (-375888275 / 4194304), 809825121 / 8388608, (-244030941 / 4194304),
      307043451 / 16777216, (-39298545 / 16777216)]⟩,
   ⟨1, 2, [20547 / 1048576, 904645 / 524288, (-57602313 / 4194304), 197569985 / 4194304,
      (-375888275 / 4194304), 809825121 / 8388608, (-244030941 / 4194304),
      307043451 / 16777216, (-39298545 / 16777216)]⟩]

/-- `f` of interval 7 of `cert_K8.json`. -/
private def lcF_07 : List Piece :=
  [⟨-2, 0, [(-202505 / 131072), 2290891 / 131072, 142698045 / 2097152, 203443585 / 2097152,
      200989425 / 8388608, (-768873105 / 8388608), (-1814849883 / 16777216),
      (-797742231 / 16777216), (-127084815 / 16777216)]⟩,
   ⟨0, 1, [(-202505 / 131072), 50038727 / 2097152, (-511627341 / 4194304),
      725949635 / 2097152, (-4704497595 / 8388608), 2217005847 / 4194304,
      (-4796528583 / 16777216), 344728527 / 4194304, (-1305642195 / 134217728)]⟩,
   ⟨1, 2, [(-32213 / 524288), 46927499 / 2097152, (-511627341 / 4194304),
      725949635 / 2097152, (-4704497595 / 8388608), 2217005847 / 4194304,
      (-4796528583 / 16777216), 344728527 / 4194304, (-1305642195 / 134217728)]⟩]

/-- `f₀₀` of interval 7 of `cert_K8.json`. -/
private def lcG_07 : List Piece :=
  [⟨-2, 0, [(-405055 / 262144), (-785029 / 262144), (-50353803 / 2097152),
      (-115193965 / 1048576), (-1970165295 / 8388608), (-2271276189 / 8388608),
      (-2895977007 / 16777216), (-239964153 / 4194304), (-258152895 / 33554432)]⟩,
   ⟨0, 1, [(-405055 / 262144), 3573101 / 1048576, (-31628811 / 1048576), 294382265 / 2097152,
      (-159573925 / 524288), 2954379897 / 8388608, (-467915679 / 2097152),
      612747135 / 8388608, (-1298370645 / 134217728)]⟩,
   ⟨1, 2, [(-3823 / 262144), 1968173 / 1048576, (-31628811 / 1048576), 294382265 / 2097152,
      (-159573925 / 524288), 2954379897 / 8388608, (-467915679 / 2097152),
      612747135 / 8388608, (-1298370645 / 134217728)]⟩]

/-- The closed form `P(1/4)` of interval 7 is at most its claim. -/
private theorem lcPa_07 :
    closedForm (psiPieces (583 / 65536)) 1 (-(1 / 4)) ≤ ((211646649 / 2500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 8 cb_encl_9_2 (by decide +kernel)

/-- The closed form `P(3/8)` of interval 7 is at most its claim. -/
private theorem lcPb_07 :
    closedForm (psiPieces (583 / 65536)) 1 (-(3 / 8)) ≤ ((155682113 / 2500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 12 cb_encl_19_4 (by decide +kernel)

/-- The closed form `R(1/4)` of interval 7 is at most its claim. -/
private theorem lcRa_07 :
    closedForm lcChi_07 8 (1 / 4) ≤ ((33907253 / 625000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 8 cb_encl_35_2 (by decide +kernel)

/-- The closed form `R(3/8)` of interval 7 is at most its claim. -/
private theorem lcRb_07 :
    closedForm lcChi_07 8 (3 / 8) ≤ ((24415399 / 312500000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 4 cb_encl_69_4 (by decide +kernel)

/-- The closed form `N(1/4)` of interval 7 is at most its claim. -/
private theorem lcNa_07 :
    closedForm lcF_07 8 (1 / 4) ≤ ((62709119003 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 8 cb_encl_35_2 (by decide +kernel)

/-- The closed form `N(3/8)` of interval 7 is at most its claim. -/
private theorem lcNb_07 :
    closedForm lcF_07 8 (3 / 8) ≤ ((163971217811 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 4 cb_encl_69_4 (by decide +kernel)

/-- The closed form `N0(1/4)` of interval 7 is at most its claim. -/
private theorem lcN0a_07 :
    closedForm lcG_07 8 (1 / 4) ≤ ((23105146947 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 8 cb_encl_35_2 (by decide +kernel)

/-- The closed form `N0(3/8)` of interval 7 is at most its claim. -/
private theorem lcN0b_07 :
    closedForm lcG_07 8 (3 / 8) ≤ ((14331495441 / 2500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 4 cb_encl_69_4 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `9 / 2 ≤ s ≤ 19 / 4` with `3 < s ≤ 5`
(interval 7 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 7 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert07 (s : ℝ) (hsa : 9 / 2 ≤ s) (hsb : s ≤ 19 / 4) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (583 / 65536)) (χ := lcChi_07) (f := lcF_07) (f00 := lcG_07)
    (δa := (1 / 4)) (δb := (3 / 8))
    (Pa := 211646649 / 2500000000)
    (Pb := 155682113 / 2500000000)
    (Ra := 33907253 / 625000000)
    (Rb := 24415399 / 312500000)
    (Na := 62709119003 / 5000000000)
    (Nb := 163971217811 / 10000000000)
    (N0a := 23105146947 / 5000000000)
    (N0b := 14331495441 / 2500000000)
    (D := 2064990949051 / 196608000000000) (N := 163971217811 / 10000000000)
    (N₀ := 14331495441 / 2500000000) (Ec := 1539997 / 500000) (η₀ := 17 / 128)
    (L := 19 / 1000) (F := 1353 / 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ ↦ by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_07 (by decide +kernel) lcPb_07
    (by decide +kernel) lcRa_07 (by decide +kernel) lcRb_07
    (by decide +kernel) lcNa_07 (by decide +kernel) lcNb_07
    (by decide +kernel) lcN0a_07 (by decide +kernel) lcN0b_07
    6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
