module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `4 ≤ s ≤ 17 / 4`: interval 5 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [0, 1/8]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = -267/65536`, `χ`, `f`, `f₀₀`
(basis `C2`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 5 of `cert_K8.json`. -/
private def lcChi_05 : List Piece :=
  [⟨-2, 0, [181525 / 1048576, 6815489 / 2097152, 41424255 / 2097152, 240064125 / 4194304,
      189736505 / 2097152, 690767973 / 8388608, 361201533 / 8388608,
      100757943 / 8388608, 92902095 / 67108864]⟩,
   ⟨0, 1, [181525 / 1048576, 10642079 / 2097152, (-95786715 / 2097152), 685690815 / 4194304,
      (-325462165 / 1048576), 1384422417 / 4194304, (-3299061381 / 16777216),
      1028652339 / 16777216, (-522927405 / 67108864)]⟩,
   ⟨1, 2, [61593 / 1048576, 10881943 / 2097152, (-95786715 / 2097152), 685690815 / 4194304,
      (-325462165 / 1048576), 1384422417 / 4194304, (-3299061381 / 16777216),
      1028652339 / 16777216, (-522927405 / 67108864)]⟩]

/-- `f` of interval 5 of `cert_K8.json`. -/
private def lcF_05 : List Piece :=
  [⟨-2, 0, [(-1762587 / 1048576), 54642059 / 2097152, 36240921 / 262144, 1213691305 / 4194304,
      2332812755 / 8388608, 175841631 / 2097152, (-812528871 / 16777216),
      (-677985165 / 16777216), (-1060996365 / 134217728)]⟩,
   ⟨0, 1, [(-1762587 / 1048576), 22338015 / 524288, (-1166660205 / 4194304),
      3652333135 / 4194304, (-12443170145 / 8388608), 6057378243 / 4194304,
      (-6709028865 / 8388608), 491187411 / 2097152, (-3778445385 / 134217728)]⟩,
   ⟨1, 2, [3391219 / 1048576, 2470139 / 65536, (-1166660205 / 4194304), 3652333135 / 4194304,
      (-12443170145 / 8388608), 6057378243 / 4194304, (-6709028865 / 8388608),
      491187411 / 2097152, (-3778445385 / 134217728)]⟩]

/-- `f₀₀` of interval 5 of `cert_K8.json`. -/
private def lcG_05 : List Piece :=
  [⟨-2, 0, [(-876923 / 524288), (-1922891 / 262144), (-60583755 / 1048576),
      (-490000165 / 2097152), (-124897675 / 262144), (-4485549663 / 8388608),
      (-2807423619 / 8388608), (-1835488941 / 16777216), (-1952282475 / 134217728)]⟩,
   ⟨0, 1, [(-876923 / 524288), 17591325 / 2097152, (-306118101 / 4194304),
      644932875 / 2097152, (-1347521455 / 2097152), 6105823353 / 8388608,
      (-7617045975 / 16777216), 2462142111 / 16777216, (-322374195 / 16777216)]⟩,
   ⟨1, 2, [55771 / 32768, 10514289 / 2097152, (-306118101 / 4194304), 644932875 / 2097152,
      (-1347521455 / 2097152), 6105823353 / 8388608, (-7617045975 / 16777216),
      2462142111 / 16777216, (-322374195 / 16777216)]⟩]

/-- The closed form `P(0)` of interval 5 is at most its claim. -/
private theorem lcPa_05 :
    closedForm (psiPieces (-267 / 65536)) 1 (-(0)) ≤ ((208374829 / 1250000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 0 cb_encl_4 (by decide +kernel)

/-- The closed form `P(1/8)` of interval 5 is at most its claim. -/
private theorem lcPb_05 :
    closedForm (psiPieces (-267 / 65536)) 1 (-(1 / 8)) ≤ ((1182311913 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 4 cb_encl_17_4 (by decide +kernel)

/-- The closed form `R(0)` of interval 5 is at most its claim. -/
private theorem lcRa_05 :
    closedForm lcChi_05 8 (0) ≤ ((1116879919 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 0 cb_encl_18 (by decide +kernel)

/-- The closed form `R(1/8)` of interval 5 is at most its claim. -/
private theorem lcRb_05 :
    closedForm lcChi_05 8 (1 / 8) ≤ ((39687219 / 250000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 12 cb_encl_71_4 (by decide +kernel)

/-- The closed form `N(0)` of interval 5 is at most its claim. -/
private theorem lcNa_05 :
    closedForm lcF_05 8 (0) ≤ ((14857401051 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 0 cb_encl_18 (by decide +kernel)

/-- The closed form `N(1/8)` of interval 5 is at most its claim. -/
private theorem lcNb_05 :
    closedForm lcF_05 8 (1 / 8) ≤ ((96472569903 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 12 cb_encl_71_4 (by decide +kernel)

/-- The closed form `N0(0)` of interval 5 is at most its claim. -/
private theorem lcN0a_05 :
    closedForm lcG_05 8 (0) ≤ ((3899325329 / 1250000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 0 cb_encl_18 (by decide +kernel)

/-- The closed form `N0(1/8)` of interval 5 is at most its claim. -/
private theorem lcN0b_05 :
    closedForm lcG_05 8 (1 / 8) ≤ ((37755548783 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 12 cb_encl_71_4 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `4 ≤ s ≤ 17 / 4` with `3 < s ≤ 5`
(interval 5 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 5 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert05 (s : ℝ) (hsa : 4 ≤ s) (hsb : s ≤ 17 / 4) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (-267 / 65536)) (χ := lcChi_05) (f := lcF_05) (f00 := lcG_05)
    (δa := (0)) (δb := (1 / 8))
    (Pa := 208374829 / 1250000000)
    (Pb := 1182311913 / 10000000000)
    (Ra := 1116879919 / 10000000000)
    (Rb := 39687219 / 250000000)
    (Na := 14857401051 / 2000000000)
    (Nb := 96472569903 / 10000000000)
    (N0a := 3899325329 / 1250000000)
    (N0b := 37755548783 / 10000000000)
    (D := 4161517124793 / 327680000000000) (N := 96472569903 / 10000000000)
    (N₀ := 37755548783 / 10000000000) (Ec := 2317329 / 1000000) (η₀ := 71 / 512)
    (L := 77 / 2000) (F := 337 / 2500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ ↦ by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_05 (by decide +kernel) lcPb_05
    (by decide +kernel) lcRa_05 (by decide +kernel) lcRb_05
    (by decide +kernel) lcNa_05 (by decide +kernel) lcNb_05
    (by decide +kernel) lcN0a_05 (by decide +kernel) lcN0b_05
    2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
