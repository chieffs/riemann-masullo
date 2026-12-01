module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `17 / 4 ≤ s ≤ 9 / 2`: interval 6 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [1/8, 1/4]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = 527/65536`, `χ`, `f`, `f₀₀`
(basis `C2`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 6 of `cert_K8.json`. -/
private def lcChi_06 : List Piece :=
  [⟨-2, 0, [32967 / 262144, 1004013 / 524288, 5543031 / 524288, 15376875 / 524288,
      189565005 / 4194304, 338590035 / 8388608, 87089541 / 4194304,
      11962665 / 2097152, 21730995 / 33554432]⟩,
   ⟨0, 1, [32967 / 262144, 3065939 / 1048576, (-26604777 / 1048576), 186997185 / 2097152,
      (-1421163905 / 8388608), 759778047 / 4194304, (-909881973 / 8388608),
      142424997 / 4194304, (-145295865 / 33554432)]⟩,
   ⟨1, 2, [9753 / 262144, 3158795 / 1048576, (-26604777 / 1048576), 186997185 / 2097152,
      (-1421163905 / 8388608), 759778047 / 4194304, (-909881973 / 8388608),
      142424997 / 4194304, (-145295865 / 33554432)]⟩]

/-- `f` of interval 6 of `cert_K8.json`. -/
private def lcF_06 : List Piece :=
  [⟨-2, 0, [(-416579 / 262144), 22249001 / 1048576, 203995809 / 2097152, 45464065 / 262144,
      496773515 / 4194304, (-281567475 / 8388608), (-1568427861 / 16777216),
      (-806613093 / 16777216), (-137470905 / 16777216)]⟩,
   ⟨0, 1, [(-416579 / 262144), 33143227 / 1048576, (-389369265 / 2097152),
      1168487785 / 2097152, (-3893594285 / 4194304), 7473484305 / 8388608,
      (-8192667021 / 16777216), 1190152821 / 8388608, (-284266125 / 16777216)]⟩,
   ⟨1, 2, [311391 / 262144, 30231347 / 1048576, (-389369265 / 2097152), 1168487785 / 2097152,
      (-3893594285 / 4194304), 7473484305 / 8388608, (-8192667021 / 16777216),
      1190152821 / 8388608, (-284266125 / 16777216)]⟩]

/-- `f₀₀` of interval 6 of `cert_K8.json`. -/
private def lcG_06 : List Piece :=
  [⟨-2, 0, [(-1664063 / 1048576), (-9949885 / 2097152), (-79638453 / 2097152),
      (-679138595 / 4194304), (-1416611175 / 4194304), (-1611346275 / 4194304),
      (-1017964563 / 4194304), (-1340518179 / 16777216), (-1434162015 / 134217728)]⟩,
   ⟨0, 1, [(-1664063 / 1048576), 11358113 / 2097152, (-100259997 / 2097152),
      881387255 / 4194304, (-1874049415 / 4194304), 4290296157 / 8388608,
      (-2696735811 / 8388608), 1754480871 / 16777216, (-1848241395 / 134217728)]⟩,
   ⟨1, 2, [749161 / 1048576, 6531665 / 2097152, (-100259997 / 2097152), 881387255 / 4194304,
      (-1874049415 / 4194304), 4290296157 / 8388608, (-2696735811 / 8388608),
      1754480871 / 16777216, (-1848241395 / 134217728)]⟩]

/-- The closed form `P(1/8)` of interval 6 is at most its claim. -/
private theorem lcPa_06 :
    closedForm (psiPieces (527 / 65536)) 1 (-(1 / 8)) ≤ ((1175054567 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 4 cb_encl_17_4 (by decide +kernel)

/-- The closed form `P(1/4)` of interval 6 is at most its claim. -/
private theorem lcPb_06 :
    closedForm (psiPieces (527 / 65536)) 1 (-(1 / 4)) ≤ ((423516699 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 8 cb_encl_9_2 (by decide +kernel)

/-- The closed form `R(1/8)` of interval 6 is at most its claim. -/
private theorem lcRa_06 :
    closedForm lcChi_06 8 (1 / 8) ≤ ((39051641 / 500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 12 cb_encl_71_4 (by decide +kernel)

/-- The closed form `R(1/4)` of interval 6 is at most its claim. -/
private theorem lcRb_06 :
    closedForm lcChi_06 8 (1 / 4) ≤ ((69803833 / 625000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 8 cb_encl_35_2 (by decide +kernel)

/-- The closed form `N(1/8)` of interval 6 is at most its claim. -/
private theorem lcNa_06 :
    closedForm lcF_06 8 (1 / 8) ≤ ((96421596243 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 12 cb_encl_71_4 (by decide +kernel)

/-- The closed form `N(1/4)` of interval 6 is at most its claim. -/
private theorem lcNb_06 :
    closedForm lcF_06 8 (1 / 4) ≤ ((12547500861 / 1000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 8 cb_encl_35_2 (by decide +kernel)

/-- The closed form `N0(1/8)` of interval 6 is at most its claim. -/
private theorem lcN0a_06 :
    closedForm lcG_06 8 (1 / 8) ≤ ((2359276239 / 625000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 12 cb_encl_71_4 (by decide +kernel)

/-- The closed form `N0(1/4)` of interval 6 is at most its claim. -/
private theorem lcN0b_06 :
    closedForm lcG_06 8 (1 / 4) ≤ ((46219034407 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 8 cb_encl_35_2 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `17 / 4 ≤ s ≤ 9 / 2` with `3 < s ≤ 5`
(interval 6 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 6 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert06 (s : ℝ) (hsa : 17 / 4 ≤ s) (hsb : s ≤ 9 / 2) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (527 / 65536)) (χ := lcChi_06) (f := lcF_06) (f00 := lcG_06)
    (δa := (1 / 8)) (δb := (1 / 4))
    (Pa := 1175054567 / 10000000000)
    (Pb := 423516699 / 5000000000)
    (Ra := 39051641 / 500000000)
    (Rb := 69803833 / 625000000)
    (Na := 96421596243 / 10000000000)
    (Nb := 12547500861 / 1000000000)
    (N0a := 2359276239 / 625000000)
    (N0b := 46219034407 / 10000000000)
    (D := 2462596708051 / 245760000000000) (N := 12547500861 / 1000000000)
    (N₀ := 46219034407 / 10000000000) (Ec := 2675717 / 1000000) (η₀ := 77 / 512)
    (L := 343 / 10000) (F := 1301 / 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ ↦ by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_06 (by decide +kernel) lcPb_06
    (by decide +kernel) lcRa_06 (by decide +kernel) lcRb_06
    (by decide +kernel) lcNa_06 (by decide +kernel) lcNb_06
    (by decide +kernel) lcN0a_06 (by decide +kernel) lcN0b_06
    4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
