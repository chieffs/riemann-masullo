module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `15 / 4 ≤ s ≤ 4`: interval 4 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [-1/8, 0]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = -1247/32768`, `χ`, `f`, `f₀₀`
(basis `C2`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 4 of `cert_K8.json`. -/
private def lcChi_04 : List Piece :=
  [⟨-2, 0, [125575 / 524288, 1432599 / 262144, 75065571 / 2097152, 224938935 / 2097152,
      725343325 / 4194304, 669822615 / 4194304, 1418084283 / 16777216,
      399939969 / 16777216, 23288265 / 8388608]⟩,
   ⟨0, 1, [125575 / 524288, 9012617 / 1048576, (-20939121 / 262144), 608471955 / 2097152,
      (-1155268765 / 2097152), 1223830503 / 2097152, (-5810336763 / 16777216),
      1805808147 / 16777216, (-915398055 / 67108864)]⟩,
   ⟨1, 2, [26625 / 524288, 9210517 / 1048576, (-20939121 / 262144), 608471955 / 2097152,
      (-1155268765 / 2097152), 1223830503 / 2097152, (-5810336763 / 16777216),
      1805808147 / 16777216, (-915398055 / 67108864)]⟩]

/-- `f` of interval 4 of `cert_K8.json`. -/
private def lcF_04 : List Piece :=
  [⟨-2, 0, [(-120909 / 65536), 33550061 / 1048576, 101149467 / 524288, 118969055 / 262144,
      4366097575 / 8388608, 2337239961 / 8388608, 312320547 / 8388608,
      (-360827181 / 16777216), (-212696055 / 33554432)]⟩,
   ⟨0, 1, [(-120909 / 65536), 121588089 / 2097152, (-1718439843 / 4194304),
      2778978655 / 2097152, (-19276450515 / 8388608), 1186662645 / 524288,
      (-10600652601 / 8388608), 6246689163 / 16777216, (-6035109795 / 134217728)]⟩,
   ⟨1, 2, [3387467 / 524288, 104169133 / 2097152, (-1718439843 / 4194304),
      2778978655 / 2097152, (-19276450515 / 8388608), 1186662645 / 524288,
      (-10600652601 / 8388608), 6246689163 / 16777216, (-6035109795 / 134217728)]⟩]

/-- `f₀₀` of interval 4 of `cert_K8.json`. -/
private def lcG_04 : List Piece :=
  [⟨-2, 0, [(-1911753 / 1048576), (-23426315 / 2097152), (-180285633 / 2097152),
      (-1396105525 / 4194304), (-5571125105 / 8388608), (-1541862315 / 2097152),
      (-3822656607 / 8388608), (-2480583105 / 16777216), (-655514145 / 33554432)]⟩,
   ⟨0, 1, [(-1911753 / 1048576), 26787895 / 2097152, (-28541895 / 262144),
      1859498975 / 4194304, (-7644681205 / 8388608), 1071454167 / 1048576,
      (-331615977 / 524288), 3408391701 / 16777216, (-3549784095 / 134217728)]⟩,
   ⟨1, 2, [3183315 / 1048576, 16597759 / 2097152, (-28541895 / 262144), 1859498975 / 4194304,
      (-7644681205 / 8388608), 1071454167 / 1048576, (-331615977 / 524288),
      3408391701 / 16777216, (-3549784095 / 134217728)]⟩]

/-- The closed form `P(-1/8)` of interval 4 is at most its claim. -/
private theorem lcPa_04 :
    closedForm (psiPieces (-1247 / 32768)) 1 (-(-1 / 8)) ≤ ((2423211973 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 2 12 cb_encl_15_4 (by decide +kernel)

/-- The closed form `P(0)` of interval 4 is at most its claim. -/
private theorem lcPb_04 :
    closedForm (psiPieces (-1247 / 32768)) 1 (-(0)) ≤ ((1695630967 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 0 cb_encl_4 (by decide +kernel)

/-- The closed form `R(-1/8)` of interval 4 is at most its claim. -/
private theorem lcRa_04 :
    closedForm lcChi_04 8 (-1 / 8) ≤ ((158802679 / 1000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 4 cb_encl_73_4 (by decide +kernel)

/-- The closed form `R(0)` of interval 4 is at most its claim. -/
private theorem lcRb_04 :
    closedForm lcChi_04 8 (0) ≤ ((2237168691 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 0 cb_encl_18 (by decide +kernel)

/-- The closed form `N(-1/8)` of interval 4 is at most its claim. -/
private theorem lcNa_04 :
    closedForm lcF_04 8 (-1 / 8) ≤ ((11484830627 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 4 cb_encl_73_4 (by decide +kernel)

/-- The closed form `N(0)` of interval 4 is at most its claim. -/
private theorem lcNb_04 :
    closedForm lcF_04 8 (0) ≤ ((74330361 / 10000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 0 cb_encl_18 (by decide +kernel)

/-- The closed form `N0(-1/8)` of interval 4 is at most its claim. -/
private theorem lcN0a_04 :
    closedForm lcG_04 8 (-1 / 8) ≤ ((13063826461 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 4 cb_encl_73_4 (by decide +kernel)

/-- The closed form `N0(0)` of interval 4 is at most its claim. -/
private theorem lcN0b_04 :
    closedForm lcG_04 8 (0) ≤ ((31200664023 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 17 0 cb_encl_18 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `15 / 4 ≤ s ≤ 4` with `3 < s ≤ 5`
(interval 4 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 4 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert04 (s : ℝ) (hsa : 15 / 4 ≤ s) (hsb : s ≤ 4) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (-1247 / 32768)) (χ := lcChi_04) (f := lcF_04) (f00 := lcG_04)
    (δa := (-1 / 8)) (δb := (0))
    (Pa := 2423211973 / 10000000000)
    (Pb := 1695630967 / 10000000000)
    (Ra := 158802679 / 1000000000)
    (Rb := 2237168691 / 10000000000)
    (Na := 11484830627 / 2000000000)
    (Nb := 74330361 / 10000000)
    (N0a := 13063826461 / 5000000000)
    (N0b := 31200664023 / 10000000000)
    (D := 8229383114109 / 327680000000000) (N := 74330361 / 10000000)
    (N₀ := 31200664023 / 10000000000) (Ec := 2) (η₀ := 55 / 512)
    (L := 33 / 1250) (F := 1579 / 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ ↦ by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_04 (by decide +kernel) lcPb_04
    (by decide +kernel) lcRa_04 (by decide +kernel) lcRb_04
    (by decide +kernel) lcNa_04 (by decide +kernel) lcNb_04
    (by decide +kernel) lcN0a_04 (by decide +kernel) lcN0b_04
    0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
