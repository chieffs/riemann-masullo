module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `79 / 16 ≤ s ≤ 81 / 16`: interval 10 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [15/32, 17/32]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = 0`, `χ`, `f`, `f₀₀`
(basis `C2`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 10 of `cert_K8.json`. -/
private def lcChi_10 : List Piece :=
  [⟨-2, 0, [59369 / 1048576, 1081011 / 2097152, 2100609 / 1048576, 19633805 / 4194304,
      54880735 / 8388608, 693 / 128, 43497531 / 16777216, 11099517 / 16777216,
      9298575 / 134217728]⟩,
   ⟨0, 1, [59369 / 1048576, 1475459 / 2097152, (-11253279 / 2097152), 73039955 / 4194304,
      (-34824825 / 1048576), 304903809 / 8388608, (-186090597 / 8388608),
      59005089 / 8388608, (-30366765 / 33554432)]⟩,
   ⟨1, 2, [8113 / 1048576, 1577971 / 2097152, (-11253279 / 2097152), 73039955 / 4194304,
      (-34824825 / 1048576), 304903809 / 8388608, (-186090597 / 8388608),
      59005089 / 8388608, (-30366765 / 33554432)]⟩]

/-- `f` of interval 10 of `cert_K8.json`. -/
private def lcF_10 : List Piece :=
  [⟨-2, 0, [(-804619 / 524288), 1789901 / 131072, 21569997 / 524288, 37441095 / 1048576,
      (-289455145 / 8388608), (-224394849 / 2097152), (-100197867 / 1048576),
      (-318919887 / 8388608), (-193030695 / 33554432)]⟩,
   ⟨0, 1, [(-804619 / 524288), 8699007 / 524288, (-67310307 / 1048576), 169231055 / 1048576,
      (-2072962885 / 8388608), 1883944503 / 8388608, (-1981961751 / 16777216),
      556604763 / 16777216, (-258024195 / 67108864)]⟩,
   ⟨1, 2, [(-534337 / 524288), 8428725 / 524288, (-67310307 / 1048576), 169231055 / 1048576,
      (-2072962885 / 8388608), 1883944503 / 8388608, (-1981961751 / 16777216),
      556604763 / 16777216, (-258024195 / 67108864)]⟩]

/-- `f₀₀` of interval 10 of `cert_K8.json`. -/
private def lcG_10 : List Piece :=
  [⟨-2, 0, [(-1609931 / 1048576), (-2982207 / 2097152), (-22413423 / 2097152),
      (-244980375 / 4194304), (-1093784615 / 8388608), (-1286616807 / 8388608),
      (-51945663 / 524288), (-69524169 / 2097152), (-602953065 / 134217728)]⟩,
   ⟨0, 1, [(-1609931 / 1048576), 842715 / 524288, (-56794065 / 4194304), 305530815 / 4194304,
      (-1372960715 / 8388608), 1615974885 / 8388608, (-518046837 / 4194304),
      342437667 / 8388608, (-731717415 / 134217728)]⟩,
   ⟨1, 2, [(-784877 / 1048576), 107547 / 131072, (-56794065 / 4194304), 305530815 / 4194304,
      (-1372960715 / 8388608), 1615974885 / 8388608, (-518046837 / 4194304),
      342437667 / 8388608, (-731717415 / 134217728)]⟩]

/-- The closed form `P(15/32)` of interval 10 is at most its claim. -/
private theorem lcPa_10 :
    closedForm (psiPieces (0)) 1 (-(15 / 32)) ≤ ((505087641 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 15 cb_encl_79_16 (by decide +kernel)

/-- The closed form `P(17/32)` of interval 10 is at most its claim. -/
private theorem lcPb_10 :
    closedForm (psiPieces (0)) 1 (-(17 / 32)) ≤ ((87633447 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 4 1 cb_encl_81_16 (by decide +kernel)

/-- The closed form `R(15/32)` of interval 10 is at most its claim. -/
private theorem lcRa_10 :
    closedForm lcChi_10 8 (15 / 32) ≤ ((351022961 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 1 cb_encl_273_16 (by decide +kernel)

/-- The closed form `R(17/32)` of interval 10 is at most its claim. -/
private theorem lcRb_10 :
    closedForm lcChi_10 8 (17 / 32) ≤ ((423035587 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 15 15 cb_encl_271_16 (by decide +kernel)

/-- The closed form `N(15/32)` of interval 10 is at most its claim. -/
private theorem lcNa_10 :
    closedForm lcF_10 8 (15 / 32) ≤ ((6264639091 / 312500000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 1 cb_encl_273_16 (by decide +kernel)

/-- The closed form `N(17/32)` of interval 10 is at most its claim. -/
private theorem lcNb_10 :
    closedForm lcF_10 8 (17 / 32) ≤ ((14378489177 / 625000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 15 15 cb_encl_271_16 (by decide +kernel)

/-- The closed form `N0(15/32)` of interval 10 is at most its claim. -/
private theorem lcN0a_10 :
    closedForm lcG_10 8 (15 / 32) ≤ ((67719128581 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 1 cb_encl_273_16 (by decide +kernel)

/-- The closed form `N0(17/32)` of interval 10 is at most its claim. -/
private theorem lcN0b_10 :
    closedForm lcG_10 8 (17 / 32) ≤ ((760974877 / 100000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 15 15 cb_encl_271_16 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `79 / 16 ≤ s ≤ 81 / 16` with `3 < s ≤ 5`
(interval 10 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 10 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert10 (s : ℝ) (hsa : 79 / 16 ≤ s) (_hsb : s ≤ 81 / 16) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (0)) (χ := lcChi_10) (f := lcF_10) (f00 := lcG_10)
    (δa := (15 / 32)) (δb := (17 / 32))
    (Pa := 505087641 / 10000000000)
    (Pb := 87633447 / 2000000000)
    (Ra := 351022961 / 10000000000)
    (Rb := 423035587 / 10000000000)
    (Na := 6264639091 / 312500000)
    (Nb := 14378489177 / 625000000)
    (N0a := 67719128581 / 10000000000)
    (N0b := 760974877 / 100000000)
    (D := 5033991497569 / 491520000000000) (N := 14378489177 / 625000000)
    (N₀ := 760974877 / 100000000) (Ec := 3738217 / 1000000) (η₀ := 75 / 1024)
    (L := 9 / 2500) (F := 1421 / 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ ↦ by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_10 (by decide +kernel) lcPb_10
    (by decide +kernel) lcRa_10 (by decide +kernel) lcRb_10
    (by decide +kernel) lcNa_10 (by decide +kernel) lcNb_10
    (by decide +kernel) lcN0a_10 (by decide +kernel) lcN0b_10
    9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
