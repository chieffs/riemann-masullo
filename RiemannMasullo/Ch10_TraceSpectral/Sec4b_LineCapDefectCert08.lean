module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert

/-! # B1 on `19 / 4 ≤ s ≤ 39 / 8`: interval 8 of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The interval `δ ∈ [3/8, 7/16]`
(`s = 4 + 2δ`) of `cert_K8.json` of the scope note on #7406:
its data `μ = 39/8192`, `χ`, `f`, `f₀₀`
(basis `C2`), the claims of its eight closed forms, each checked by `closedForm_le_of_formCheck`,
and `lineCapDefectBound_of_cert`. Every check is decided by the kernel.
-/

@[expose] public noncomputable section

open RiemannMasullo.HomSob

namespace RiemannMasullo

/-- `χ` of interval 8 of `cert_K8.json`. -/
private def lcChi_08 : List Piece :=
  [⟨-2, 0, [35999 / 524288, 184525 / 262144, 793299 / 262144, 3905505 / 524288,
      89913215 / 8388608, 76157613 / 8388608, 9328935 / 2097152, 9761895 / 8388608,
      2104245 / 16777216]⟩,
   ⟨0, 1, [35999 / 524288, 2083167 / 2097152, (-32998893 / 4194304), 54955445 / 2097152,
      (-418839925 / 8388608), 227544219 / 4194304, (-276207393 / 8388608),
      174575973 / 16777216, (-44832645 / 33554432)]⟩,
   ⟨1, 2, [1429 / 131072, 2204299 / 2097152, (-32998893 / 4194304), 54955445 / 2097152,
      (-418839925 / 8388608), 227544219 / 4194304, (-276207393 / 8388608),
      174575973 / 16777216, (-44832645 / 33554432)]⟩]

/-- `f` of interval 8 of `cert_K8.json`. -/
private def lcF_08 : List Piece :=
  [⟨-2, 0, [(-401829 / 262144), 1964123 / 131072, 105016215 / 2097152, 28620245 / 524288,
      (-165966745 / 8388608), (-453881169 / 4194304), (-1746221169 / 16777216),
      (-179043579 / 4194304), (-440675235 / 67108864)]⟩,
   ⟨0, 1, [(-401829 / 262144), 39933465 / 2097152, (-349707927 / 4194304),
      464869195 / 2097152, (-730125585 / 2097152), 2697974937 / 8388608,
      (-359333667 / 2097152), 816128313 / 16777216, (-191061585 / 33554432)]⟩,
   ⟨1, 2, [(-380383 / 524288), 38240365 / 2097152, (-349707927 / 4194304),
      464869195 / 2097152, (-730125585 / 2097152), 2697974937 / 8388608,
      (-359333667 / 2097152), 816128313 / 16777216, (-191061585 / 33554432)]⟩]

/-- `f₀₀` of interval 8 of `cert_K8.json`. -/
private def lcG_08 : List Piece :=
  [⟨-2, 0, [(-1608027 / 1048576), (-4073511 / 2097152), (-31916073 / 2097152),
      (-319451445 / 4194304), (-349920375 / 2097152), (-1633009455 / 8388608),
      (-1049329281 / 8388608), (-699581025 / 16777216), (-189028125 / 33554432)]⟩,
   ⟨0, 1, [(-1608027 / 1048576), 1154457 / 524288, (-80356467 / 4194304),
      402346885 / 4194304, (-444982615 / 2097152), 520078167 / 2097152,
      (-41478129 / 262144), 109250427 / 2097152, (-930636135 / 134217728)]⟩,
   ⟨1, 2, [(-517137 / 1048576), 152253 / 131072, (-80356467 / 4194304), 402346885 / 4194304,
      (-444982615 / 2097152), 520078167 / 2097152, (-41478129 / 262144),
      109250427 / 2097152, (-930636135 / 134217728)]⟩]

/-- The closed form `P(3/8)` of interval 8 is at most its claim. -/
private theorem lcPa_08 :
    closedForm (psiPieces (39 / 8192)) 1 (-(3 / 8)) ≤ ((624638651 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 12 cb_encl_19_4 (by decide +kernel)

/-- The closed form `P(7/16)` of interval 8 is at most its claim. -/
private theorem lcPb_08 :
    closedForm (psiPieces (39 / 8192)) 1 (-(7 / 16)) ≤ ((67422613 / 1250000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 3 14 cb_encl_39_8 (by decide +kernel)

/-- The closed form `R(3/8)` of interval 8 is at most its claim. -/
private theorem lcRa_08 :
    closedForm lcChi_08 8 (3 / 8) ≤ ((102775397 / 2500000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 4 cb_encl_69_4 (by decide +kernel)

/-- The closed form `R(7/16)` of interval 8 is at most its claim. -/
private theorem lcRb_08 :
    closedForm lcChi_08 8 (7 / 16) ≤ ((98749561 / 2000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 2 cb_encl_137_8 (by decide +kernel)

/-- The closed form `N(3/8)` of interval 8 is at most its claim. -/
private theorem lcNa_08 :
    closedForm lcF_08 8 (3 / 8) ≤ ((81884645381 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 4 cb_encl_69_4 (by decide +kernel)

/-- The closed form `N(7/16)` of interval 8 is at most its claim. -/
private theorem lcNb_08 :
    closedForm lcF_08 8 (7 / 16) ≤ ((374497113 / 20000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 2 cb_encl_137_8 (by decide +kernel)

/-- The closed form `N0(3/8)` of interval 8 is at most its claim. -/
private theorem lcN0a_08 :
    closedForm lcG_08 8 (3 / 8) ≤ ((57268282797 / 10000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 4 cb_encl_69_4 (by decide +kernel)

/-- The closed form `N0(7/16)` of interval 8 is at most its claim. -/
private theorem lcN0b_08 :
    closedForm lcG_08 8 (7 / 16) ≤ ((31980159339 / 5000000000 : ℚ) : ℝ) :=
  closedForm_le_of_formCheck _ _ _ 16 2 cb_encl_137_8 (by decide +kernel)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for `19 / 4 ≤ s ≤ 39 / 8` with `3 < s ≤ 5`
(interval 8 of the certificate).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineCapDefectBound_of_cert` with the data and claims of interval 8 of `cert_K8.json` of the
scope note on #7406. -/
theorem lineCapDefectBound_cert08 (s : ℝ) (hsa : 19 / 4 ≤ s) (hsb : s ≤ 39 / 8) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapDefectBound s :=
  lineCapDefectBound_of_cert (μ := (39 / 8192)) (χ := lcChi_08) (f := lcF_08) (f00 := lcG_08)
    (δa := (3 / 8)) (δb := (7 / 16))
    (Pa := 624638651 / 10000000000)
    (Pb := 67422613 / 1250000000)
    (Ra := 102775397 / 2500000000)
    (Rb := 98749561 / 2000000000)
    (Na := 81884645381 / 5000000000)
    (Nb := 374497113 / 20000000)
    (N0a := 57268282797 / 10000000000)
    (N0b := 31980159339 / 5000000000)
    (D := 3052446698427 / 327680000000000) (N := 374497113 / 20000000)
    (N₀ := 31980159339 / 5000000000) (Ec := 1650499 / 500000) (η₀ := 81 / 512)
    (L := 193 / 10000) (F := 169 / 1250)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ ↦ by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lcPa_08 (by decide +kernel) lcPb_08
    (by decide +kernel) lcRa_08 (by decide +kernel) lcRb_08
    (by decide +kernel) lcNa_08 (by decide +kernel) lcNb_08
    (by decide +kernel) lcN0a_08 (by decide +kernel) lcN0b_08
    7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s (by push_cast; linarith)
    (by push_cast; linarith) hs3 hs5

end RiemannMasullo
