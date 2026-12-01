module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefect
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert00
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert01
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert02
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert03
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert04
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert05
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert06
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert07
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert08
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert09
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefectCert10

/-! # The Hermite-defect bound B1 for `3 < s ≤ 5`

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). The eleven intervals of the certificate
`cert_K8.json` of the scope note on #7406 (`Sec4b_LineCapDefectCert00` to `…Cert10`) cover
`(3, 5]`, so `LineCapDefectBound s` holds there (`lineCapDefectBound_of_three_lt`), and with the
reduction `lineCapHermiteDefect_of_defectBound` so does B1 (`lineCapHermiteDefect_of_three_lt`).
-/

@[expose] public noncomputable section

open NumberField

namespace RiemannMasullo

set_option quotPrecheck false

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The
one-dimensional bound `LineCapDefectBound s` holds for every `3 < s ≤ 5`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The intervals
`[23/8, 25/8]`, `[25/8, 13/4]`, …, `[79/16, 81/16]` of the certificate of the scope note on #7406
cover `(3, 5]`; on each, `lineCapDefectBound_of_cert` with the checked data of the interval. -/
theorem lineCapDefectBound_of_three_lt {s : ℝ} (hs3 : 3 < s) (hs5 : s ≤ 5) :
    LineCapDefectBound s := by
  rcases le_or_gt s (25 / 8) with h0 | h0
  · exact lineCapDefectBound_cert00 s (by linarith) h0 hs3 hs5
  rcases le_or_gt s (13 / 4) with h1 | h1
  · exact lineCapDefectBound_cert01 s h0.le h1 hs3 hs5
  rcases le_or_gt s (7 / 2) with h2 | h2
  · exact lineCapDefectBound_cert02 s h1.le h2 hs3 hs5
  rcases le_or_gt s (15 / 4) with h3 | h3
  · exact lineCapDefectBound_cert03 s h2.le h3 hs3 hs5
  rcases le_or_gt s (4) with h4 | h4
  · exact lineCapDefectBound_cert04 s h3.le h4 hs3 hs5
  rcases le_or_gt s (17 / 4) with h5 | h5
  · exact lineCapDefectBound_cert05 s h4.le h5 hs3 hs5
  rcases le_or_gt s (9 / 2) with h6 | h6
  · exact lineCapDefectBound_cert06 s h5.le h6 hs3 hs5
  rcases le_or_gt s (19 / 4) with h7 | h7
  · exact lineCapDefectBound_cert07 s h6.le h7 hs3 hs5
  rcases le_or_gt s (39 / 8) with h8 | h8
  · exact lineCapDefectBound_cert08 s h7.le h8 hs3 hs5
  rcases le_or_gt s (79 / 16) with h9 | h9
  · exact lineCapDefectBound_cert09 s h8.le h9 hs3 hs5
  exact lineCapDefectBound_cert10 s h9.le (by linarith) hs3 hs5

section Main

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker

variable (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)

local notation "H(" a ", " hα ", " hs ")" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "jets(" χ ")" => SpectralStripJetIndex (F := F) χ a α s
local notation "Bases(" χ ", " x ", " f ")" => (IsSpectralMarkushevichBasis x f ∧ ∀ j,
  spectralSobolevDualEmbedding F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). B1
(`LineCapHermiteDefect`) holds at width zero for every `3 < s ≤ 5` and every Markushevich basis
realizing the strip jets, with no hypothesis.
Reconstruction: The paper gives no estimate for the geometric component (p. 472).
`lineCapHermiteDefect_of_defectBound` with `lineCapDefectBound_of_three_lt`. -/
theorem lineCapHermiteDefect_of_three_lt (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (x : jets(χ) → H(a, hα, hs))
    (f : jets(χ) → StrongDual ℂ H(a, hα, hs)) (hb : Bases(χ, x, f)) (hline : α = 0)
    (hs3 : 3 < s) (hs5 : s ≤ 5) :
    LineCapHermiteDefect a hα hs χ x :=
  lineCapHermiteDefect_of_defectBound a hα hs χ hχ x f hb hline hs3 hs5
    (lineCapDefectBound_of_three_lt hs3 hs5)

end Main

end RiemannMasullo
