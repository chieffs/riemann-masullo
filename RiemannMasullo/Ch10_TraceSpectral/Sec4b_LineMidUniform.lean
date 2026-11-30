module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineThree
public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselCutoff
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing
import RiemannMasullo.Ch11_ShellStructure.Sec2a
import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernelBounds
import RiemannMasullo.ForMathlib.Analysis.Fourier.SecondOrderPlancherel

set_option maxSynthPendingDepth 3

/-! # Theorem 10.4.3.5(2) at width zero and `2 < s ≤ 3`, with a free isolation radius

Theorem 10.4.3.5(2), p. 472, `Isolated.spectralStripGeometricKernel_blocks_bddAbove`, at width
zero (`α = 0`) and Sobolev order `2 < s ≤ 3` (#7406). The near-constancy bounds of #7899
(`Isolated.spectralStripGeometricKernel_blocks_bddAbove_line_mid_flat`, `2 < s < 3`) and #7915
(`…_line_three_flat`, `s = 3`) assume a fixed isolation radius `δ`: no third zero of the type
within `δ` of the pair. This file rescales them with a free isolation radius `ρ ∈ (0, 1]` and
constants that do not depend on `ρ`; only the window of the near-constancy shrinks.

* The tails: `lineMidTail_bounds_uniform` of `BesselCutoff` is the `H²` bound of
  `lineMidTail_bounds` on the cut-off tails at radius `ρ`, with constants `O(ρ⁻⁵)`. The
  derivatives of the cut-off scale like `ρ⁻ʲ`, and the first three derivatives of the Bessel
  kernel on `|y| ≥ ρ/8` are `O(ρ⁻³ e^{-|y|/2})`.
* `lineMid_growth_uniform`, `lineMid_flat_core_uniform` and `lineMid_flat_uniform` (chunk R of
  the scope note on #7406): at `2 < s < 3`,
  `|M(t) - M(γ)| ≤ C B (|γ' - γ| / |t - γ|)^{s-2}` for `A₁ |γ' - γ| ≤ |t - γ| ≤ ε₀ ρ^k`,
  `k = ⌈10 / (3 - s)⌉`. The competitor is `lineMid_lift_of_tail` of `Sec4b_LineMid` with these
  tail constants. The kernel bounds `besselKernel_zero_sub_le` and `besselKernel_sub_shift_ge` do
  not depend on `ρ`, and the error of the competitor, `O(1) + O(a^{(s-1)/2} ρ⁻⁵ |h| / J)`, loses
  to the signal `c₁ a^{s-2} |h| / J` once `a^{(3-s)/2} ρ⁻⁵` is small.
* `lineThree_growth_uniform`, `lineThree_flat_core_uniform`, `lineThree_flat_uniform_exp`: the
  same at `s = 3`, in the log form of #7915, but with the window `ε₀ exp(-Y ρ⁻¹⁰)`. At `s = 3`
  the error has the same power of `a` as the signal and loses to it only by
  `(log a⁻¹)^{-1/2}`, so the tail constant `Ce(ρ)` must be beaten by `log a⁻¹ ≳ Ce(ρ)²`. The
  `H²` bound cannot give better than `Ce(ρ) ≳ ρ^{-1/2}` (`k'''(x) ~ 2/x` at `σ = 3/2`). The form
  with the polynomial window `ε₀ ρ^k` (chunk R₃ of the scope note) is `lineThree_flat_uniform` of
  `Sec4b_LineThreeRelSep`. It needs `Ce(ρ) = O((1 + log ρ⁻¹)^{1/2})` in `H^{3/2}`. The cutoff
  `lineMidBump` used here does not give that (its `H^{3/2}` constant is of order `log ρ⁻¹`); the
  logarithmic cutoff `lineThreeCutoff` of `BesselCutoffLog` does (`lineThreeTail_bounds`).

The open statement keeps its `sorry`; every result here assumes its conclusion with an explicit
bound `B`, read on the jets by `lineMid_jets_of_blocks_le`, which `Sec4b_Isolated` uses for #7899
and #7915. This file does not import `Sec4b_Isolated`. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## The competitor and the growth with a free isolation radius -/

section Adelic

open NumberField
open scoped NNReal ENNReal NumberField.AdeleRing InnerProductSpace

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

/-- `a^e ≤ ε^e ρ^m` for `0 < a ≤ ε ρ^N`, `0 < ρ ≤ 1`, `e ≥ 0` and `m ≤ N e`. -/
private theorem lineMid_rpow_window {ρ ε a e : ℝ} {N m : ℕ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha0 : 0 < a)
    (ha : a ≤ ε * ρ ^ N) (he : 0 ≤ e) (hm : (m : ℝ) ≤ N * e) : a ^ e ≤ ε ^ e * ρ ^ m := by
  have hε : 0 ≤ ε := by
    by_contra hneg
    push Not at hneg
    have : ε * ρ ^ N < 0 := mul_neg_of_neg_of_pos hneg (pow_pos hρ N)
    linarith
  calc a ^ e ≤ (ε * ρ ^ N) ^ e := Real.rpow_le_rpow ha0.le ha he
    _ = ε ^ e * ρ ^ ((N : ℝ) * e) := by
        rw [Real.mul_rpow hε (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    _ ≤ ε ^ e * ρ ^ (m : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hm)
          (Real.rpow_nonneg hε _)
    _ = ε ^ e * ρ ^ m := by rw [Real.rpow_natCast]

set_option maxHeartbeats 1600000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the growth step of the proof of the bound at width zero
and `2 < s < 3`). Growth of the transform of the lift outside a close pair, with constants
independent of the isolation radius. At width zero and order `2 < s < 3` there are `c_G > 0`,
`A₁ ≥ 1`, `ε₀ ∈ (0, 1/8]` and `k ≥ 1`, depending on `s` only, with the following property. Let
`ρ ∈ (0, 1]`, let `j, j'` be jets of one type at ordinates `γ ≠ γ'` with `|γ' - γ| ≤ ρ/4`, and
let every other jet of that type be at distance at least `ρ` from `γ`. Then the transform
`F(t) = ∫ S_a x_j · χ_ω e^{(ti) L}` satisfies `|F(t)| ≥ c_G (a / |γ' - γ|)^{s-2}` at every `t`
at distance `a ∈ [A₁ |γ' - γ|, ε₀ ρ^k]` beyond `γ` (on the side away from `γ'`).
Reconstruction: `lineMid_growth` (#7899) with the isolation radius `δ` replaced by a free
`ρ ∈ (0, 1]`. The constants of the cut-off tails are `O(ρ⁻⁵)`
(`lineMidTail_bounds_uniform`), so the error `⟨R_t - R_γ, u - ũ⟩` of the competitor is at most
`O(1) + O(a^{(s-1)/2} ρ⁻⁵ |h| / J)`. For `a ≤ ε₀ ρ^k` with `k ≥ 10/(3 - s)` the first part is
bounded independently of `ρ` and the second is at most a quarter of the signal
`c₁ |h| a^{s-2} / J`, because `a^{(3-s)/2} ρ⁻⁵ ≤ ε₀^{(3-s)/2}`. -/
theorem lineMid_growth_uniform (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : 0 ≤ s) (hs2 : 2 < s) (hs3 : s < 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ cG A₁ ε₀ : ℝ, ∃ N : ℕ, 0 < cG ∧ 1 ≤ A₁ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ 1 ≤ N ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ j j' : SpectralStripJetIndex χ a 0 s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ ρ / 4 →
      (∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → ρ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| →
        |t - j.val.2.2.1| ≤ ε₀ * ρ ^ N →
        cG * (|t - j.val.2.2.1| / |j'.val.2.2.1 - j.val.2.2.1|) ^ (s - 2) ≤
          ‖∫ g, ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val g *
            (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽‖ := by
  have hs1 : 1 < s := by linarith
  have hσ : 1 / 2 < s / 2 := by linarith
  obtain ⟨C₂, hC₂, hK2⟩ := besselKernel_zero_sub_le hσ (by linarith : s / 2 < 3 / 2)
  obtain ⟨c₁, hc₁, hK1⟩ := besselKernel_sub_shift_ge hσ (by linarith : s / 2 ≤ 3 / 2)
  obtain ⟨Ce₀, Cs₀, hCe₀, hCs₀, htail⟩ := lineMidTail_bounds_uniform hσ
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = besselKernel (s / 2) := ⟨_, rfl⟩
  have hk0 : 0 < k 0 := hk ▸ besselKernel_pos hσ 0
  have hpe : 2 * (s / 2) - 1 = s - 1 := by ring
  have hpe' : 2 * (s / 2) - 2 = s - 2 := by ring
  set K := 1 + Real.sqrt C₂ * ((Real.sqrt (k 0))⁻¹ + (Real.sqrt Real.pi)⁻¹ * (Cs₀ * (2 * k 0)⁻¹))
    with hKdef
  set Q := Real.sqrt C₂ * (Real.sqrt Real.pi)⁻¹ * Ce₀ with hQdef
  have hK : 0 ≤ K := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hc₁' : 0 < 3 * c₁ / 4 := by positivity
  obtain ⟨A₁, a₁, hA₁, ha₁, harith⟩ :=
    lineMid_growth_arith hs2 hs3 hc₁' hC₂ hK (le_refl (0 : ℝ))
  have h3s : 0 < 3 - s := by linarith
  have hq : 0 < c₁ / (4 * Q + 1) := div_pos hc₁ (by linarith)
  set ε₀ := min (min (1 / 8) a₁) ((c₁ / (4 * Q + 1)) ^ (2 / (3 - s))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (lt_min (by norm_num) ha₁) (Real.rpow_pos_of_pos hq _)
  have hε₀8 : ε₀ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀a : ε₀ ≤ a₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀q : ε₀ ^ ((3 - s) / 2) ≤ c₁ / (4 * Q + 1) := by
    have := Real.rpow_le_rpow hε₀0.le (min_le_right _ _ : ε₀ ≤ _) (by linarith : 0 ≤ (3 - s) / 2)
    rwa [← Real.rpow_mul hq.le, show 2 / (3 - s) * ((3 - s) / 2) = 1 by field_simp,
      Real.rpow_one] at this
  set N : ℕ := ⌈10 / (3 - s)⌉₊ with hN
  have hNc : 10 / (3 - s) ≤ N := Nat.le_ceil _
  have hN10 : (10 : ℝ) ≤ N := by
    have : 10 ≤ 10 / (3 - s) := by rw [le_div_iff₀ h3s]; linarith
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
  have hNs : ((5 : ℕ) : ℝ) ≤ N * ((3 - s) / 2) := by
    rw [div_le_iff₀ h3s] at hNc
    push_cast
    linarith
  have hNs' : ((5 : ℕ) : ℝ) ≤ N * ((s - 1) / 2) := by
    push_cast
    nlinarith
  refine ⟨3 * c₁ / 4 / (4 * C₂), A₁, ε₀, N, by positivity, hA₁, hε₀0, hε₀8, hN1,
    fun ρ hρ hρ1 j j' hsame hne hclose hiso ↦ ?_⟩
  have hρN : ρ ^ N ≤ ρ := pow_le_of_le_one hρ.le hρ1 (by omega)
  have hρN1 : ρ ^ N ≤ 1 := hρN.trans hρ1
  have hwin : ε₀ * ρ ^ N ≤ ρ / 8 := by
    calc ε₀ * ρ ^ N ≤ 1 / 8 * ρ := mul_le_mul hε₀8 hρN (by positivity) (by norm_num)
      _ = ρ / 8 := by ring
  have hwin1 : ε₀ * ρ ^ N ≤ 1 / 8 := hwin.trans (by linarith)
  obtain ⟨hD, v, hv_pair, hvγ, -, hdist⟩ :=
    lineMid_lift_of_tail a hα hI hs hs1 hs3.le χ hχ x f hb hρ (by positivity) (by positivity)
      (htail ρ hρ hρ1) j j' hsame hne hclose hiso
  rw [← hk] at hD hdist
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (lineTwoScalar F : ℝ) := ⟨_, rfl⟩
  rw [← hcdef] at hdist
  have hc : 0 < c := hcdef ▸ lineTwoScalar_pos
  set γ := j.val.2.2.1 with hγ
  set γ' := j'.val.2.2.1 with hγ'
  set h := γ' - γ with hh
  obtain ⟨R, hR⟩ : ∃ R : ℝ → W(s), R = lineSobRiesz hs1 (χ j.val.1) := ⟨_, rfl⟩
  rw [← hR] at hv_pair hvγ
  obtain ⟨u, hu⟩ : ∃ u : W(s), u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal
      (x j)).val := ⟨_, rfl⟩
  rw [← hu] at hvγ hdist
  rw [← hu]
  have hF (t : ℝ) : ∫ g, u g * (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) *
      (L g : ℂ))) ∂μ𝔽 = ⟪R t, u⟫_ℂ := by
    rw [hR, lineMid_riesz_eq_integral]
  intro t ht hA ha
  rw [hF]
  have hη : 0 < |h| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set D := k 0 - k h with hDdef
  have hDle : D ≤ C₂ * |h| ^ (s - 1) := by
    have := hK2 h
    rw [← hk, hpe] at this
    exact this
  set W := Ce₀ / ρ ^ 5 * |h| * (2 * D)⁻¹ + Cs₀ / ρ ^ 5 * (2 * k 0)⁻¹ with hW
  have hW0 : 0 ≤ W := by positivity
  set ad := |t - γ| with had
  have hηa : |h| ≤ ad := (le_mul_of_one_le_left hη.le hA₁).trans hA
  have had0 : 0 < ad := hη.trans_le hηa
  have ha1 : ad ≤ 1 / 2 := ha.trans (hwin1.trans (by norm_num))
  have haa : ad ≤ a₁ := ha.trans ((mul_le_of_le_one_right hε₀0.le hρN1).trans hε₀a)
  -- The error term.
  have herr : ‖⟪R t - R γ, u - v⟫_ℂ‖ ≤ (K - 1) + c₁ / 4 * |h| * ad ^ (s - 2) / (2 * D) := by
    have hRR : ‖R t - R γ‖ ^ 2 = 2 * c * (k 0 - k (t - γ)) := by
      rw [hR, hcdef, hk, lineMid_riesz_sub_norm_sq]
    have hka : k 0 - k (t - γ) ≤ C₂ * ad ^ (s - 1) := by
      have := hK2 (t - γ)
      rw [← hk, hpe] at this
      exact this
    have he : 0 ≤ (s - 1) / 2 := by linarith
    have hapow : ad ^ ((s - 1) / 2) ≤ 1 := Real.rpow_le_one had0.le (by linarith) he
    have hapow0 : 0 ≤ ad ^ ((s - 1) / 2) := Real.rpow_nonneg had0.le _
    have hsq : (ad ^ ((s - 1) / 2)) ^ 2 = ad ^ (s - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul had0.le]; congr 1; push_cast; ring
    set β₀ := (Real.sqrt (k 0))⁻¹ with hβ₀
    set β₁ := (Real.sqrt Real.pi)⁻¹ with hβ₁
    have hβ₀sq : β₀ ^ 2 = (k 0)⁻¹ := by rw [hβ₀, inv_pow, Real.sq_sqrt hk0.le]
    have hβ₁sq : β₁ ^ 2 = Real.pi⁻¹ := by rw [hβ₁, inv_pow, Real.sq_sqrt Real.pi_pos.le]
    have hβ₀0 : 0 ≤ β₀ := by positivity
    have hβ₁0 : 0 ≤ β₁ := by positivity
    have hX : ‖R t - R γ‖ * ‖u - v‖ ≤ Real.sqrt C₂ * ad ^ ((s - 1) / 2) * (β₀ + β₁ * W) := by
      have hr0 : 0 ≤ Real.sqrt C₂ * ad ^ ((s - 1) / 2) * (β₀ + β₁ * W) := by positivity
      refine (pow_le_pow_iff_left₀ (by positivity) hr0 two_ne_zero).mp ?_
      calc (‖R t - R γ‖ * ‖u - v‖) ^ 2 = (2 * c * (k 0 - k (t - γ))) * ‖u - v‖ ^ 2 := by
            rw [mul_pow, hRR]
        _ ≤ (2 * c * (C₂ * ad ^ (s - 1))) *
              ((2 * c * k 0)⁻¹ + (2 * Real.pi * c)⁻¹ * W ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hka (by positivity)) hdist (sq_nonneg _)
              (by positivity)
        _ = C₂ * ad ^ (s - 1) * ((k 0)⁻¹ + Real.pi⁻¹ * W ^ 2) := by
            field_simp
        _ ≤ C₂ * ad ^ (s - 1) * (β₀ + β₁ * W) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (β₀ + β₁ * W) ^ 2 = β₀ ^ 2 + 2 * β₀ * β₁ * W + β₁ ^ 2 * W ^ 2 := by ring
            rw [this, hβ₀sq, hβ₁sq]
            have : 0 ≤ 2 * β₀ * β₁ * W := by positivity
            linarith only [this]
        _ = (Real.sqrt C₂ * ad ^ ((s - 1) / 2) * (β₀ + β₁ * W)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC₂.le, hsq]
    have hinner := norm_inner_le_norm (𝕜 := ℂ) (R t - R γ) (u - v)
    have hρ5 : 0 < ρ ^ 5 := by positivity
    -- The two window bounds.
    have hP1 : ad ^ ((s - 1) / 2) ≤ ρ ^ 5 := by
      have h1 := lineMid_rpow_window hρ hρ1 had0 ha he hNs'
      have h2 : ε₀ ^ ((s - 1) / 2) ≤ 1 := Real.rpow_le_one hε₀0.le (by linarith) he
      exact h1.trans (mul_le_of_le_one_left hρ5.le h2)
    have hP2 : Q * ad ^ ((s - 1) / 2) ≤ c₁ / 4 * ad ^ (s - 2) * ρ ^ 5 := by
      have h1 := lineMid_rpow_window hρ hρ1 had0 ha (by linarith : (0 : ℝ) ≤ (3 - s) / 2) hNs
      have hsp : ad ^ ((s - 1) / 2) = ad ^ (s - 2) * ad ^ ((3 - s) / 2) := by
        rw [← Real.rpow_add had0]; congr 1; ring
      have hap2 : 0 ≤ ad ^ (s - 2) := Real.rpow_nonneg had0.le _
      have hQq : Q * (c₁ / (4 * Q + 1)) ≤ c₁ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      rw [hsp]
      calc Q * (ad ^ (s - 2) * ad ^ ((3 - s) / 2))
          ≤ Q * (ad ^ (s - 2) * (ε₀ ^ ((3 - s) / 2) * ρ ^ 5)) := by gcongr
        _ ≤ Q * (ad ^ (s - 2) * (c₁ / (4 * Q + 1) * ρ ^ 5)) := by gcongr
        _ = ad ^ (s - 2) * ρ ^ 5 * (Q * (c₁ / (4 * Q + 1))) := by ring
        _ ≤ ad ^ (s - 2) * ρ ^ 5 * (c₁ / 4) := by gcongr
        _ = c₁ / 4 * ad ^ (s - 2) * ρ ^ 5 := by ring
    have hsplit : Real.sqrt C₂ * ad ^ ((s - 1) / 2) * (β₀ + β₁ * W) =
        ad ^ ((s - 1) / 2) * (Real.sqrt C₂ * β₀) +
          ad ^ ((s - 1) / 2) / ρ ^ 5 * (Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹))) +
          Q * ad ^ ((s - 1) / 2) / ρ ^ 5 * |h| / (2 * D) := by
      rw [hW, hQdef, hβ₁]
      field_simp
      ring
    have hP0 : 0 ≤ Real.sqrt C₂ * β₀ := by positivity
    have hP0' : 0 ≤ Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹)) := by positivity
    have hKP : K - 1 = Real.sqrt C₂ * β₀ + Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹)) := by
      rw [hKdef, hβ₀, hβ₁]; ring
    have h1 : ad ^ ((s - 1) / 2) * (Real.sqrt C₂ * β₀) ≤ Real.sqrt C₂ * β₀ :=
      mul_le_of_le_one_left hP0 hapow
    have h2 : ad ^ ((s - 1) / 2) / ρ ^ 5 * (Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹))) ≤
        Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹)) :=
      mul_le_of_le_one_left hP0' ((div_le_one hρ5).mpr hP1)
    have h3 : Q * ad ^ ((s - 1) / 2) / ρ ^ 5 * |h| / (2 * D) ≤
        c₁ / 4 * |h| * ad ^ (s - 2) / (2 * D) := by
      have h4 : Q * ad ^ ((s - 1) / 2) / ρ ^ 5 ≤ c₁ / 4 * ad ^ (s - 2) := by
        rw [div_le_iff₀ hρ5]; exact hP2
      calc Q * ad ^ ((s - 1) / 2) / ρ ^ 5 * |h| / (2 * D)
          ≤ c₁ / 4 * ad ^ (s - 2) * |h| / (2 * D) := by gcongr
        _ = c₁ / 4 * |h| * ad ^ (s - 2) / (2 * D) := by ring
    linarith only [hinner, hX, hsplit, h1, h2, h3, hKP]
  -- The growth at `t`.
  have hβ : lineMidBump hρ (t - γ - h / 2) = 1 := by
    refine lineMidBump_eq_one hρ hclose ?_
    rw [sub_eq_add_neg (t - γ), lineMid_abs_add_of_mul_nonneg (by nlinarith), abs_neg, abs_div,
      abs_two]
    linarith
  have hdip : (2 * D)⁻¹ * (k ad - k (ad + |h|)) - 1 ≤ |lineMidDipole (s / 2) h γ t| := by
    have h1 := lineMidDipole_ge_far (h := h) (γ := γ) hσ ht
    rw [← hk] at h1
    exact (sub_le_self _ zero_le_one).trans (h1.trans (le_abs_self _))
  have hsplit : ⟪R t, u⟫_ℂ = ⟪R t, v⟫_ℂ + ⟪R t - R γ, u - v⟫_ℂ := by
    rw [inner_sub_left, hvγ, sub_zero, inner_sub_right]
    ring
  have hv : ‖⟪R t, v⟫_ℂ‖ = |lineMidDipole (s / 2) h γ t| := by
    rw [hv_pair, hβ, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hG : c₁ * |h| * ad ^ (s - 2) / (2 * D) ≤ (2 * D)⁻¹ * (k ad - k (ad + |h|)) := by
    have h1 := hK1 ad |h| hη hηa ha1
    rw [← hk, hpe'] at h1
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  set Λ₄ := c₁ / 4 * |h| * ad ^ (s - 2) / (2 * D) with hΛ₄
  have hΛ : 3 * c₁ / 4 * |h| * ad ^ (s - 2) / (2 * D) = c₁ * |h| * ad ^ (s - 2) / (2 * D) - Λ₄ := by
    rw [hΛ₄]; ring
  have hmain := harith |h| ad D ((2 * D)⁻¹ * (k ad - k (ad + |h|)) - Λ₄)
    (1 + ‖⟪R t - R γ, u - v⟫_ℂ‖ - Λ₄) hη hD hDle hA haa (by rw [hΛ]; linarith only [hG])
    (by rw [zero_mul, zero_mul, zero_div, add_zero]; linarith only [herr])
  have htri : ‖⟪R t, v⟫_ℂ‖ ≤ ‖⟪R t, u⟫_ℂ‖ + ‖⟪R t - R γ, u - v⟫_ℂ‖ := by
    have h1 := norm_sub_le (⟪R t, u⟫_ℂ) (⟪R t - R γ, u - v⟫_ℂ)
    have h2 : ⟪R t, u⟫_ℂ - ⟪R t - R γ, u - v⟫_ℂ = ⟪R t, v⟫_ℂ := by
      rw [hsplit, add_sub_cancel_right]
    rwa [h2] at h1
  linarith only [hmain, htri, hv, hdip]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the near-constancy step of the proof of the bound at
width zero and `2 < s < 3`). The near-constancy of the Mellin transform next to a close pair,
with constants independent of the configuration and of the isolation radius. At width zero and
order `2 < s < 3` there are `C`, `A₁ ≥ 1`, `ε₀ ∈ (0, 1/8]` and `k ≥ 1`, depending on `s` only,
with the following property. Let `ρ ∈ (0, 1]`, let `j, j'` be jets of one angular type at
ordinates `γ ≠ γ'`, and let every other jet of that type be at distance at least `ρ` from `γ`. If
the row of `j` is at most `B`, then `|M(t) - M(γ)| ≤ C B (|γ' - γ| / |t - γ|)^{s-2}` for every
`t` on the side of `γ` away from `γ'` with `A₁ |γ' - γ| ≤ |t - γ| ≤ ε₀ ρ^k`, where
`M = lineMellin (χ ω) φ`.
Reconstruction: `lineMid_flat_core` (#7899) with the isolation radius `δ` replaced by a free
`ρ ∈ (0, 1]`; the window forces `|γ' - γ| ≤ ρ/8`. The growth is `lineMid_growth_uniform`, and the
transform of `A(φ) u - M(γ) u` is `(M(t) - M(γ)) F(t)`, bounded by the row
(`lineMid_output_le`, `lineMid_jet_norm_ge`). -/
theorem lineMid_flat_core_uniform (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hα0 : α = 0) (hs2 : 2 < s) (hs3 : s < 3) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ C A₁ ε₀ : ℝ, ∃ N : ℕ, 0 ≤ C ∧ 1 ≤ A₁ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ 1 ≤ N ∧
      ∀ (B ρ : ℝ), 0 < ρ → ρ ≤ 1 → ∀ j j' : SpectralStripJetIndex χ a α s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      (∀ l : SpectralStripJetIndex χ a α s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → ρ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val -
          lineMellin (χ j.val.1) φ j.val.2.2.1 •
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ B →
      ∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| →
        |t - j.val.2.2.1| ≤ ε₀ * ρ ^ N →
        ‖lineMellin (χ j.val.1) φ t - lineMellin (χ j.val.1) φ j.val.2.2.1‖ ≤
          C * B * (|j'.val.2.2.1 - j.val.2.2.1| / |t - j.val.2.2.1|) ^ (s - 2) := by
  subst hα0
  have hs1 : 1 < s := by linarith
  obtain ⟨cG, A₁, ε₀, N, hcG, hA₁, hε₀, hε₀8, hN, hgrowth⟩ :=
    lineMid_growth_uniform a hα hI hs hs2 hs3 χ hχ x f hb
  refine ⟨1 / cG, A₁, ε₀, N, by positivity, hA₁, hε₀, hε₀8, hN,
    fun B ρ hρ hρ1 j j' hsame hne hiso hrow t ht hA ha ↦ ?_⟩
  have hη : 0 < |j'.val.2.2.1 - j.val.2.2.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hρN : ρ ^ N ≤ ρ := pow_le_of_le_one hρ.le hρ1 (by omega)
  have hclose : |j'.val.2.2.1 - j.val.2.2.1| ≤ ρ / 4 := by
    have h1 : |j'.val.2.2.1 - j.val.2.2.1| ≤ A₁ * |j'.val.2.2.1 - j.val.2.2.1| :=
      le_mul_of_one_le_left hη.le hA₁
    have h2 : ε₀ * ρ ^ N ≤ 1 / 8 * ρ := mul_le_mul hε₀8 hρN (by positivity) (by norm_num)
    linarith
  have hg := hgrowth ρ hρ hρ1 j j' hsame hne hclose hiso t ht hA ha
  have hlow := lineMid_jet_norm_ge a hα hI hs hs1 hs3.le χ f hb.2 j
  have hY := (lineMid_output_le hI hs hs1 φ (χ j.val.1) j.val.2.2.1 t
    ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val).trans
    ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrow)
  have hd : 0 < |t - j.val.2.2.1| := lt_of_lt_of_le (mul_pos (by linarith) hη) hA
  have key := lineMid_norm_le_of_mul hcG (Real.rpow_pos_of_pos (div_pos hd hη) _) hY hg
  rw [← Real.inv_rpow (div_pos hd hη).le, inv_div] at key
  exact key

end Adelic

/-! ## The endpoint `s = 3`

At `s = 3` the error of the competitor has the same power of `a` as the signal and loses to it
only by `(log a⁻¹)^{-1/2}` (`lineThree_growth_arith`). With the tail constants `O(ρ⁻⁵)` of
`lineMidTail_bounds_uniform` the window is therefore `a ≤ ε₀ exp(-Y ρ⁻¹⁰)`, not `ε₀ ρ^k`. -/

section AdelicThree

open NumberField
open scoped NNReal ENNReal NumberField.AdeleRing InnerProductSpace

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

/-- `e^{-x} ≤ x⁻¹` for `x > 0`. -/
private theorem lineThree_exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx ((by linarith [Real.add_one_le_exp x] : x ≤ Real.exp x))

set_option maxHeartbeats 800000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the growth step of the proof of the bound at width zero
and `s = 3`). Growth of the transform of the lift outside a close pair at `s = 3`, with constants
independent of the isolation radius `ρ ∈ (0, 1]` and a window `ε₀ exp(-Y ρ⁻¹⁰)`. There are
`c_G > 0`, `A₁ ≥ 1`, `ε₀ ∈ (0, 1/8]` and `Y ≥ 1` with the following property. Let `j, j'` be jets
of one type at ordinates `γ ≠ γ'` with `|γ' - γ| ≤ ρ/4`, and let every other jet of that type be
at distance at least `ρ` from `γ`. Then the transform `F(t) = ∫ S_a x_j · χ_ω e^{(ti) L}`
satisfies `|F(t)| ≥ c_G a log a⁻¹ / (|γ' - γ| log |γ' - γ|⁻¹)` at every `t` at distance
`a ∈ [A₁ |γ' - γ|, ε₀ exp(-Y ρ⁻¹⁰)]` beyond `γ` (on the side away from `γ'`).
Deviation: The window of the frozen statement `lineThree_flat_uniform` is `ε₀ ρ^k`; this one is
`ε₀ exp(-Y ρ⁻¹⁰)`. With the `H²` bound on the cut-off tails the dipole part of the competitor
costs `Ce ρ⁻⁵ |h| / J`, and at `s = 3` the error `Q ρ⁻⁵ a (1 + log a⁻¹)^{1/2} |h| / J` loses to
the signal `c₁ a log a⁻¹ |h| / J` only once `log a⁻¹ ≥ 32 Q² / (c₁² ρ¹⁰)`.
Reconstruction: `lineThree_growth` (#7915) with the isolation radius `δ` replaced by a free
`ρ ∈ (0, 1]`, the tail constants of `lineMidTail_bounds_uniform`, and the kernel bounds
`besselKernel_zero_sub_le_log`, `besselKernel_sub_shift_ge_log`, which do not depend on `ρ`. -/
theorem lineThree_growth_uniform (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : 0 ≤ s) (hs3 : s = 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ cG A₁ ε₀ Y : ℝ, 0 < cG ∧ 1 ≤ A₁ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ 1 ≤ Y ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ j j' : SpectralStripJetIndex χ a 0 s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ ρ / 4 →
      (∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → ρ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| →
        |t - j.val.2.2.1| ≤ ε₀ * Real.exp (-(Y / ρ ^ 10)) →
        cG * (|t - j.val.2.2.1| * Real.log |t - j.val.2.2.1|⁻¹ /
            (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹)) ≤
          ‖∫ g, ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val g *
            (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽‖ := by
  subst hs3
  have hs1 : (1 : ℝ) < 3 := by norm_num
  have hσ : (1 : ℝ) / 2 < 3 / 2 := by norm_num
  obtain ⟨C₂, hC₂, hK2⟩ := besselKernel_zero_sub_le_log
  obtain ⟨c₁, hc₁, hK1⟩ := besselKernel_sub_shift_ge_log
  obtain ⟨Ce₀, Cs₀, hCe₀, hCs₀, htail⟩ := lineMidTail_bounds_uniform hσ
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = besselKernel (3 / 2) := ⟨_, rfl⟩
  have hk0 : 0 < k 0 := hk ▸ besselKernel_pos hσ 0
  set K := 1 + Real.sqrt C₂ * ((Real.sqrt (k 0))⁻¹ + (Real.sqrt Real.pi)⁻¹ * (Cs₀ * (2 * k 0)⁻¹))
    with hKdef
  set Q := Real.sqrt C₂ * (Real.sqrt Real.pi)⁻¹ * Ce₀ with hQdef
  have hK : 0 ≤ K := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hc₁' : 0 < 3 * c₁ / 4 := by positivity
  obtain ⟨A₁, a₁, hA₁, ha₁, ha₁2, harith⟩ :=
    lineThree_growth_arith hc₁' hC₂ hK (le_refl (0 : ℝ))
  set Y := max 1 (32 * Q ^ 2 / c₁ ^ 2) with hY
  set ε₀ := min (1 / 8) a₁ with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by norm_num) ha₁
  have hε₀8 : ε₀ ≤ 1 / 8 := min_le_left _ _
  refine ⟨3 * c₁ / 4 / (8 * C₂), A₁, ε₀, Y, by positivity, hA₁, hε₀0, hε₀8, le_max_left _ _,
    fun ρ hρ hρ1 j j' hsame hne hclose hiso ↦ ?_⟩
  have hρ10 : 0 < ρ ^ 10 := by positivity
  have hρ101 : ρ ^ 10 ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hYρ : 0 < Y / ρ ^ 10 := div_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) hρ10
  have hexp1 : Real.exp (-(Y / ρ ^ 10)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hwin : ε₀ * Real.exp (-(Y / ρ ^ 10)) ≤ ε₀ := mul_le_of_le_one_right hε₀0.le hexp1
  obtain ⟨hD, v, hv_pair, hvγ, -, hdist⟩ :=
    lineMid_lift_of_tail a hα hI hs hs1 le_rfl χ hχ x f hb hρ (by positivity) (by positivity)
      (htail ρ hρ hρ1) j j' hsame hne hclose hiso
  rw [← hk] at hD hdist
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (lineTwoScalar F : ℝ) := ⟨_, rfl⟩
  rw [← hcdef] at hdist
  have hc : 0 < c := hcdef ▸ lineTwoScalar_pos
  set γ := j.val.2.2.1 with hγ
  set γ' := j'.val.2.2.1 with hγ'
  set h := γ' - γ with hh
  obtain ⟨R, hR⟩ : ∃ R : ℝ → W(3), R = lineSobRiesz hs1 (χ j.val.1) := ⟨_, rfl⟩
  rw [← hR] at hv_pair hvγ
  obtain ⟨u, hu⟩ : ∃ u : W(3), u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal
      (x j)).val := ⟨_, rfl⟩
  rw [← hu] at hvγ hdist
  rw [← hu]
  have hF (t : ℝ) : ∫ g, u g * (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) *
      (L g : ℂ))) ∂μ𝔽 = ⟪R t, u⟫_ℂ := by
    rw [hR, lineMid_riesz_eq_integral]
  intro t ht hA ha
  rw [hF]
  have hη : 0 < |h| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set D := k 0 - k h with hDdef
  set W := Ce₀ / ρ ^ 5 * |h| * (2 * D)⁻¹ + Cs₀ / ρ ^ 5 * (2 * k 0)⁻¹ with hW
  have hW0 : 0 ≤ W := by positivity
  set ad := |t - γ| with had
  have hηa : |h| ≤ ad := (le_mul_of_one_le_left hη.le hA₁).trans hA
  have had0 : 0 < ad := hη.trans_le hηa
  have ha8 : ad ≤ 1 / 8 := ha.trans (hwin.trans hε₀8)
  have ha1 : ad ≤ 1 := ha8.trans (by norm_num)
  have haa : ad ≤ a₁ := ha.trans (hwin.trans (min_le_right _ _))
  -- `log a⁻¹ ≥ Y ρ⁻¹⁰` and `a ≤ ρ¹⁰`.
  have hlogY : Y / ρ ^ 10 ≤ Real.log ad⁻¹ := by
    have h1 : ad ≤ Real.exp (-(Y / ρ ^ 10)) := ha.trans (mul_le_of_le_one_left
      (Real.exp_pos _).le (hε₀8.trans (by norm_num)))
    rw [Real.log_inv, le_neg]
    exact (Real.log_le_iff_le_exp had0).mpr h1
  have hexpρ : Real.exp (-(Y / ρ ^ 10)) ≤ ρ ^ 10 := by
    refine (lineThree_exp_neg_le_inv hYρ).trans ?_
    rw [inv_div, div_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_mul_of_one_le_right hρ10.le (le_max_left _ _)
  have hwinρ : ε₀ * Real.exp (-(Y / ρ ^ 10)) ≤ 1 / 8 * ρ ^ 10 :=
    mul_le_mul hε₀8 hexpρ (Real.exp_pos _).le (by norm_num)
  have hadρ : ad ≤ ρ ^ 10 := ha.trans (hwinρ.trans (by linarith))
  have had8 : ad ≤ ρ / 8 := by
    have : ρ ^ 10 ≤ ρ := pow_le_of_le_one hρ.le hρ1 (by norm_num)
    linarith
  have hY1 : 1 ≤ Y / ρ ^ 10 := by
    rw [le_div_iff₀ hρ10, one_mul]
    exact hρ101.trans (le_max_left _ _)
  -- The error term.
  have herr : ‖⟪R t - R γ, u - v⟫_ℂ‖ ≤
      (K - 1) + c₁ / 4 * |h| * ad * Real.log ad⁻¹ / (2 * D) := by
    have hlog0 : 0 ≤ Real.log ad⁻¹ := by
      rw [Real.log_inv, neg_nonneg]
      exact Real.log_nonpos had0.le ha1
    set ℓ := 1 + Real.log ad⁻¹ with hℓ
    have hℓ0 : 0 ≤ ℓ := by linarith
    have hRR : ‖R t - R γ‖ ^ 2 = 2 * c * (k 0 - k (t - γ)) := by
      rw [hR, hcdef, hk, lineMid_riesz_sub_norm_sq]
    have hka : k 0 - k (t - γ) ≤ C₂ * ad ^ 2 * ℓ := by
      have := hK2 (t - γ) (abs_pos.mp had0) ha1
      rw [← hk, ← sq_abs] at this
      exact this
    have hadℓ : ad ^ 2 * ℓ ≤ ad := by
      have hlog : Real.log ad⁻¹ ≤ ad⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr had0)
      have h1 : ad ^ 2 * ℓ ≤ ad ^ 2 * ad⁻¹ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h2 : ad ^ 2 * ad⁻¹ = ad := by field_simp
      linarith
    set S := Real.sqrt ℓ with hS
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hSsq : S ^ 2 = ℓ := Real.sq_sqrt hℓ0
    have hadS : ad * S ≤ 1 := by
      refine (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).mp ?_
      rw [mul_pow, hSsq, one_pow]
      linarith
    set β₀ := (Real.sqrt (k 0))⁻¹ with hβ₀
    set β₁ := (Real.sqrt Real.pi)⁻¹ with hβ₁
    have hβ₀sq : β₀ ^ 2 = (k 0)⁻¹ := by rw [hβ₀, inv_pow, Real.sq_sqrt hk0.le]
    have hβ₁sq : β₁ ^ 2 = Real.pi⁻¹ := by rw [hβ₁, inv_pow, Real.sq_sqrt Real.pi_pos.le]
    have hβ₀0 : 0 ≤ β₀ := by positivity
    have hβ₁0 : 0 ≤ β₁ := by positivity
    have hX : ‖R t - R γ‖ * ‖u - v‖ ≤ Real.sqrt C₂ * (ad * S) * (β₀ + β₁ * W) := by
      have hr0 : 0 ≤ Real.sqrt C₂ * (ad * S) * (β₀ + β₁ * W) := by positivity
      refine (pow_le_pow_iff_left₀ (by positivity) hr0 two_ne_zero).mp ?_
      calc (‖R t - R γ‖ * ‖u - v‖) ^ 2 = (2 * c * (k 0 - k (t - γ))) * ‖u - v‖ ^ 2 := by
            rw [mul_pow, hRR]
        _ ≤ (2 * c * (C₂ * ad ^ 2 * ℓ)) *
              ((2 * c * k 0)⁻¹ + (2 * Real.pi * c)⁻¹ * W ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hka (by positivity)) hdist (sq_nonneg _)
              (by positivity)
        _ = C₂ * ad ^ 2 * ℓ * ((k 0)⁻¹ + Real.pi⁻¹ * W ^ 2) := by
            field_simp
        _ ≤ C₂ * ad ^ 2 * ℓ * (β₀ + β₁ * W) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (β₀ + β₁ * W) ^ 2 = β₀ ^ 2 + 2 * β₀ * β₁ * W + β₁ ^ 2 * W ^ 2 := by ring
            rw [this, hβ₀sq, hβ₁sq]
            have : 0 ≤ 2 * β₀ * β₁ * W := by positivity
            linarith only [this]
        _ = (Real.sqrt C₂ * (ad * S) * (β₀ + β₁ * W)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₂.le, hSsq]
            ring
    have hinner := norm_inner_le_norm (𝕜 := ℂ) (R t - R γ) (u - v)
    have hρ5 : 0 < ρ ^ 5 := by positivity
    -- The two window bounds.
    have hP1 : ad * S ≤ ρ ^ 5 := by
      refine (pow_le_pow_iff_left₀ (by positivity) hρ5.le two_ne_zero).mp ?_
      calc (ad * S) ^ 2 = ad ^ 2 * ℓ := by rw [mul_pow, hSsq]
        _ ≤ ad := hadℓ
        _ ≤ ρ ^ 10 := hadρ
        _ = (ρ ^ 5) ^ 2 := by ring
    have hP2 : Q * S ≤ c₁ / 4 * Real.log ad⁻¹ * ρ ^ 5 := by
      have hL1 : 1 ≤ Real.log ad⁻¹ := hY1.trans hlogY
      have hLY : Y ≤ Real.log ad⁻¹ * ρ ^ 10 := by
        rw [div_le_iff₀ hρ10] at hlogY
        exact hlogY
      have hQY : 32 * Q ^ 2 ≤ c₁ ^ 2 * (Real.log ad⁻¹ * ρ ^ 10) := by
        have h1 : 32 * Q ^ 2 / c₁ ^ 2 ≤ Real.log ad⁻¹ * ρ ^ 10 := (le_max_right _ _).trans hLY
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, hSsq]
      have e : (c₁ / 4 * Real.log ad⁻¹ * ρ ^ 5) ^ 2 =
          c₁ ^ 2 * (Real.log ad⁻¹ * ρ ^ 10) * Real.log ad⁻¹ / 16 := by ring
      rw [e, hℓ]
      have hQ2 : 0 ≤ Q ^ 2 := sq_nonneg _
      have i1 : Q ^ 2 * 1 ≤ Q ^ 2 * Real.log ad⁻¹ := mul_le_mul_of_nonneg_left hL1 hQ2
      have i2 : 32 * Q ^ 2 * Real.log ad⁻¹ ≤ c₁ ^ 2 * (Real.log ad⁻¹ * ρ ^ 10) * Real.log ad⁻¹ :=
        mul_le_mul_of_nonneg_right hQY (by linarith)
      linarith
    have hsplit : Real.sqrt C₂ * (ad * S) * (β₀ + β₁ * W) =
        ad * S * (Real.sqrt C₂ * β₀) +
          ad * S / ρ ^ 5 * (Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹))) +
          ad * (Q * S) / ρ ^ 5 * |h| / (2 * D) := by
      rw [hW, hQdef, hβ₁]
      field_simp
      ring
    have hP0 : 0 ≤ Real.sqrt C₂ * β₀ := by positivity
    have hP0' : 0 ≤ Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹)) := by positivity
    have hKP : K - 1 = Real.sqrt C₂ * β₀ + Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹)) := by
      rw [hKdef, hβ₀, hβ₁]; ring
    have h1 : ad * S * (Real.sqrt C₂ * β₀) ≤ Real.sqrt C₂ * β₀ :=
      mul_le_of_le_one_left hP0 hadS
    have h2 : ad * S / ρ ^ 5 * (Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹))) ≤
        Real.sqrt C₂ * (β₁ * (Cs₀ * (2 * k 0)⁻¹)) :=
      mul_le_of_le_one_left hP0' ((div_le_one hρ5).mpr hP1)
    have h3 : ad * (Q * S) / ρ ^ 5 * |h| / (2 * D) ≤
        c₁ / 4 * |h| * ad * Real.log ad⁻¹ / (2 * D) := by
      have h4 : ad * (Q * S) / ρ ^ 5 ≤ c₁ / 4 * ad * Real.log ad⁻¹ := by
        rw [div_le_iff₀ hρ5]
        calc ad * (Q * S) ≤ ad * (c₁ / 4 * Real.log ad⁻¹ * ρ ^ 5) :=
              mul_le_mul_of_nonneg_left hP2 had0.le
          _ = c₁ / 4 * ad * Real.log ad⁻¹ * ρ ^ 5 := by ring
      calc ad * (Q * S) / ρ ^ 5 * |h| / (2 * D)
          ≤ c₁ / 4 * ad * Real.log ad⁻¹ * |h| / (2 * D) := by gcongr
        _ = c₁ / 4 * |h| * ad * Real.log ad⁻¹ / (2 * D) := by ring
    linarith only [hinner, hX, hsplit, h1, h2, h3, hKP]
  -- The growth at `t`.
  have hβ : lineMidBump hρ (t - γ - h / 2) = 1 := by
    refine lineMidBump_eq_one hρ hclose ?_
    rw [sub_eq_add_neg (t - γ), lineMid_abs_add_of_mul_nonneg (by nlinarith), abs_neg, abs_div,
      abs_two]
    linarith
  have hdip : (2 * D)⁻¹ * (k ad - k (ad + |h|)) - 1 ≤ |lineMidDipole (3 / 2) h γ t| := by
    have h1 := lineMidDipole_ge_far (h := h) (γ := γ) hσ ht
    rw [← hk] at h1
    exact (sub_le_self _ zero_le_one).trans (h1.trans (le_abs_self _))
  have hsplit : ⟪R t, u⟫_ℂ = ⟪R t, v⟫_ℂ + ⟪R t - R γ, u - v⟫_ℂ := by
    rw [inner_sub_left, hvγ, sub_zero, inner_sub_right]
    ring
  have hv : ‖⟪R t, v⟫_ℂ‖ = |lineMidDipole (3 / 2) h γ t| := by
    rw [hv_pair, hβ, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hDle : D ≤ C₂ * |h| ^ 2 * (1 + Real.log |h|⁻¹) := by
    have := hK2 h (abs_pos.mp hη) (hηa.trans ha1)
    rw [← hk, ← sq_abs] at this
    exact this
  have hG : c₁ * |h| * ad * Real.log ad⁻¹ / (2 * D) ≤ (2 * D)⁻¹ * (k ad - k (ad + |h|)) := by
    have h1 := hK1 ad |h| hη hηa ha1
    rw [← hk] at h1
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  set Λ₄ := c₁ / 4 * |h| * ad * Real.log ad⁻¹ / (2 * D) with hΛ₄
  have hΛ : 3 * c₁ / 4 * |h| * ad * Real.log ad⁻¹ / (2 * D) =
      c₁ * |h| * ad * Real.log ad⁻¹ / (2 * D) - Λ₄ := by
    rw [hΛ₄]; ring
  have hmain := harith |h| ad D ((2 * D)⁻¹ * (k ad - k (ad + |h|)) - Λ₄)
    (1 + ‖⟪R t - R γ, u - v⟫_ℂ‖ - Λ₄) hη hD hDle hA haa (by rw [hΛ]; linarith only [hG])
    (by rw [zero_mul, zero_mul, zero_mul, zero_div, add_zero]; linarith only [herr])
  have htri : ‖⟪R t, v⟫_ℂ‖ ≤ ‖⟪R t, u⟫_ℂ‖ + ‖⟪R t - R γ, u - v⟫_ℂ‖ := by
    have h1 := norm_sub_le (⟪R t, u⟫_ℂ) (⟪R t - R γ, u - v⟫_ℂ)
    have h2 : ⟪R t, u⟫_ℂ - ⟪R t - R γ, u - v⟫_ℂ = ⟪R t, v⟫_ℂ := by
      rw [hsplit, add_sub_cancel_right]
    rwa [h2] at h1
  linarith only [hmain, htri, hv, hdip]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the near-constancy step of the proof of the bound at
width zero and `s = 3`). The near-constancy of the Mellin transform next to a close pair at
`s = 3`, with constants independent of the configuration and of the isolation radius
`ρ ∈ (0, 1]`, in the window `A₁ |γ' - γ| ≤ |t - γ| ≤ ε₀ exp(-Y ρ⁻¹⁰)`:
`|M(t) - M(γ)| ≤ C B |γ' - γ| log |γ' - γ|⁻¹ / (|t - γ| log |t - γ|⁻¹)`.
Deviation: The window is `ε₀ exp(-Y ρ⁻¹⁰)`, not the `ε₀ ρ^k` of the frozen statement
`lineThree_flat_uniform` (see `lineThree_growth_uniform`).
Reconstruction: `lineThree_flat_core` (#7915) with the isolation radius `δ` replaced by a free
`ρ ∈ (0, 1]`; the growth is `lineThree_growth_uniform`. -/
theorem lineThree_flat_core_uniform (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hα0 : α = 0) (hs3 : s = 3) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ C A₁ ε₀ Y : ℝ, 0 ≤ C ∧ 1 ≤ A₁ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ 1 ≤ Y ∧
      ∀ (B ρ : ℝ), 0 < ρ → ρ ≤ 1 → ∀ j j' : SpectralStripJetIndex χ a α s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      (∀ l : SpectralStripJetIndex χ a α s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → ρ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val -
          lineMellin (χ j.val.1) φ j.val.2.2.1 •
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ B →
      ∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| →
        |t - j.val.2.2.1| ≤ ε₀ * Real.exp (-(Y / ρ ^ 10)) →
        ‖lineMellin (χ j.val.1) φ t - lineMellin (χ j.val.1) φ j.val.2.2.1‖ ≤
          C * B * (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹ /
            (|t - j.val.2.2.1| * Real.log |t - j.val.2.2.1|⁻¹)) := by
  subst hα0
  have hs1 : 1 < s := by rw [hs3]; norm_num
  obtain ⟨cG, A₁, ε₀, Y, hcG, hA₁, hε₀, hε₀8, hY, hgrowth⟩ :=
    lineThree_growth_uniform a hα hI hs hs3 χ hχ x f hb
  refine ⟨1 / cG, A₁, ε₀, Y, by positivity, hA₁, hε₀, hε₀8, hY,
    fun B ρ hρ hρ1 j j' hsame hne hiso hrow t ht hA ha ↦ ?_⟩
  have hη : 0 < |j'.val.2.2.1 - j.val.2.2.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hexp1 : Real.exp (-(Y / ρ ^ 10)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by linarith) (by positivity)))
  have hwin : ε₀ * Real.exp (-(Y / ρ ^ 10)) ≤ ε₀ := mul_le_of_le_one_right hε₀.le hexp1
  have hηd : |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| :=
    (le_mul_of_one_le_left hη.le hA₁).trans hA
  have hd1 : |t - j.val.2.2.1| < 1 := ha.trans_lt (hwin.trans_lt (by linarith))
  have hclose : |j'.val.2.2.1 - j.val.2.2.1| ≤ ρ / 4 := by
    have hρ10 : ρ ^ 10 ≤ ρ := pow_le_of_le_one hρ.le hρ1 (by norm_num)
    have hYρ : 0 < Y / ρ ^ 10 := div_pos (by linarith) (by positivity)
    have h1 : Real.exp (-(Y / ρ ^ 10)) ≤ ρ ^ 10 := by
      refine (lineThree_exp_neg_le_inv hYρ).trans ?_
      rw [inv_div, div_le_iff₀ (by linarith)]
      exact le_mul_of_one_le_right (by positivity) hY
    have h2 : ε₀ * Real.exp (-(Y / ρ ^ 10)) ≤ 1 / 8 * ρ :=
      mul_le_mul hε₀8 (h1.trans hρ10) (Real.exp_pos _).le (by norm_num)
    linarith
  have hg := hgrowth ρ hρ hρ1 j j' hsame hne hclose hiso t ht hA ha
  have hlow := lineMid_jet_norm_ge a hα hI hs hs1 hs3.le χ f hb.2 j
  have hY' := (lineMid_output_le hI hs hs1 φ (χ j.val.1) j.val.2.2.1 t
    ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val).trans
    ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrow)
  have hρpos : 0 < |t - j.val.2.2.1| * Real.log |t - j.val.2.2.1|⁻¹ /
      (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹) :=
    lineThree_ratio_pos (hη.trans_le hηd) hd1 hη (hηd.trans_lt hd1)
  have key := lineMid_norm_le_of_mul hcG hρpos hY' hg
  rw [inv_div] at key
  exact key

end AdelicThree

/-! ## The open statement at width zero and `2 < s < 3`, with a free isolation radius -/

section Blocks

open NumberField UniformSpace
open scoped NNReal NumberField.AdeleRing TensorProduct

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

local notation "mellin(" φ ", " η ", " w ")" =>
  (∫ g : C𝔽, (φ).val g * ideleClassNormTwist (η) (w) g ∂μ𝔽)

variable (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev F a hI hs₀
local notation "H(" a ", " hα ", " hs ")" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "Aφ(" φ ")" => hardySobolevTestAction (ideleClassTamagawaMeasure F)
  (continuousIdeleClassNorm F) (-α) α s hI hs₀ φ
local notation "Gₐ" => geometricProjection (F := F) a hα hs₀
local notation "order(" χ ", " a ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
  (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros(" χ ", " a ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ, a, z)}
local notation "jetCount(" χ ", " z ")" =>
  spectralStripMultiplicity α s (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jets(" χ ")" => SpectralStripJetIndex (F := F) χ a α s
local notation "jet(" χ ", " z ", " m ")" =>
  (⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩ : jets(χ))
local notation "Bases(" χ ", " x ", " f ")" => (IsSpectralMarkushevichBasis x f ∧ ∀ j,
  spectralSobolevDualEmbedding F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
local notation "geometricBlock(" φ ", " χ ", " x ", " f ", " z ")" =>
  (∑ m : Fin (jetCount(χ, z)),
    (⟨((f jet(χ, z, m)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m))))),
      smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _))
local notation "blocksBdd(" φ ", " χ ", " x ", " f ")" =>
  BddAbove (range fun K : Finset zeros(χ, a, α) ↦
    traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)))
local notation "lineDeriv(" φ ", " χ ", " z ")" =>
  ‖deriv (fun u : ℝ ↦ mellin(φ, χ (z).val.1, (u : ℂ) * Complex.I)) (z).val.2.2‖

/-- At a strip zero with a single retained jet, the geometric output of its basis vector is the
output of convolution minus the Mellin value times the lift. A copy of
`Isolated.spectralStripGeometricKernel_output_eq_sub_of_one_jet` without its unused section
hypotheses (`0 < a`, the enumerations `eχ`, `e` and their compatibilities): there they are part
of the statement, and this file does not import `Sec4b_Isolated`. -/
private theorem geometricOutput_eq_sub_of_one_jet (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (z : zeros(χ, a, α)) (m : Fin (jetCount(χ, z)))
    (hcount : jetCount(χ, z) ≤ 1) :
    Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m)))) = Aφ(φ) (Sₐ(x jet(χ, z, m))) -
      mellin(φ, χ z.val.1, ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)) •
        Sₐ(x jet(χ, z, m)) := by
  let T := spectralConvolution (F := F) a hI hs₀ φ
  let lift := (Θ₀).orthogonal.subtypeL.comp
    (Θ₀).quotientEquivOrthogonal.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoeff := spectralStripConvolution_jetCoefficients a hα hs χ x f hb.1 hb.2 φ
  have heigen : T (x jet(χ, z, m)) =
      mellin(φ, χ z.val.1, ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)) • x jet(χ, z, m) := by
    apply lineMid_eq_of_coords x f hb.1
    intro j
    let w : zeros(χ, a, α) :=
      ⟨(j.val.1, j.val.2.1, j.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα j⟩
    let n : Fin (jetCount(χ, w)) := ⟨j.val.2.2.2, j.property⟩
    change f jet(χ, w, n) (T (x jet(χ, z, m))) = f jet(χ, w, n)
      (mellin(φ, χ z.val.1, ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)) • x jet(χ, z, m))
    rw [map_smul, smul_eq_mul]
    by_cases hw : w = z
    · subst z
      have hnm : n = m := Fin.ext (by have := n.isLt; have := m.isLt; omega)
      rw [hnm, hb.1.1, mul_one]
      exact (hcoeff.2 w m).trans (spectralConvolution_mellin_integrable φ (χ w.val.1) _).2
    · have hne : (jet(χ, z, m) : jets(χ)) ≠ jet(χ, w, n) := by
        intro heq
        exact hw (Subtype.ext
          (congrArg (fun i : jets(χ) ↦ (i.val.1, i.val.2.1, i.val.2.2.1)) heq).symm)
      rw [hb.1.2.1 _ _ hne, mul_zero]
      exact hcoeff.1 w z hw n m
  have hsec (v : H(a, hα, hs)) : (Θ₀).mkQL (lift v) = v :=
    ((Θ₀).quotientEquivOrthogonal_symm_eq_mk _ ((Θ₀).quotientEquivOrthogonal v).property).symm.trans
      ((Θ₀).quotientEquivOrthogonal.symm_apply_apply v)
  have hp := DFunLike.congr_fun (spectralProjection_convolution_factor (F := F) a hα hs₀ φ)
    (lift (x jet(χ, z, m)))
  change spectralProjection (F := F) a hα hs₀ (Aφ(φ) (lift (x jet(χ, z, m)))) =
    lift (T ((Θ₀).mkQL (lift (x jet(χ, z, m))))) at hp
  rw [hsec, heigen, map_smul] at hp
  exact eq_sub_of_add_eq ((congrArg (Gₐ (Aφ(φ) (lift (x jet(χ, z, m)))) + ·) hp.symm).trans
    ((Θ₀).starProjection_add_starProjection_orthogonal _))

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the row bound of the proofs at width zero and
`1 < s ≤ 3`). The data of the near-constancy at width zero and order `1 < s ≤ 3`, in terms of
jets. Every strip zero `w` keeps exactly one jet, `jet(w, 0)`, by the boundary cutoff
`⌈(s - 1)/2⌉ = 1`. If the finite block sums are bounded by `B` in trace norm, the row of the jet
of `z` is at most `B`, with the eigenvalue written as `lineMellin`. If `z' ≠ z` is a zero of the
same type and every other zero of that type is at distance at least `δ` from `z`, the two jets
have distinct ordinates and every other jet of that type is at distance at least `δ`.
Deviation: The hypothesis on `B` is the conclusion of the case `α = 0`, `1 < s ≤ 3` of the open
statement, which keeps its `sorry`, with an explicit bound.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The block of a
zero with one jet is rank one, and its output is that of convolution minus the Mellin value times
the lift (`Isolated.spectralStripGeometricKernel_output_eq_sub_of_one_jet`). -/
theorem lineMid_jets_of_blocks_le (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs3 : s ≤ 3) {B : ℝ}
    (hB : ∀ K : Finset zeros(χ, a, α), traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)) ≤ B)
    {δ : ℝ} (z z' : zeros(χ, a, α)) (hsame : z'.val.1 = z.val.1) (hne : z' ≠ z)
    (hiso : ∀ w : zeros(χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
      δ ≤ |w.val.2.2 - z.val.2.2|) :
    ∃ (m₀ : Fin (jetCount(χ, z))) (_ : Fin (jetCount(χ, z'))),
      z'.val.2.2 ≠ z.val.2.2 ∧
      (∀ l : jets(χ), l.val.1 = z.val.1 → l.val.2.2.1 ≠ z.val.2.2 → l.val.2.2.1 ≠ z'.val.2.2 →
        δ ≤ |l.val.2.2.1 - z.val.2.2|) ∧
      ‖(f jet(χ, z, m₀)).comp (Θ₀).mkQL‖ *
        ‖Aφ(φ) (Sₐ(x jet(χ, z, m₀))) -
          lineMellin (χ z.val.1) φ z.val.2.2 • Sₐ(x jet(χ, z, m₀))‖ ≤ B := by
  have hline0 (w : zeros(χ, a, α)) : w.val.2.1 = 0 := by
    linarith only [w.property.1.1, w.property.1.2, hline]
  have hbd (w : zeros(χ, a, α)) : w.val.2.1 = -α ∨ w.val.2.1 = α :=
    Or.inl (by linarith only [w.property.1.1, w.property.1.2, hline])
  have hpos (w : zeros(χ, a, α)) : 0 < jetCount(χ, w) :=
    stripSpacing_zero_lt_multiplicity_boundary (χ w.val.1) hα (hbd w) hs w.property.2
  have hcount : jetCount(χ, z) = 1 := by
    refine le_antisymm ?_ (hpos z)
    rw [spectralStripMultiplicity_boundary hα (hbd z), spectralBoundaryMultiplicity]
    exact (Nat.min_le_right _ _).trans (Nat.ceil_le.mpr (by norm_num; linarith))
  let m₀ : Fin (jetCount(χ, z)) := ⟨0, hpos z⟩
  refine ⟨m₀, ⟨0, hpos z'⟩, fun h ↦ hne (Subtype.ext (Prod.ext hsame
    (Prod.ext ((hline0 z').trans (hline0 z).symm) h))), fun l hl1 hlz hlz' ↦ ?_, ?_⟩
  · let w : zeros(χ, a, α) :=
      ⟨(l.val.1, l.val.2.1, l.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα l⟩
    exact hiso w hl1 (fun h ↦ hlz (congrArg (fun v : zeros(χ, a, α) ↦ v.val.2.2) h))
      (fun h ↦ hlz' (congrArg (fun v : zeros(χ, a, α) ↦ v.val.2.2) h))
  have hrow : ‖(f jet(χ, z, m₀)).comp (Θ₀).mkQL‖ *
      ‖Aφ(φ) (Sₐ(x jet(χ, z, m₀))) -
        mellin(φ, χ z.val.1, ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)) •
          Sₐ(x jet(χ, z, m₀))‖ ≤ B := by
    have h1 : traceNorm (∑ w ∈ ({z} : Finset zeros(χ, a, α)),
        geometricBlock(φ, χ, x, f, w)) ≤ B := hB {z}
    rw [Finset.sum_singleton] at h1
    have hsum : geometricBlock(φ, χ, x, f, z) =
        (⟨((f jet(χ, z, m₀)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀))))),
          smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _) := by
      refine Finset.sum_eq_single m₀ (fun m _ hm ↦ absurd (Fin.ext ?_) hm) (by simp)
      have := lt_of_lt_of_eq m.isLt hcount
      change m.val = 0
      omega
    rw [hsum, traceNorm_smulRight, geometricOutput_eq_sub_of_one_jet a hα hs φ χ x f hb z m₀
      hcount.le] at h1
    exact h1
  have hMz : mellin(φ, χ z.val.1, ((z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)) =
      lineMellin (χ z.val.1) φ z.val.2.2 := by
    simp only [lineMellin, hline0 z, Complex.ofReal_zero, zero_add]
  rwa [hMz] at hrow

/-- Paper: Theorem 10.4.3.5(2), p. 472, at `α = 0` and `2 < s < 3`. Chunk R of the scope note
on #7406 (forward, one test, pairs). The near-constancy of #7899
(`spectralStripGeometricKernel_blocks_bddAbove_line_mid_flat`) with the isolation radius `δ`
replaced by any `ρ ∈ (0, 1]` and constants independent of `ρ`; only the window shrinks
polynomially, to `|t - γ| ≤ ε₀ ρ^k`.
Deviation: This is a consequence of the case `α = 0`, `2 < s < 3` of the open statement, which
keeps its `sorry`; the hypothesis on `B` is that statement's conclusion with an explicit bound.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This rescales
`spectralStripGeometricKernel_blocks_bddAbove_line_mid_flat` (#7899) with a free isolation radius
`ρ`: the tail constants of the cut-off at radius `ρ/4` are `O(ρ⁻⁵)`
(`lineMidTail_bounds_uniform`), the kernel bounds `besselKernel_zero_sub_le` and
`besselKernel_sub_shift_ge` do not depend on `ρ`, and the growth `lineMid_growth_uniform` holds for
`A₁ |γ' - γ| ≤ |t - γ| ≤ ε₀ ρ^k` with `k = ⌈10 / (3 - s)⌉`. The row bound and
`lineMid_output_le` then give the near-constancy as in `lineMid_flat_core`. -/
theorem lineMid_flat_uniform (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs2 : 2 < s) (hs3 : s < 3) :
    ∃ C A₁ ε₀ : ℝ, ∃ k : ℕ, 0 < ε₀ ∧ ∀ B : ℝ,
      (∀ K : Finset zeros(χ, a, α), traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)) ≤ B) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
        (∀ w : zeros(χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
          ρ ≤ |w.val.2.2 - z.val.2.2|) →
        ∀ t : ℝ, (t - z.val.2.2) * (z'.val.2.2 - z.val.2.2) ≤ 0 →
          A₁ * |z'.val.2.2 - z.val.2.2| ≤ |t - z.val.2.2| → |t - z.val.2.2| ≤ ε₀ * ρ ^ k →
          ‖mellin(φ, χ z.val.1, (t : ℂ) * Complex.I) -
              mellin(φ, χ z.val.1, (z.val.2.2 : ℂ) * Complex.I)‖ ≤
            C * B * (|z'.val.2.2 - z.val.2.2| / |t - z.val.2.2|) ^ (s - 2) := by
  obtain ⟨C, A₁, ε₀, N, -, -, hε₀, -, -, hflat⟩ :=
    lineMid_flat_core_uniform a hα hI hs₀ hline hs2 hs3 φ χ hχ x f hb
  refine ⟨C, A₁, ε₀, N, hε₀, fun B hB ρ hρ hρ1 z z' hsame hne hiso t ht hA ha ↦ ?_⟩
  obtain ⟨m₀, m₀', hne', hiso', hrow⟩ :=
    lineMid_jets_of_blocks_le a hα hs φ χ x f hb hline hs3.le hB z z' hsame hne hiso
  exact hflat B ρ hρ hρ1 jet(χ, z, m₀) jet(χ, z', m₀') hsame hne' hiso' hrow t ht hA ha

/-- Paper: Theorem 10.4.3.5(2), p. 472, at `α = 0` and `s = 3`. What the proof of #7915 gives
with a free isolation radius `ρ ∈ (0, 1]`: the near-constancy of the Mellin transform of the test
next to a close pair of zeros of one angular type,
`|M(t) - M(γ)| ≤ C B η log η⁻¹ / (a log a⁻¹)` for `A₁ η ≤ a ≤ ε₀ exp(-Y ρ⁻¹⁰)`, where
`η = |γ' - γ|` and `a = |t - γ|`, with `C, A₁, ε₀, Y` independent of `ρ` and of the
configuration of the other zeros.
Deviation: The window is `ε₀ exp(-Y ρ⁻¹⁰)`, not the polynomial window `ε₀ ρ^k` of
`lineMid_flat_uniform`. The form with the polynomial window (chunk R₃ of the scope note on
#7406) is `lineThree_flat_uniform` of `Sec4b_LineThreeRelSep`; it needs an `H^{3/2}` bound
`Ce(ρ) = O((1 + log ρ⁻¹)^{1/2})` on the cut-off Bessel dipole, which holds for the logarithmic
cutoff of `lineThreeTail_bounds` but not for `lineMidBump`. At `s = 3` the error of the
competitor loses to the signal only by `(log a⁻¹)^{-1/2}`, so a tail constant `Ce(ρ)` costs
`log a⁻¹ ≳ Ce(ρ)²`; the `H²` bound gives `Ce(ρ) = O(ρ⁻⁵)`, and it cannot do better than
`ρ^{-1/2}`, since `k'''(x) ~ 2/x`. The open statement at `α = 0`, `s = 3` keeps its `sorry`;
the hypothesis on `B` is that statement's conclusion with an explicit bound.
Reconstruction: This rescales `spectralStripGeometricKernel_blocks_bddAbove_line_three_flat`
(#7915) with a free isolation radius, by `lineThree_flat_core_uniform` and the rank-one row of the
jet of `z`. -/
theorem lineThree_flat_uniform_exp (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hthree : s = 3) :
    ∃ C A₁ ε₀ Y : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 1 ≤ A₁ ∧ 1 ≤ Y ∧ ∀ B : ℝ,
      (∀ K : Finset zeros(χ, a, α), traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)) ≤ B) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
        (∀ w : zeros(χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
          ρ ≤ |w.val.2.2 - z.val.2.2|) →
        ∀ t : ℝ, (t - z.val.2.2) * (z'.val.2.2 - z.val.2.2) ≤ 0 →
          A₁ * |z'.val.2.2 - z.val.2.2| ≤ |t - z.val.2.2| →
          |t - z.val.2.2| ≤ ε₀ * Real.exp (-(Y / ρ ^ 10)) →
          ‖mellin(φ, χ z.val.1, (t : ℂ) * Complex.I) -
              mellin(φ, χ z.val.1, (z.val.2.2 : ℂ) * Complex.I)‖ ≤
            C * B * (|z'.val.2.2 - z.val.2.2| * Real.log |z'.val.2.2 - z.val.2.2|⁻¹ /
              (|t - z.val.2.2| * Real.log |t - z.val.2.2|⁻¹)) := by
  obtain ⟨C, A₁, ε₀, Y, -, hA₁, hε₀, hε₀8, hY, hflat⟩ :=
    lineThree_flat_core_uniform a hα hI hs₀ hline hthree φ χ hχ x f hb
  refine ⟨C, A₁, ε₀, Y, hε₀, by linarith, hA₁, hY,
    fun B hB ρ hρ hρ1 z z' hsame hne hiso t ht hA ha ↦ ?_⟩
  obtain ⟨m₀, m₀', hne', hiso', hrow⟩ :=
    lineMid_jets_of_blocks_le a hα hs φ χ x f hb hline hthree.le hB z z' hsame hne hiso
  exact hflat B ρ hρ hρ1 jet(χ, z, m₀) jet(χ, z', m₀') hsame hne' hiso' hrow t ht hA ha

end Blocks

end RiemannMasullo
