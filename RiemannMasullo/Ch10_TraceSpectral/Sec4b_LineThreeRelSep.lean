module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineRelSep
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing
import RiemannMasullo.Ch11_ShellStructure.Sec2a
import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernelBounds
import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselCutoffLog
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxSynthPendingDepth 3

/-! # Relative separation of the zeros on the line at width zero and `s = 3`

Theorem 10.4.3.5(2), p. 472 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove`), at width
zero (`α = 0`) and Sobolev order `s = 3`, for every test (#7406). `Sec4b_LineMidUniform` proves
the near-constancy at `s = 3` with a free isolation radius `ρ` only in the window
`ε₀ exp(-Y ρ⁻¹⁰)` (`lineThree_flat_uniform_exp`), which is too small for the relative separation
of `Sec4b_LineRelSep`. This file proves it in the polynomial window `ε₀ ρ^k` (chunk R₃ of the
scope note on #7406) and derives relative polynomial separation of the zeros (`LineRelPolySep`)
at `s = 3`, as `Sec4b_LineRelSep` does for `2 < s < 3`.

* The competitor is `lineMid_lift_of_cutoff` with the logarithmic cutoff `lineThreeCutoff ρ` of
  `BesselCutoffLog`, whose tail costs `(|A| C₀ (1 + log ρ⁻¹)^{1/2} |h| + |B| C₁ ρ^{-m})²` in the
  weighted norm at order `s = 3` (`lineThreeTail_bounds`). At `s = 3` the error of the competitor
  loses to the signal only by `(log a⁻¹)^{-1/2}`, so the tail constant `C₀ (1 + log ρ⁻¹)^{1/2}`
  is beaten once `log a⁻¹ ≥ Y (1 + log ρ⁻¹)`, that is for `a ≤ e^{-Y} ρ^Y`. With the cutoff
  `lineMidBump` the constant is of order `log ρ⁻¹` and the window only `exp(-Y (log ρ⁻¹)²)`.
* `lineThree_growth_uniform_pow`, `lineThree_flat_core_uniform_pow`, `lineThree_flat_uniform`: the
  growth and the near-constancy at `s = 3` in the window `A₁ |γ' - γ| ≤ |t - γ| ≤ ε₀ ρ^k`.
* `forall_flat_of_blocks_bddAbove_line_three`, `lineTypeRelSep_of_blocks_bddAbove_line_three`,
  `lineRelPolySep_test_of_blocks_bddAbove_line_three`,
  `lineRelPolySep_of_blocks_bddAbove_line_three_of_finite`: the open statement at `α = 0`,
  `s = 3`, for every test and every basis, implies the hypothesis of
  `lineTypeRelSep_of_forall_flat` with `θ = 1/2`, hence relative polynomial separation.

The open statement keeps its `sorry`; every result here assumes its conclusion with an explicit
bound `B`. This file does not import `Sec4b_Isolated`.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## The growth and the near-constancy at `s = 3` with a polynomial window -/

section AdelicThreePow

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

set_option maxHeartbeats 800000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the growth step of the proof of the bound at width zero
and `s = 3`). Growth of the transform of the lift outside a close pair at `s = 3`, with constants
independent of the isolation radius `ρ ∈ (0, 1]` and the polynomial window `ε₀ ρ^N`. There are
`c_G > 0`, `A₁ ≥ 1`, `ε₀ ∈ (0, 1/8]` and `N ≥ 2` with the following property. Let `j, j'` be jets
of one type at ordinates `γ ≠ γ'`, and let every other jet of that type be at distance at least
`ρ` from `γ`. Then the transform `F(t) = ∫ S_a x_j · χ_ω e^{(ti) L}` satisfies
`|F(t)| ≥ c_G a log a⁻¹ / (|γ' - γ| log |γ' - γ|⁻¹)` at every `t` at distance
`a ∈ [A₁ |γ' - γ|, ε₀ ρ^N]` beyond `γ` (on the side away from `γ'`).
Reconstruction: `lineThree_growth_uniform` with the competitor `lineMid_lift_of_cutoff` for the
logarithmic cutoff `lineThreeCutoff ρ` (`lineThreeTail_bounds`) instead of `lineMidBump`. The error
of the competitor is at most `O(1) + Q (1 + log ρ⁻¹)^{1/2} a (1 + log a⁻¹)^{1/2} |h| / J`, and it
loses to a quarter of the signal `c₁ a log a⁻¹ |h| / J` once
`log a⁻¹ ≥ 32 Q² (1 + log ρ⁻¹) / c₁²`, which `a ≤ ε₀ ρ^N` gives with `ε₀ ≤ e^{-Y}` and `N ≥ Y`. -/
theorem lineThree_growth_uniform_pow (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : 0 ≤ s) (hs3 : s = 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ cG A₁ ε₀ : ℝ, ∃ N : ℕ, 0 < cG ∧ 1 ≤ A₁ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ 2 ≤ N ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ j j' : SpectralStripJetIndex χ a 0 s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      (∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → ρ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| →
        |t - j.val.2.2.1| ≤ ε₀ * ρ ^ N →
        cG * (|t - j.val.2.2.1| * Real.log |t - j.val.2.2.1|⁻¹ /
            (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹)) ≤
          ‖∫ g, ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val g *
            (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽‖ := by
  subst hs3
  have hs1 : (1 : ℝ) < 3 := by norm_num
  have hσ : (1 : ℝ) / 2 < 3 / 2 := by norm_num
  obtain ⟨C₂, hC₂, hK2⟩ := besselKernel_zero_sub_le_log
  obtain ⟨c₁, hc₁, hK1⟩ := besselKernel_sub_shift_ge_log
  obtain ⟨C₀, C₁, m, hC₀, hC₁, htail⟩ := lineThreeTail_bounds
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = besselKernel (3 / 2) := ⟨_, rfl⟩
  have hk0 : 0 < k 0 := hk ▸ besselKernel_pos hσ 0
  set K := 1 + Real.sqrt C₂ * ((Real.sqrt (k 0))⁻¹ + (Real.sqrt Real.pi)⁻¹ * (C₁ * (2 * k 0)⁻¹))
    with hKdef
  set Q := Real.sqrt C₂ * (Real.sqrt Real.pi)⁻¹ * C₀ with hQdef
  have hK : 0 ≤ K := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hc₁' : 0 < 3 * c₁ / 4 := by positivity
  obtain ⟨A₁, a₁, hA₁, ha₁, ha₁2, harith⟩ :=
    lineThree_growth_arith hc₁' hC₂ hK (le_refl (0 : ℝ))
  set Y := max 1 (32 * Q ^ 2 / c₁ ^ 2) with hY
  have hY1 : 1 ≤ Y := le_max_left _ _
  set ε₀ := min (min (1 / 16) a₁) (Real.exp (-Y)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (lt_min (by norm_num) ha₁) (Real.exp_pos _)
  have hε₀16 : ε₀ ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀a : ε₀ ≤ a₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀Y : ε₀ ≤ Real.exp (-Y) := min_le_right _ _
  set N : ℕ := max (2 * m + 2) ⌈Y⌉₊ with hN
  have hN2 : 2 ≤ N := (by omega : 2 ≤ 2 * m + 2).trans (le_max_left _ _)
  have hNm : 2 * m ≤ N := (by omega : 2 * m ≤ 2 * m + 2).trans (le_max_left _ _)
  have hNY : Y ≤ N := (Nat.le_ceil Y).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨3 * c₁ / 4 / (8 * C₂), A₁, ε₀, N, by positivity, hA₁, hε₀0, by linarith, hN2,
    fun ρ hρ hρ1 j j' hsame hne hiso ↦ ?_⟩
  intro t ht hA ha
  -- The window.
  have hη0 : 0 < |j'.val.2.2.1 - j.val.2.2.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hηa0 : |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| :=
    (le_mul_of_one_le_left hη0.le hA₁).trans hA
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρN : ρ ^ N ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ.le hρ1 hN2
  have hwin : ε₀ * ρ ^ N ≤ ρ ^ 2 / 16 := by
    calc ε₀ * ρ ^ N ≤ 1 / 16 * ρ ^ 2 := mul_le_mul hε₀16 hρN (by positivity) (by norm_num)
      _ = ρ ^ 2 / 16 := by ring
  have hclose : |j'.val.2.2.1 - j.val.2.2.1| ≤ ρ ^ 2 / 8 := by linarith
  -- The competitor with the logarithmic cutoff.
  set Ce := C₀ * Real.sqrt (1 + Real.log ρ⁻¹) with hCe
  set Cs := C₁ / ρ ^ m with hCs
  have hw : ∀ h : ℝ, 0 < |h| → |h| ≤ ρ ^ 2 / 8 →
      lineThreeCutoff ρ (-(h / 2)) = 0 ∧ lineThreeCutoff ρ (h / 2) = 0 ∧
        ∀ y : ℝ, ρ ≤ |y| → lineThreeCutoff ρ (y - h / 2) = 1 := by
    intro h _ hh
    have hh2 : |h / 2| ≤ ρ ^ 2 / 8 := by
      rw [abs_div, abs_two]; linarith [abs_nonneg h]
    refine ⟨lineThreeCutoff_eq_zero hρ hρ1 (by rwa [abs_neg]),
      lineThreeCutoff_eq_zero hρ hρ1 hh2, fun y hy ↦ lineThreeCutoff_eq_one hρ hρ1 ?_⟩
    have h1 := abs_sub_abs_le_abs_sub y (h / 2)
    have h2 : ρ ^ 2 / 8 ≤ ρ / 8 := by nlinarith
    linarith
  obtain ⟨hD, v, hv_pair, hvγ, -, hdist⟩ :=
    lineMid_lift_of_cutoff a hα hI hs hs1 le_rfl χ hχ x f hb (δ := ρ) (η₀ := ρ ^ 2 / 8)
      (lineThreeCutoff ρ) (by positivity : 0 ≤ Ce) (by positivity : 0 ≤ Cs) hw
      (fun h A B γ hh0 hh ↦ htail ρ hρ hρ1 h A B γ hh0 hh) j j' hsame hne hclose hiso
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
  rw [hF]
  have hη : 0 < |h| := hη0
  set D := k 0 - k h with hDdef
  set W := Ce * |h| * (2 * D)⁻¹ + Cs * (2 * k 0)⁻¹ with hW
  have hW0 : 0 ≤ W := by positivity
  set ad := |t - γ| with had
  have hηa : |h| ≤ ad := hηa0
  have had0 : 0 < ad := hη.trans_le hηa
  have ha8 : ad ≤ 1 / 8 := by
    have : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
    linarith
  have ha1 : ad ≤ 1 := ha8.trans (by norm_num)
  have haa : ad ≤ a₁ := ha.trans ((mul_le_of_le_one_right hε₀0.le
    (pow_le_one₀ hρ.le hρ1)).trans hε₀a)
  -- `log a⁻¹ ≥ Y (1 + log ρ⁻¹)` and `a ≤ ρ^{2m}`.
  have hLρ : 0 ≤ Real.log ρ⁻¹ := Real.log_nonneg (one_le_inv₀ hρ |>.mpr hρ1)
  have hlogY : Y * (1 + Real.log ρ⁻¹) ≤ Real.log ad⁻¹ := by
    have h1 : ad ≤ Real.exp (-Y) * ρ ^ N := ha.trans (mul_le_mul_of_nonneg_right hε₀Y
      (by positivity))
    have h2 : Real.log ad ≤ -Y + N * Real.log ρ := by
      rw [← Real.log_exp (-Y), ← Real.log_pow, ← Real.log_mul (Real.exp_pos _).ne'
        (by positivity)]
      exact Real.log_le_log had0 h1
    have h3 : (N : ℝ) * Real.log ρ⁻¹ ≥ Y * Real.log ρ⁻¹ := mul_le_mul_of_nonneg_right hNY hLρ
    simp only [Real.log_inv] at h3 ⊢
    linarith
  have hlog1 : 1 ≤ Real.log ad⁻¹ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hY1) (by linarith : (0 : ℝ) ≤ 1 + Real.log ρ⁻¹)]
  have hadρ : ad ≤ (ρ ^ m) ^ 2 := by
    rw [← pow_mul]
    calc ad ≤ ε₀ * ρ ^ N := ha
      _ ≤ 1 * ρ ^ (m * 2) := mul_le_mul (hε₀16.trans (by norm_num))
          (pow_le_pow_of_le_one hρ.le hρ1 (by omega)) (by positivity) zero_le_one
      _ = ρ ^ (m * 2) := one_mul _
  -- The error term.
  have herr : ‖⟪R t - R γ, u - v⟫_ℂ‖ ≤
      (K - 1) + c₁ / 4 * |h| * ad * Real.log ad⁻¹ / (2 * D) := by
    have hlog0 : 0 ≤ Real.log ad⁻¹ := by linarith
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
    have hρm : 0 < ρ ^ m := by positivity
    set Lρ := Real.sqrt (1 + Real.log ρ⁻¹) with hLρdef
    have hLρ0 : 0 ≤ Lρ := Real.sqrt_nonneg _
    have hLρsq : Lρ ^ 2 = 1 + Real.log ρ⁻¹ := Real.sq_sqrt (by linarith)
    -- The two window bounds.
    have hP1 : ad * S ≤ ρ ^ m := by
      refine (pow_le_pow_iff_left₀ (by positivity) hρm.le two_ne_zero).mp ?_
      calc (ad * S) ^ 2 = ad ^ 2 * ℓ := by rw [mul_pow, hSsq]
        _ ≤ ad := hadℓ
        _ ≤ (ρ ^ m) ^ 2 := hadρ
    have hP2 : Q * Lρ * S ≤ c₁ / 4 * Real.log ad⁻¹ := by
      have hQY : 32 * Q ^ 2 * (1 + Real.log ρ⁻¹) ≤ c₁ ^ 2 * Real.log ad⁻¹ := by
        have h1 : 32 * Q ^ 2 / c₁ ^ 2 * (1 + Real.log ρ⁻¹) ≤ Real.log ad⁻¹ :=
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hlogY
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
        linarith
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, mul_pow, hSsq, hLρsq]
      have e : (c₁ / 4 * Real.log ad⁻¹) ^ 2 = c₁ ^ 2 * Real.log ad⁻¹ * Real.log ad⁻¹ / 16 := by
        ring
      rw [e, hℓ]
      have hQ2 : 0 ≤ Q ^ 2 * (1 + Real.log ρ⁻¹) := by positivity
      have i1 : Q ^ 2 * (1 + Real.log ρ⁻¹) * 1 ≤ Q ^ 2 * (1 + Real.log ρ⁻¹) * Real.log ad⁻¹ :=
        mul_le_mul_of_nonneg_left hlog1 hQ2
      have i2 : 32 * Q ^ 2 * (1 + Real.log ρ⁻¹) * Real.log ad⁻¹ ≤
          c₁ ^ 2 * Real.log ad⁻¹ * Real.log ad⁻¹ :=
        mul_le_mul_of_nonneg_right hQY (by linarith)
      linarith only [i1, i2]
    have hsplit : Real.sqrt C₂ * (ad * S) * (β₀ + β₁ * W) =
        ad * S * (Real.sqrt C₂ * β₀) +
          ad * S / ρ ^ m * (Real.sqrt C₂ * (β₁ * (C₁ * (2 * k 0)⁻¹))) +
          ad * (Q * Lρ * S) * |h| / (2 * D) := by
      rw [hW, hQdef, hCe, hCs]
      ring
    have hP0 : 0 ≤ Real.sqrt C₂ * β₀ := by positivity
    have hP0' : 0 ≤ Real.sqrt C₂ * (β₁ * (C₁ * (2 * k 0)⁻¹)) := by positivity
    have hKP : K - 1 = Real.sqrt C₂ * β₀ + Real.sqrt C₂ * (β₁ * (C₁ * (2 * k 0)⁻¹)) := by
      rw [hKdef, hβ₀, hβ₁]; ring
    have h1 : ad * S * (Real.sqrt C₂ * β₀) ≤ Real.sqrt C₂ * β₀ :=
      mul_le_of_le_one_left hP0 hadS
    have h2 : ad * S / ρ ^ m * (Real.sqrt C₂ * (β₁ * (C₁ * (2 * k 0)⁻¹))) ≤
        Real.sqrt C₂ * (β₁ * (C₁ * (2 * k 0)⁻¹)) :=
      mul_le_of_le_one_left hP0' ((div_le_one hρm).mpr hP1)
    have h3 : ad * (Q * Lρ * S) * |h| / (2 * D) ≤
        c₁ / 4 * |h| * ad * Real.log ad⁻¹ / (2 * D) := by
      have h4 : ad * (Q * Lρ * S) ≤ c₁ / 4 * ad * Real.log ad⁻¹ := by
        calc ad * (Q * Lρ * S) ≤ ad * (c₁ / 4 * Real.log ad⁻¹) :=
              mul_le_mul_of_nonneg_left hP2 had0.le
          _ = c₁ / 4 * ad * Real.log ad⁻¹ := by ring
      calc ad * (Q * Lρ * S) * |h| / (2 * D)
          ≤ c₁ / 4 * ad * Real.log ad⁻¹ * |h| / (2 * D) := by gcongr
        _ = c₁ / 4 * |h| * ad * Real.log ad⁻¹ / (2 * D) := by ring
    linarith only [hinner, hX, hsplit, h1, h2, h3, hKP]
  -- The growth at `t`.
  have hβ : lineThreeCutoff ρ (t - γ - h / 2) = 0 := by
    refine lineThreeCutoff_eq_zero hρ hρ1 ?_
    have hmul : 0 ≤ (t - γ) * -(h / 2) := by
      rw [show (t - γ) * -(h / 2) = -((t - γ) * h) / 2 by ring]
      linarith only [ht]
    rw [sub_eq_add_neg (t - γ), lineMid_abs_add_of_mul_nonneg hmul, abs_neg, abs_div, abs_two]
    linarith only [ha, hwin, hηa, hρ2]
  have hdip : (2 * D)⁻¹ * (k ad - k (ad + |h|)) - 1 ≤ |lineMidDipole (3 / 2) h γ t| := by
    have h1 := lineMidDipole_ge_far (h := h) (γ := γ) hσ ht
    rw [← hk] at h1
    exact (sub_le_self _ zero_le_one).trans (h1.trans (le_abs_self _))
  have hsplit : ⟪R t, u⟫_ℂ = ⟪R t, v⟫_ℂ + ⟪R t - R γ, u - v⟫_ℂ := by
    rw [inner_sub_left, hvγ, sub_zero, inner_sub_right]
    ring
  have hv : ‖⟪R t, v⟫_ℂ‖ = |lineMidDipole (3 / 2) h γ t| := by
    rw [hv_pair, hβ, sub_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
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
`ρ ∈ (0, 1]`, in the polynomial window `A₁ |γ' - γ| ≤ |t - γ| ≤ ε₀ ρ^N`:
`|M(t) - M(γ)| ≤ C B |γ' - γ| log |γ' - γ|⁻¹ / (|t - γ| log |t - γ|⁻¹)`.
Reconstruction: `lineThree_flat_core_uniform` with the growth `lineThree_growth_uniform_pow`
instead of `lineThree_growth_uniform`. -/
theorem lineThree_flat_core_uniform_pow (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α)
    (hs : 0 ≤ s) (hα0 : α = 0) (hs3 : s = 3) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ C A₁ ε₀ : ℝ, ∃ N : ℕ, 0 ≤ C ∧ 1 ≤ A₁ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ 2 ≤ N ∧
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
          C * B * (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹ /
            (|t - j.val.2.2.1| * Real.log |t - j.val.2.2.1|⁻¹)) := by
  subst hα0
  have hs1 : 1 < s := by rw [hs3]; norm_num
  obtain ⟨cG, A₁, ε₀, N, hcG, hA₁, hε₀, hε₀8, hN, hgrowth⟩ :=
    lineThree_growth_uniform_pow a hα hI hs hs3 χ hχ x f hb
  refine ⟨1 / cG, A₁, ε₀, N, by positivity, hA₁, hε₀, hε₀8, hN,
    fun B ρ hρ hρ1 j j' hsame hne hiso hrow t ht hA ha ↦ ?_⟩
  have hη : 0 < |j'.val.2.2.1 - j.val.2.2.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hwin : ε₀ * ρ ^ N ≤ ε₀ := mul_le_of_le_one_right hε₀.le (pow_le_one₀ hρ.le hρ1)
  have hηd : |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| :=
    (le_mul_of_one_le_left hη.le hA₁).trans hA
  have hd1 : |t - j.val.2.2.1| < 1 := ha.trans_lt (hwin.trans_lt (by linarith))
  have hg := hgrowth ρ hρ hρ1 j j' hsame hne hiso t ht hA ha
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

end AdelicThreePow

/-! ## The open statement at width zero and `s = 3` -/

/-- `η log η⁻¹ / (a log a⁻¹) ≤ 3 (η/a)^{1/2}` for `0 < η ≤ a ≤ 1/8`. -/
theorem lineThree_ratio_le_rpow {η a : ℝ} (hη : 0 < η) (hηa : η ≤ a) (ha : a ≤ 1 / 8) :
    η * Real.log η⁻¹ / (a * Real.log a⁻¹) ≤ 3 * (η / a) ^ (1 / 2 : ℝ) := by
  have ha0 : 0 < a := hη.trans_le hηa
  set q := η / a with hq
  have hq0 : 0 < q := div_pos hη ha0
  have hq1 : q ≤ 1 := (div_le_one ha0).mpr hηa
  have hla : 1 ≤ Real.log a⁻¹ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h8 : (8 : ℝ) ≤ a⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) ha0]; linarith
    have he : Real.exp 1 ≤ 8 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    linarith
  have hlq : 0 ≤ Real.log q⁻¹ := Real.log_nonneg (one_le_inv₀ hq0 |>.mpr hq1)
  have hηeq : η = a * q := by rw [hq]; field_simp
  have hlog : Real.log η⁻¹ = Real.log a⁻¹ + Real.log q⁻¹ := by
    rw [hηeq, mul_inv, Real.log_mul (by positivity) (by positivity)]
  have hla0 : Real.log a⁻¹ ≠ 0 := (zero_lt_one.trans_le hla).ne'
  have hratio : η * Real.log η⁻¹ / (a * Real.log a⁻¹) =
      q + q * Real.log q⁻¹ / Real.log a⁻¹ := by
    rw [hlog, hηeq, mul_add, add_div, mul_assoc a q, mul_div_mul_left _ _ ha0.ne',
      mul_assoc a q, mul_div_mul_left _ _ ha0.ne', mul_div_assoc, div_self hla0, mul_one]
  have hs : q ≤ q ^ (1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hlq2 : Real.log q⁻¹ ≤ 2 * q ^ (-(1 / 2) : ℝ) := by
    have h := Real.log_le_rpow_div (x := q⁻¹) (ε := 1 / 2) (by positivity) (by norm_num)
    rw [Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le] at h
    linarith
  have hqq : q * Real.log q⁻¹ ≤ 2 * q ^ (1 / 2 : ℝ) := by
    have e : q * q ^ (-(1 / 2) : ℝ) = q ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hq0.le (by norm_num)]; norm_num
    calc q * Real.log q⁻¹ ≤ q * (2 * q ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlq2 hq0.le
      _ = 2 * q ^ (1 / 2 : ℝ) := by rw [mul_left_comm, e]
  have hdiv : q * Real.log q⁻¹ / Real.log a⁻¹ ≤ q * Real.log q⁻¹ :=
    div_le_self (by positivity) hla
  rw [hratio]
  linarith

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

local notation "lorder(" χ ", " a ", " p ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (p).1))
    (((a : ℝ) : ℂ) + (((p).2 : ℝ) : ℂ) * Complex.I)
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

/-- Paper: Theorem 10.4.3.5(2), p. 472, at `α = 0` and `s = 3`. Chunk R₃ of the scope note on
#7406 (forward, one test, pairs). The near-constancy of the Mellin transform of the test next to a
close pair of zeros of one angular type, with the isolation radius `ρ ∈ (0, 1]` free:
`|M(t) - M(γ)| ≤ C B η log η⁻¹ / (a log a⁻¹)` for `A₁ η ≤ a ≤ ε₀ ρ^k`, where `η = |γ' - γ|` and
`a = |t - γ|`, with `C, A₁, ε₀, k` independent of `ρ` and of the configuration of the other
zeros.
Deviation: This is a consequence of the case `α = 0`, `s = 3` of the open statement, which keeps
its `sorry`; the hypothesis on `B` is that statement's conclusion with an explicit bound.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineThree_flat_uniform_exp` with the polynomial window: the growth `lineThree_growth_uniform_pow`
uses the competitor `lineMid_lift_of_cutoff` for the logarithmic cutoff, whose `H^{3/2}` cost is
`O((1 + log ρ⁻¹)^{1/2})` (`lineThreeTail_bounds`). -/
theorem lineThree_flat_uniform (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hthree : s = 3) :
    ∃ C A₁ ε₀ : ℝ, ∃ k : ℕ, 0 < ε₀ ∧ ε₀ < 1 ∧ 1 ≤ A₁ ∧ ∀ B : ℝ,
      (∀ K : Finset zeros(χ, a, α), traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)) ≤ B) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
        (∀ w : zeros(χ, a, α), w.val.1 = z.val.1 → w ≠ z → w ≠ z' →
          ρ ≤ |w.val.2.2 - z.val.2.2|) →
        ∀ t : ℝ, (t - z.val.2.2) * (z'.val.2.2 - z.val.2.2) ≤ 0 →
          A₁ * |z'.val.2.2 - z.val.2.2| ≤ |t - z.val.2.2| → |t - z.val.2.2| ≤ ε₀ * ρ ^ k →
          ‖mellin(φ, χ z.val.1, (t : ℂ) * Complex.I) -
              mellin(φ, χ z.val.1, (z.val.2.2 : ℂ) * Complex.I)‖ ≤
            C * B * (|z'.val.2.2 - z.val.2.2| * Real.log |z'.val.2.2 - z.val.2.2|⁻¹ /
              (|t - z.val.2.2| * Real.log |t - z.val.2.2|⁻¹)) := by
  obtain ⟨C, A₁, ε₀, N, -, hA₁, hε₀, hε₀8, -, hflat⟩ :=
    lineThree_flat_core_uniform_pow a hα hI hs₀ hline hthree φ χ hχ x f hb
  refine ⟨C, A₁, ε₀, N, hε₀, by linarith, hA₁,
    fun B hB ρ hρ hρ1 z z' hsame hne hiso t ht hA ha ↦ ?_⟩
  obtain ⟨m₀, m₀', hne', hiso', hrow⟩ :=
    lineMid_jets_of_blocks_le a hα hs φ χ x f hb hline hthree.le hB z z' hsame hne hiso
  exact hflat B ρ hρ hρ1 jet(χ, z, m₀) jet(χ, z', m₀') hsame hne' hiso' hrow t ht hA ha

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order `s = 3`, the open
statement for every test and every basis realizing the strip jets makes every test nearly
constant next to every isolated pair of zeros on the line, with constants uniform in the
isolation radius: this is the hypothesis of `lineTypeRelSep_of_forall_flat`, with `θ = 1/2`.
Reconstruction: The paper does not state this. For each test take the basis of
`spectralStripMarkushevichBasis` and a bound `B` of the block sums; `lineThree_flat_uniform` gives
the bound `C B η log η⁻¹ / (a log a⁻¹)`, which is at most `3 max(C B, 0) (η/a)^{1/2}` for
`η ≤ a ≤ 1/8` (`lineThree_ratio_le_rpow`). The proof is that of
`forall_flat_of_blocks_bddAbove_line_mid`. -/
theorem forall_flat_of_blocks_bddAbove_line_three
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hline : α = 0) (hs3 : s = 3)
    (hbdd : ∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ φ : BruhatCompactSupport C𝔽, ∃ C A₁ ε₀ : ℝ, ∃ k : ℕ, 0 < ε₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
        0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') →
        (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → q ≠ p' → 0 < lorder(χ, a, q) →
          ρ ≤ |q.2 - p.2|) →
        ∀ t : ℝ, (t - p.2) * (p'.2 - p.2) ≤ 0 → A₁ * |p'.2 - p.2| ≤ |t - p.2| →
          |t - p.2| ≤ ε₀ * ρ ^ k →
          ‖mellin(φ, χ p.1, (t : ℂ) * Complex.I) - mellin(φ, χ p.1, (p.2 : ℂ) * Complex.I)‖ ≤
            C * (|p'.2 - p.2| / |t - p.2|) ^ θ := by
  -- At width zero the zeros of the strip are the zeros on the line.
  have hw0 : ∀ w : zeros(χ, a, α), w.val.2.1 = 0 := fun w ↦ by
    have h1 := w.property.1.1
    have h2 := w.property.1.2
    exact le_antisymm (by linarith) (by linarith)
  let mk : ∀ p : PontryaginDual C₁ × ℝ, 0 < lorder(χ, a, p) → zeros(χ, a, α) := fun p hp ↦
    ⟨(p.1, 0, p.2), ⟨by rw [hline]; simp, by simpa using hp⟩⟩
  have hconv : ∀ (ρ : ℝ) (p p' : PontryaginDual C₁ × ℝ) (hp : 0 < lorder(χ, a, p))
      (hp' : 0 < lorder(χ, a, p')), p'.1 = p.1 → p' ≠ p →
      (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → q ≠ p' → 0 < lorder(χ, a, q) →
        ρ ≤ |q.2 - p.2|) →
      (mk p' hp').val.1 = (mk p hp).val.1 ∧ mk p' hp' ≠ mk p hp ∧
      (∀ w : zeros(χ, a, α), w.val.1 = (mk p hp).val.1 → w ≠ mk p hp → w ≠ mk p' hp' →
        ρ ≤ |w.val.2.2 - (mk p hp).val.2.2|) := by
    intro ρ p p' hp hp' h1 h2 hiso
    refine ⟨h1, fun h ↦ h2 ?_, fun w hw1 hw2 hw3 ↦ ?_⟩
    · have h' := congrArg (fun z : zeros(χ, a, α) ↦ (z.val.1, z.val.2.2)) h
      exact h'
    · have hwo : 0 < lorder(χ, a, (w.val.1, w.val.2.2)) := by
        have h := w.property.2
        rw [hw0 w, add_zero] at h
        exact h
      refine hiso (w.val.1, w.val.2.2) hw1 (fun h ↦ hw2 ?_) (fun h ↦ hw3 ?_) hwo
      · apply Subtype.ext
        show w.val = (p.1, 0, p.2)
        rw [← h]
        exact Prod.ext rfl (Prod.ext (hw0 w) rfl)
      · apply Subtype.ext
        show w.val = (p'.1, 0, p'.2)
        rw [← h]
        exact Prod.ext rfl (Prod.ext (hw0 w) rfl)
  obtain ⟨-, hbasis⟩ := spectralStripMarkushevichBasis (a := a) χ hχ hα (zero_le_one.trans hs.le)
  obtain ⟨x, f, hb, hD⟩ := hbasis
  refine ⟨1 / 2, by norm_num, fun φ ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbdd φ x f ⟨hb, hD⟩
  obtain ⟨C, A₁, ε₀, k, hε₀, hε₀1, hA₁, hR⟩ :=
    lineThree_flat_uniform a hα hs φ χ hχ x f ⟨hb, hD⟩ hline hs3
  refine ⟨3 * max (C * B) 0, A₁, min ε₀ (1 / 8), k, lt_min hε₀ (by norm_num),
    fun ρ hρ hρ1 p p' h1 h2 hp hp' hiso t ht hA hwin ↦ ?_⟩
  obtain ⟨e1, e2, e3⟩ := hconv ρ p p' hp hp' h1 h2 hiso
  have hwin' : |t - p.2| ≤ ε₀ * ρ ^ k :=
    hwin.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hflat := hR B (fun K ↦ hB ⟨K, rfl⟩) ρ hρ hρ1 (mk p hp) (mk p' hp') e1 e2 e3 t ht hA hwin'
  change ‖mellin(φ, χ p.1, (t : ℂ) * Complex.I) - mellin(φ, χ p.1, (p.2 : ℂ) * Complex.I)‖ ≤
    C * B * (|p'.2 - p.2| * Real.log |p'.2 - p.2|⁻¹ / (|t - p.2| * Real.log |t - p.2|⁻¹))
    at hflat
  have hη : 0 < |p'.2 - p.2| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ h2 (Prod.ext h1 h))
  have hηa : |p'.2 - p.2| ≤ |t - p.2| := by
    have hA1 : 1 ≤ A₁ := hA₁
    exact (le_mul_of_one_le_left hη.le hA1).trans hA
  have ha8 : |t - p.2| ≤ 1 / 8 :=
    hwin.trans ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ.le hρ1)).trans
      (min_le_right _ _))
  have hd1 : |t - p.2| < 1 := by linarith
  have hr0 : 0 < |p'.2 - p.2| * Real.log |p'.2 - p.2|⁻¹ / (|t - p.2| * Real.log |t - p.2|⁻¹) :=
    lineThree_ratio_pos hη (hηa.trans_lt hd1) (hη.trans_le hηa) hd1
  have hrat := lineThree_ratio_le_rpow hη hηa ha8
  calc ‖mellin(φ, χ p.1, (t : ℂ) * Complex.I) - mellin(φ, χ p.1, (p.2 : ℂ) * Complex.I)‖
      ≤ C * B * (|p'.2 - p.2| * Real.log |p'.2 - p.2|⁻¹ / (|t - p.2| * Real.log |t - p.2|⁻¹)) :=
        hflat
    _ ≤ max (C * B) 0 *
          (|p'.2 - p.2| * Real.log |p'.2 - p.2|⁻¹ / (|t - p.2| * Real.log |t - p.2|⁻¹)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le
    _ ≤ max (C * B) 0 * (3 * (|p'.2 - p.2| / |t - p.2|) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrat (le_max_right _ _)
    _ = 3 * max (C * B) 0 * (|p'.2 - p.2| / |t - p.2|) ^ (1 / 2 : ℝ) := by ring

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk T for one angular type at `s = 3`: at width zero
and Sobolev order `s = 3`, the open statement for every test and every basis realizing the strip
jets implies that the zeros of each angular type `ω` on the line `Re = a` are relatively
polynomially separated: there are `c > 0` and `N` with `|γ' - γ| ≥ c ρ^N (1 + |γ|)^(-N)` whenever
`a + iγ` and `a + iγ'` are distinct zeros of type `ω` and every other zero of type `ω` is at
distance at least `ρ ∈ (0, 1]` from `γ`. No such separation is known.
Reconstruction: The paper does not state this. It is `forall_flat_of_blocks_bddAbove_line_three`
followed by `lineTypeRelSep_of_forall_flat`. -/
theorem lineTypeRelSep_of_blocks_bddAbove_line_three
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hline : α = 0) (hs3 : s = 3) (ω : PontryaginDual C₁) :
    (∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ γ γ' : ℝ, γ' ≠ γ → 0 < lorder(χ, a, (ω, γ)) →
        0 < lorder(χ, a, (ω, γ')) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        (∀ γ'' : ℝ, γ'' ≠ γ → γ'' ≠ γ' → 0 < lorder(χ, a, (ω, γ'')) → ρ ≤ |γ'' - γ|) →
        c * ρ ^ N ≤ |γ' - γ| * (1 + |γ|) ^ N := by
  intro hbdd
  obtain ⟨θ, hθ, hflat⟩ :=
    forall_flat_of_blocks_bddAbove_line_three a hα hs χ hχ hline hs3 hbdd
  exact lineTypeRelSep_of_forall_flat a χ hθ hflat ω

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk T at `s = 3` for a test that sees finitely many
angular types: at width zero and Sobolev order `s = 3`, the open statement for every test and
every basis realizing the strip jets implies the clause of `LineRelPolySep` for every test `φ₀`
with a nonzero Mellin transform at only finitely many angular types.
Reconstruction: The paper does not state this. It is `forall_flat_of_blocks_bddAbove_line_three`
followed by `lineRelPolySep_test_of_forall_flat`. -/
theorem lineRelPolySep_test_of_blocks_bddAbove_line_three
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hline : α = 0) (hs3 : s = 3) (φ₀ : BruhatCompactSupport C𝔽)
    (hfin : {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ₀, χ ω, w) ≠ 0}.Finite) :
    (∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
        0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') →
        (∃ w : ℂ, mellin(φ₀, χ p.1, w) ≠ 0) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
          (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → q ≠ p' → 0 < lorder(χ, a, q) →
            ρ ≤ |q.2 - p.2|) →
          c * ρ ^ N ≤ |p'.2 - p.2| * (1 + |p.2| + heckeArchSize (χ p.1)) ^ N := by
  intro hbdd
  obtain ⟨θ, hθ, hflat⟩ :=
    forall_flat_of_blocks_bddAbove_line_three a hα hs χ hχ hline hs3 hbdd
  exact lineRelPolySep_test_of_forall_flat a χ hθ hflat φ₀ hfin

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk T at `s = 3`
(`lineRelPolySep_of_blocks_bddAbove_line_mid` of the scope note, at its endpoint) when every test
sees finitely many angular types: at width zero and Sobolev order `s = 3`, the open statement for
every test and every basis realizing the strip jets implies relative polynomial separation of the
zeros on the line (`LineRelPolySep`).
Deviation: As for `lineRelPolySep_of_blocks_bddAbove_line_mid_of_finite`: the frozen statement
has no hypothesis `hfin`, and has the unused hypotheses `0 < a` and a norm section on whose image
`χ` is trivial, which are dropped. Without `hfin` chunk M′ needs a test that sees infinitely many
angular types with prescribed modulations, which is not in Lean.
Reconstruction: The paper does not state this. It is `forall_flat_of_blocks_bddAbove_line_three`
followed by `lineRelPolySep_of_forall_flat_of_finite`. -/
theorem lineRelPolySep_of_blocks_bddAbove_line_three_of_finite
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hline : α = 0) (hs3 : s = 3)
    (hfin : ∀ φ : BruhatCompactSupport C𝔽,
      {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ, χ ω, w) ≠ 0}.Finite) :
    (∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      LineRelPolySep a χ := by
  intro hbdd
  obtain ⟨θ, hθ, hflat⟩ :=
    forall_flat_of_blocks_bddAbove_line_three a hα hs χ hχ hline hs3 hbdd
  exact lineRelPolySep_of_forall_flat_of_finite a χ hθ hflat hfin

end Blocks

end RiemannMasullo
