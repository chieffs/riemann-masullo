module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMidUniform
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSeparation
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch12_TraceGeometric.Sec5
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option maxSynthPendingDepth 3

/-! # Relative separation of the zeros on the line at width zero and `2 < s < 3`

Theorem 10.4.3.5(2), p. 472 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove`), at width
zero (`α = 0`) and Sobolev order `2 < s < 3`, for every test (#7406). The rescaled flatness
bound `lineMid_flat_uniform` of `Sec4b_LineMidUniform` (chunk R of the scope note on #7406) says
that the Mellin transform of every test is nearly constant next to every isolated pair of zeros,
with constants independent of the isolation radius `ρ ≤ 1` and a window `ε₀ ρ^k`. This file
derives from it the relative polynomial separation `LineRelPolySep` of the zeros, a named
statement that is open.

* `lineTypeRelSep_of_forall_flat` (chunk M′, one angular type): if every test is flat in this
  sense, the zeros of each type satisfy `|γ' - γ| ≥ c ρ^N (1 + |γ|)^(-N)`. The proof is the gliding
  hump with modulated tests of `lineTypeSep_of_forall_spacing`, applied to the increments
  `M(γ + s) - M(γ)` instead of the derivatives (`relSep_glidingHump`).
* `lineRelPolySep_test_of_forall_flat` and `lineRelPolySep_of_forall_flat_of_finite`: the clause of
  `LineRelPolySep` for a test that sees finitely many angular types, and `LineRelPolySep` when
  every test does.
* `forall_flat_of_blocks_bddAbove_line_mid` and chunk T
  (`lineTypeRelSep_of_blocks_bddAbove_line_mid`, `lineRelPolySep_test_of_blocks_bddAbove_line_mid`,
  `lineRelPolySep_of_blocks_bddAbove_line_mid_of_finite`): the open statement at `α = 0` and
  `2 < s < 3`, for every test and every basis, gives the same conclusions.

At `s = 3` the same argument needs the near-constancy with a polynomial window `ε₀ ρ^k` (chunk
R₃ of the scope note): `lineThree_flat_uniform_exp` has only the window `ε₀ exp(-Y ρ⁻¹⁰)`.
`Sec4b_LineThreeRelSep` proves the polynomial window with a logarithmic cutoff and the `s = 3`
forms of the results here. As in `Sec4b_LineSeparation`, the form without the finiteness hypothesis needs a test
that sees infinitely many failing angular types with prescribed modulations; that such a series
is a test is not in Lean. This file does not import `Sec4b_Isolated`.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped NNReal Topology FourierTransform

namespace RiemannMasullo

set_option quotPrecheck false

section Real

open scoped ContDiff

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
A smooth bump on `(1/2, 3/2)`: nonnegative, supported there, with positive first moment.
Reconstruction: The paper does not state this. It is a step of the gliding hump of
`lineTypeRelSep_of_forall_flat`, public for `forall_farField_of_blocks_bddAbove_line_mid` of
`Sec4b_LineTripleSep`. -/
theorem relSep_profile :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ t, 0 ≤ f t) ∧
      (∀ t, f t ≠ 0 → 1 / 2 < t ∧ t < 3 / 2) ∧ 0 < ∫ t : ℝ, t * f t := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp : ∀ t, b t ≠ 0 → 1 / 2 < t ∧ t < 3 / 2 := by
    intro t ht
    have hmem : t ∈ Metric.ball (1 : ℝ) (1 / 2) := by
      rw [← b.support_eq]; exact ht
    rw [Real.ball_eq_Ioo] at hmem
    constructor <;> linarith [hmem.1, hmem.2]
  refine ⟨fun t ↦ b t, b.contDiff, b.hasCompactSupport, fun t ↦ b.nonneg, hsupp, ?_⟩
  have hnn : 0 ≤ fun t : ℝ ↦ t * b t := by
    intro t
    by_cases ht : b t = 0
    · simp [ht]
    · exact mul_nonneg (by linarith [(hsupp t ht).1]) b.nonneg
  have hint : Integrable fun t : ℝ ↦ t * b t :=
    (continuous_id.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  refine (integral_pos_iff_support_of_nonneg hnn hint).mpr ?_
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    (measure_mono fun t ht ↦ ?_)
  have hpos : 0 < b t := b.pos_of_mem_ball ht
  rw [Real.ball_eq_Ioo] at ht
  exact (mul_pos (by linarith [ht.1]) hpos).ne'

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
The Fourier transform of the modulated profile `f(t) ∑ c_k e^{-i γ_k t}`, against `e^{iut}`,
term by term (the value version of the private `lineSep_integral_series` of
`Sec4b_LineSeparation`, which takes the first moment).
Reconstruction: The paper does not state this. It is a step of the gliding hump of
`lineTypeRelSep_of_forall_flat`, public for `forall_farField_of_blocks_bddAbove_line_mid` of
`Sec4b_LineTripleSep`. -/
theorem relSep_integral_series {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {c γ : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (hs : Summable c) (u : ℝ) :
    (∫ t : ℝ, f t * (∑' k, (c k : ℂ) * Complex.exp (↑(-(γ k * t)) * Complex.I)) *
        Complex.exp (↑(u * t) * Complex.I)) =
      ∑' k, (c k : ℂ) * ∫ t : ℝ, Complex.exp (↑((u - γ k) * t) * Complex.I) * f t := by
  have hfcont := hf
  let F (k : ℕ) (t : ℝ) : ℂ := (c k : ℂ) * (Complex.exp (↑((u - γ k) * t) * Complex.I) * f t)
  have hFi (k : ℕ) : Integrable (F k) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hfc.mul_left).mul_left
  have hFn (k : ℕ) (t : ℝ) : ‖F k t‖ = c k * ‖f t‖ := by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc k),
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsum : Summable fun k ↦ ∫ t, ‖F k t‖ := by
    simp_rw [hFn, integral_const_mul]
    exact hs.mul_right _
  have hpt (t : ℝ) : f t * (∑' k, (c k : ℂ) * Complex.exp (↑(-(γ k * t)) * Complex.I)) *
      Complex.exp (↑(u * t) * Complex.I) = ∑' k, F k t := by
    have h1 (k : ℕ) : F k t = (f t * Complex.exp (↑(u * t) * Complex.I)) *
        ((c k : ℂ) * Complex.exp (↑(-(γ k * t)) * Complex.I)) := by
      have he : Complex.exp (↑((u - γ k) * t) * Complex.I) =
          Complex.exp (↑(u * t) * Complex.I) * Complex.exp (↑(-(γ k * t)) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [F, he]
      ring
    simp_rw [h1, tsum_mul_left]
    ring
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hFi hsum]
  simp_rw [F, integral_const_mul]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
The Fourier transform `v ↦ ∫ e^{ivt} f(t) dt` of a continuous compactly supported function
has derivative `i ∫ e^{ivt} t f(t) dt`.
Reconstruction: The paper does not state this. It is a step of the gliding hump of
`lineTypeRelSep_of_forall_flat`, public for `forall_farField_of_blocks_bddAbove_line_mid` of
`Sec4b_LineTripleSep`. -/
theorem relSep_hasDerivAt {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (v : ℝ) :
    HasDerivAt (fun v : ℝ ↦ ∫ t : ℝ, Complex.exp (↑(v * t) * Complex.I) * f t)
      (Complex.I * ∫ t : ℝ, Complex.exp (↑(v * t) * Complex.I) * ((t : ℂ) * f t)) v := by
  have hfcont := hf
  have hint : ∀ w : ℝ, Integrable fun t : ℝ ↦ Complex.exp (↑(w * t) * Complex.I) * f t :=
    fun w ↦ (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (↑(w * t) * Complex.I) * f t)
      |>.integrable_of_hasCompactSupport hfc.mul_left
  have hbd : Integrable fun t : ℝ ↦ ‖(t : ℂ) * f t‖ :=
    ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * f t)
      |>.integrable_of_hasCompactSupport hfc.mul_left).norm
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (𝕜 := ℝ) (x₀ := v) (s := univ)
    (F := fun (w : ℝ) (t : ℝ) ↦ Complex.exp (↑(w * t) * Complex.I) * f t)
    (F' := fun (w : ℝ) (t : ℝ) ↦
      Complex.I * (Complex.exp (↑(w * t) * Complex.I) * ((t : ℂ) * f t)))
    (bound := fun t ↦ ‖(t : ℂ) * f t‖) univ_mem
    (Eventually.of_forall fun w ↦ (hint w).aestronglyMeasurable) (hint v)
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.I * (Complex.exp (↑(v * t) * Complex.I) * ((t : ℂ) * f t))).aestronglyMeasurable)
    (ae_of_all _ fun (t : ℝ) (w : ℝ) _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    hbd
    (ae_of_all _ fun (t : ℝ) (w : ℝ) _ ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ ((w * t : ℝ) : ℂ) * Complex.I) ((t : ℂ) * Complex.I) w := by
        have := (((hasDerivAt_id w).mul_const t).ofReal_comp).mul_const Complex.I
        simpa using this
      have h2 := (h1.cexp).mul_const (f t)
      convert h2 using 1
      ring)
  rw [integral_const_mul] at key
  exact key.2

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
The mean value inequality for a function with derivative `i J`: if `‖J‖ ≤ B` within `|s|` of
`v`, then `‖g(v + s) - g(v)‖ ≤ B |s|`.
Reconstruction: The paper does not state this. It is a step of the gliding hump of
`lineTypeRelSep_of_forall_flat`, public for `forall_farField_of_blocks_bddAbove_line_mid` of
`Sec4b_LineTripleSep`. -/
theorem relSep_norm_sub_le {g J : ℝ → ℂ} (hd : ∀ v, HasDerivAt g (Complex.I * J v) v)
    (v s B : ℝ) (hB : ∀ w : ℝ, |w - v| ≤ |s| → ‖J w‖ ≤ B) : ‖g (v + s) - g v‖ ≤ B * |s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun w ↦ Complex.I * J w) (s := Metric.closedBall v |s|) (x := v) (y := v + s) (C := B)
    (fun w _ ↦ (hd w).hasDerivWithinAt)
    (fun w hw ↦ by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact hB w (by rwa [Metric.mem_closedBall, Real.dist_eq] at hw))
    (convex_closedBall _ _) (Metric.mem_closedBall_self (abs_nonneg _))
    (by rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left])
  rwa [add_sub_cancel_left, Real.norm_eq_abs] at h

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
The main term of the gliding hump: for the bump `f` of `relSep_profile` and `|s| ≤ 1`, the
increment of `v ↦ ∫ e^{ivt} f(t) dt` from `0` to `s` has imaginary part `∫ sin(st) f(t) dt`, of
modulus at least `(2/π) |s| ∫ t f(t) dt` since `0 ≤ |s| t ≤ 3/2 ≤ π/2` on the support.
Reconstruction: The paper does not state this. It is a step of the gliding hump of
`lineTypeRelSep_of_forall_flat`, public for `forall_farField_of_blocks_bddAbove_line_mid` of
`Sec4b_LineTripleSep`. -/
theorem relSep_main {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ t, 0 ≤ f t) (hsupp : ∀ t, f t ≠ 0 → 1 / 2 < t ∧ t < 3 / 2)
    (hm : 0 ≤ ∫ t : ℝ, t * f t) {s : ℝ} (hs : |s| ≤ 1) :
    (∫ t : ℝ, t * f t) * |s| ≤ 2 * ‖(∫ t : ℝ, Complex.exp (↑(s * t) * Complex.I) * (f t : ℂ)) -
      ∫ t : ℝ, Complex.exp (↑(0 * t) * Complex.I) * (f t : ℂ)‖ := by
  have hfcont := hf
  have hcf : HasCompactSupport fun t ↦ (f t : ℂ) := hfc.comp_left Complex.ofReal_zero
  have hint (w : ℝ) : Integrable fun t : ℝ ↦ Complex.exp (↑(w * t) * Complex.I) * (f t : ℂ) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (↑(w * t) * Complex.I) * (f t : ℂ))
      |>.integrable_of_hasCompactSupport hcf.mul_left
  have hsin (w : ℝ) : Integrable fun t : ℝ ↦ Real.sin (w * t) * f t :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (w * t) * f t)
      |>.integrable_of_hasCompactSupport hfc.mul_left
  have hmom : Integrable fun t : ℝ ↦ t * f t :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * f t).integrable_of_hasCompactSupport hfc.mul_left
  -- the imaginary part of the increment
  have him : ((∫ t : ℝ, Complex.exp (↑(s * t) * Complex.I) * (f t : ℂ)) -
      ∫ t : ℝ, Complex.exp (↑(0 * t) * Complex.I) * (f t : ℂ)).im =
      ∫ t : ℝ, Real.sin (s * t) * f t := by
    rw [← integral_sub (hint s) (hint 0)]
    have hI : Integrable (fun t : ℝ ↦ Complex.exp (↑(s * t) * Complex.I) * (f t : ℂ) -
        Complex.exp (↑(0 * t) * Complex.I) * (f t : ℂ)) := (hint s).sub (hint 0)
    have := integral_im (μ := volume) hI
    simp only [RCLike.im_to_complex] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Complex.sub_im, Complex.mul_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp
  -- the lower bound for `s ≥ 0`
  have hpos : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      2 / Real.pi * w * ∫ t : ℝ, t * f t ≤ ∫ t : ℝ, Real.sin (w * t) * f t := by
    intro w hw0 hw1
    rw [← integral_const_mul]
    refine integral_mono (hmom.const_mul _) (hsin w) fun t ↦ ?_
    by_cases ht : f t = 0
    · simp [ht]
    · obtain ⟨ht1, ht2⟩ := hsupp t ht
      have hx0 : 0 ≤ w * t := mul_nonneg hw0 (by linarith)
      have hx1 : w * t ≤ Real.pi / 2 := by
        have : w * t ≤ 3 / 2 := by nlinarith
        linarith [Real.pi_gt_three]
      have := Real.mul_le_sin hx0 hx1
      calc 2 / Real.pi * w * (t * f t) = (2 / Real.pi * (w * t)) * f t := by ring
        _ ≤ Real.sin (w * t) * f t := mul_le_mul_of_nonneg_right this (hf0 t)
  have habs : 2 / Real.pi * |s| * (∫ t : ℝ, t * f t) ≤ |∫ t : ℝ, Real.sin (s * t) * f t| := by
    rcases le_total 0 s with h0 | h0
    · rw [abs_of_nonneg h0]
      exact (hpos s h0 (by rwa [abs_of_nonneg h0] at hs)).trans (le_abs_self _)
    · have hneg : (∫ t : ℝ, Real.sin (s * t) * f t) = -∫ t : ℝ, Real.sin (-s * t) * f t := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [neg_mul, Real.sin_neg, neg_neg]
      rw [abs_of_nonpos h0, hneg, abs_neg]
      exact (hpos (-s) (by linarith) (by rwa [abs_of_nonpos h0] at hs)).trans (le_abs_self _)
  have hnorm := Complex.abs_im_le_norm ((∫ t : ℝ, Complex.exp (↑(s * t) * Complex.I) * (f t : ℂ)) -
      ∫ t : ℝ, Complex.exp (↑(0 * t) * Complex.I) * (f t : ℂ))
  rw [him] at hnorm
  have hpi : 1 / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_le_four]
  have h1 : (∫ t : ℝ, t * f t) * |s| / 2 ≤ 2 / Real.pi * |s| * (∫ t : ℝ, t * f t) := by
    have := mul_le_mul_of_nonneg_right hpi (mul_nonneg (abs_nonneg s) hm)
    linarith
  linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
Gliding hump for increments (the increment version of the private `lineSep_glidingHump` of
`Sec4b_LineSeparation`, with a relation that may depend on the step). Let `g` have derivative
`i J`, with `J` decaying faster than any power and `‖J 0‖ |s| ≤ 2 ‖g(s) - g(0)‖` for `|s| ≤ 1`,
and let `Pair m γ h`, with `h ≥ 0`, hold for pairs with `|γ|` arbitrarily large and `h (1+|γ|)^N`
arbitrarily small, for every `m` and `N`. Then there are such pairs `(γ_m, h_m)` with
`Pair m γ_m h_m` and coefficients `c_m ≥ 2^m h_m^θ` decaying faster than any power of `1 + |γ_m|`,
such that for `|s| ≤ 1/2` the increment `∑_k c_k (g(γ_m - γ_k + s) - g(γ_m - γ_k))` has norm at
least `c_m ‖J 0‖ |s| / 4`: the term `k = m` gives `c_m ‖J 0‖ |s| / 2`, the earlier terms at most
`c_m ‖J 0‖ |s| / 8` by the decay of `J` and the mean value theorem, and the later terms at most
`c_m ‖J 0‖ |s| / 8` by the geometric decay of the coefficients.
Reconstruction: The paper does not state this. It is a step of the gliding hump of
`lineTypeRelSep_of_forall_flat`, public for `forall_farField_of_blocks_bddAbove_line_mid` of
`Sec4b_LineTripleSep`. -/
theorem relSep_glidingHump {Pair : ℕ → ℝ → ℝ → Prop} {θ : ℝ} (hθ : 0 < θ) {g J : ℝ → ℂ}
    (hJ0 : 0 < ‖J 0‖) (hJd : ∀ n : ℕ, ∃ A : ℝ, ∀ v : ℝ, |v| ^ n * ‖J v‖ ≤ A)
    (hgJ : ∀ v s B : ℝ, (∀ w : ℝ, |w - v| ≤ |s| → ‖J w‖ ≤ B) → ‖g (v + s) - g v‖ ≤ B * |s|)
    (hmain : ∀ s : ℝ, |s| ≤ 1 → ‖J 0‖ * |s| ≤ 2 * ‖g s - g 0‖)
    (hh : ∀ m γ h, Pair m γ h → 0 ≤ h)
    (hesc : ∀ (m N : ℕ) (T ε : ℝ), 0 < ε →
      ∃ γ h : ℝ, Pair m γ h ∧ T ≤ |γ| ∧ h * (1 + |γ|) ^ N < ε) :
    ∃ γ c h : ℕ → ℝ, (∀ k, Pair k (γ k) (h k)) ∧ (∀ k, 0 < c k) ∧
      (∀ p : ℕ, Summable fun k ↦ c k * (1 + |γ k|) ^ p) ∧ (∀ m, 2 ^ m * h m ^ θ ≤ c m) ∧
      ∀ (m : ℕ) (s : ℝ), |s| ≤ 1 / 2 →
        c m * ‖J 0‖ * |s| / 4 ≤ ‖∑' k, (c k : ℂ) * (g (γ m - γ k + s) - g (γ m - γ k))‖ := by
  obtain ⟨J₁, hJ₁⟩ := hJd 0
  simp only [pow_zero, one_mul] at hJ₁
  set j₀ := ‖J 0‖ with hj₀
  have hJ₁pos : 0 < J₁ := hJ0.trans_le (hJ₁ 0)
  set ρ : ℝ := min (1 / 2) (j₀ / (16 * J₁)) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρJ : ρ * J₁ ≤ j₀ / 16 := by
    have h := min_le_right (1 / 2 : ℝ) (j₀ / (16 * J₁))
    calc ρ * J₁ ≤ j₀ / (16 * J₁) * J₁ := mul_le_mul_of_nonneg_right h hJ₁pos.le
      _ = j₀ / 16 := by field_simp
  -- One step of the construction.
  have hstep : ∀ (m : ℕ) (cp H : ℝ), 0 < cp → 0 ≤ H → ∃ γ h c : ℝ, Pair m γ h ∧ 0 < c ∧
      c ≤ ρ * cp ∧ c ≤ (1 / 2) ^ m ∧ 2 * H + 1 ≤ |γ| ∧
      (∀ p ≤ m, c * (1 + |γ|) ^ p ≤ (1 / 2) ^ m) ∧
      (∀ v : ℝ, |γ| / 2 ≤ |v| → ‖J v‖ ≤ c * j₀ / 16) ∧ 2 ^ m * h ^ θ ≤ c := by
    intro m cp H hcp hH
    set δ : ℝ := min ((1 / 2) ^ m) (ρ * cp) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (mul_pos hρ0 hcp)
    obtain ⟨A, hA⟩ := hJd (m + 1)
    have hA0 : 0 ≤ A := (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)).trans (hA 0)
    set N : ℕ := ⌈(m : ℝ) / θ⌉₊ with hN
    have hNθ : (m : ℝ) ≤ N * θ := (div_le_iff₀ hθ).mp (Nat.le_ceil _)
    set ε : ℝ := (δ * (1 / 2) ^ m) ^ θ⁻¹ with hε
    have hε0 : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
    have hεθ : ε ^ θ = δ * (1 / 2) ^ m := Real.rpow_inv_rpow (by positivity) hθ.ne'
    set T : ℝ := max (max 1 (2 * H + 1)) (16 * A * 2 ^ (2 * m + 1) / (δ * j₀)) with hT
    obtain ⟨γ, h, hP, hTγ, hhR⟩ := hesc m N T ε hε0
    have hγ1 : 1 ≤ |γ| := (le_max_left _ _).trans ((le_max_left _ _).trans hTγ)
    have hγH : 2 * H + 1 ≤ |γ| := (le_max_right _ _).trans ((le_max_left _ _).trans hTγ)
    have hγA : 16 * A * 2 ^ (2 * m + 1) / (δ * j₀) ≤ |γ| := (le_max_right _ _).trans hTγ
    set R : ℝ := 1 + |γ| with hR
    have hR1 : 1 ≤ R := by linarith [abs_nonneg γ]
    have hR0 : 0 < R := by linarith
    have hRm : 1 ≤ R ^ m := one_le_pow₀ hR1
    refine ⟨γ, h, δ / R ^ m, hP, by positivity, ?_, ?_, hγH, ?_, ?_, ?_⟩
    · exact (div_le_self hδ0.le hRm).trans (min_le_right _ _)
    · exact (div_le_self hδ0.le hRm).trans (min_le_left _ _)
    · intro p hp
      calc δ / R ^ m * R ^ p ≤ δ / R ^ m * R ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hp) (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
        _ ≤ _ := min_le_left _ _
    · intro v hv
      have hv0 : 0 < |γ| / 2 := by linarith
      have h1 : ‖J v‖ * (|γ| / 2) ^ (m + 1) ≤ A := by
        calc ‖J v‖ * (|γ| / 2) ^ (m + 1) ≤ ‖J v‖ * |v| ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0.le hv _) (norm_nonneg _)
          _ = |v| ^ (m + 1) * ‖J v‖ := mul_comm _ _
          _ ≤ A := hA v
      have hRle : R ^ m ≤ 2 ^ m * |γ| ^ m := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hR0.le (by linarith) m
      have hA' : 16 * A * 2 ^ (2 * m + 1) ≤ |γ| * (δ * j₀) := by
        rwa [div_le_iff₀ (by positivity)] at hγA
      have key : A * (16 * R ^ m * 2 ^ (m + 1)) ≤ δ * j₀ * |γ| ^ (m + 1) := by
        calc A * (16 * R ^ m * 2 ^ (m + 1)) ≤ A * (16 * (2 ^ m * |γ| ^ m) * 2 ^ (m + 1)) := by
              gcongr
          _ = (16 * A * 2 ^ (2 * m + 1)) * |γ| ^ m := by ring
          _ ≤ (|γ| * (δ * j₀)) * |γ| ^ m := by gcongr
          _ = δ * j₀ * |γ| ^ (m + 1) := by ring
      have h2 : A ≤ δ / R ^ m * j₀ / 16 * (|γ| / 2) ^ (m + 1) := by
        have he : δ / R ^ m * j₀ / 16 * (|γ| / 2) ^ (m + 1) =
            δ * j₀ * |γ| ^ (m + 1) / (16 * R ^ m * 2 ^ (m + 1)) := by
          rw [div_pow]
          field_simp
        rw [he, le_div_iff₀ (by positivity)]
        exact key
      exact le_of_mul_le_mul_right (h1.trans h2) (by positivity)
    · have hlt : h < ε / R ^ N := (lt_div_iff₀ (by positivity)).mpr hhR
      have hhθ : h ^ θ ≤ ε ^ θ / R ^ m := by
        calc h ^ θ ≤ (ε / R ^ N) ^ θ := Real.rpow_le_rpow (hh _ _ _ hP) hlt.le hθ.le
          _ = ε ^ θ / (R ^ N) ^ θ := Real.div_rpow hε0.le (by positivity) θ
          _ ≤ ε ^ θ / R ^ m := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            rw [← Real.rpow_natCast_mul hR0.le, ← Real.rpow_natCast R m]
            exact Real.rpow_le_rpow_of_exponent_le hR1 hNθ
      calc 2 ^ m * h ^ θ ≤ 2 ^ m * (ε ^ θ / R ^ m) := by gcongr
        _ = δ / R ^ m := by
          rw [hεθ, one_div, inv_pow]
          field_simp
  -- The construction.
  choose! γf hf cf hspec using hstep
  let st : ℕ → ℝ × ℝ := fun k ↦
    Nat.rec ((1 : ℝ), (0 : ℝ)) (fun m s ↦ (cf m s.1 s.2, |γf m s.1 s.2|)) k
  have hstS (k : ℕ) : st (k + 1) = (cf k (st k).1 (st k).2, |γf k (st k).1 (st k).2|) := rfl
  have hpos : ∀ k, 0 < (st k).1 ∧ 0 ≤ (st k).2 := by
    intro k
    induction k with
    | zero => exact ⟨one_pos, le_rfl⟩
    | succ k ih => rw [hstS]; exact ⟨(hspec k _ _ ih.1 ih.2).2.1, abs_nonneg _⟩
  let γ : ℕ → ℝ := fun k ↦ γf k (st k).1 (st k).2
  let h : ℕ → ℝ := fun k ↦ hf k (st k).1 (st k).2
  let c : ℕ → ℝ := fun k ↦ cf k (st k).1 (st k).2
  have hs (k : ℕ) := hspec k (st k).1 (st k).2 (hpos k).1 (hpos k).2
  have hc0 (k : ℕ) : 0 < c k := (hs k).2.1
  have hcS (k : ℕ) : c (k + 1) ≤ ρ * c k := (hs (k + 1)).2.2.1
  have hcp (k : ℕ) : c k ≤ (1 / 2) ^ k := (hs k).2.2.2.1
  have hγS (k : ℕ) : 2 * |γ k| + 1 ≤ |γ (k + 1)| := (hs (k + 1)).2.2.2.2.1
  have hγlt : ∀ j m, j < m → 2 * |γ j| + 1 ≤ |γ m| := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => exact hγS j
    | succ m _ ih => linarith [hγS m, abs_nonneg (γ m)]
  have htail (m : ℕ) : ∀ j, c (j + (m + 1)) ≤ ρ ^ (j + 1) * c m := by
    intro j
    induction j with
    | zero => simpa using hcS m
    | succ j ih =>
      calc c (j + 1 + (m + 1)) = c (j + (m + 1) + 1) := by ring_nf
        _ ≤ ρ * c (j + (m + 1)) := hcS _
        _ ≤ ρ * (ρ ^ (j + 1) * c m) := mul_le_mul_of_nonneg_left ih hρ0.le
        _ = ρ ^ (j + 1 + 1) * c m := by ring
  have hsumm (p : ℕ) : Summable fun k ↦ c k * (1 + |γ k|) ^ p := by
    refine (summable_nat_add_iff p).mp ?_
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hc0 _).le (by positivity))
      (fun k ↦ ?_) summable_geometric_two
    calc c (k + p) * (1 + |γ (k + p)|) ^ p ≤ (1 / 2) ^ (k + p) :=
          (hs (k + p)).2.2.2.2.2.1 p (by omega)
      _ ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hcsum : Summable c := by simpa using hsumm 0
  refine ⟨γ, c, h, fun k ↦ (hs k).1, hc0, hsumm, fun m ↦ (hs m).2.2.2.2.2.2.2,
    fun m s hs12 ↦ ?_⟩
  -- The increment is at least `c_m ‖J 0‖ |s| / 4`.
  set a : ℕ → ℂ := fun k ↦ (c k : ℂ) * (g (γ m - γ k + s) - g (γ m - γ k)) with ha
  have hanorm (k : ℕ) : ‖a k‖ = c k * ‖g (γ m - γ k + s) - g (γ m - γ k)‖ := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 k).le]
  have hglob (v : ℝ) : ‖g (v + s) - g v‖ ≤ J₁ * |s| := hgJ v s J₁ fun w _ ↦ hJ₁ w
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hasum : Summable fun k ↦ ‖a k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [hanorm]; exact mul_le_mul_of_nonneg_left (hglob _) (hc0 k).le)
      (hcsum.mul_right (J₁ * |s|))
  have hsplit := (hasum.of_norm).sum_add_tsum_nat_add (m + 1)
  rw [Finset.sum_range_succ] at hsplit
  have ham : a m = (c m : ℂ) * (g s - g 0) := by simp only [a, sub_self, zero_add]
  have hcm0 : 0 ≤ c m * j₀ * |s| := mul_nonneg (mul_nonneg (hc0 m).le hJ0.le) hs0
  have hfront : ‖∑ k ∈ Finset.range m, a k‖ ≤ c m * j₀ * |s| / 8 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range m, ‖a k‖ ≤
          ∑ k ∈ Finset.range m, (1 / 2) ^ k * (c m * j₀ / 16 * |s|) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          rw [hanorm]
          refine mul_le_mul (hcp k) (hgJ _ _ _ fun w hw ↦ (hs m).2.2.2.2.2.2.1 _ ?_)
            (norm_nonneg _) (by positivity)
          have h1 := hγlt k m hkm
          have h2 := abs_sub_abs_le_abs_sub (γ m) (γ k)
          have h3 := abs_sub_abs_le_abs_sub (γ m - γ k) w
          rw [abs_sub_comm (γ m - γ k) w] at h3
          linarith [abs_nonneg (γ k)]
      _ = (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) * (c m * j₀ / 16 * |s|) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (c m * j₀ / 16 * |s|) :=
          mul_le_mul_of_nonneg_right (sum_geometric_two_le m) (by linarith)
      _ = c m * j₀ * |s| / 8 := by ring
  have hback : ‖∑' j, a (j + (m + 1))‖ ≤ c m * j₀ * |s| / 8 := by
    have hsum' : Summable fun j ↦ ‖a (j + (m + 1))‖ := (summable_nat_add_iff (m + 1)).mpr hasum
    have hgeo : Summable fun j : ℕ ↦ ρ ^ (j + 1) * (c m * J₁ * |s|) :=
      ((summable_geometric_of_lt_one hρ0.le (by linarith)).mul_left (ρ * (c m * J₁ * |s|))).congr
        fun j ↦ by ring
    have hcJ : 0 ≤ c m * J₁ * |s| := mul_nonneg (mul_nonneg (hc0 m).le hJ₁pos.le) hs0
    refine (norm_tsum_le_tsum_norm hsum').trans ?_
    calc ∑' j, ‖a (j + (m + 1))‖ ≤ ∑' j : ℕ, ρ ^ (j + 1) * (c m * J₁ * |s|) := by
          refine hsum'.tsum_le_tsum (fun j ↦ ?_) hgeo
          rw [hanorm]
          calc _ ≤ (ρ ^ (j + 1) * c m) * (J₁ * |s|) :=
                mul_le_mul (htail m j) (hglob _) (norm_nonneg _)
                  (mul_nonneg (pow_nonneg hρ0.le _) (hc0 m).le)
            _ = ρ ^ (j + 1) * (c m * J₁ * |s|) := by ring
      _ = ρ * (1 - ρ)⁻¹ * (c m * J₁ * |s|) := by
          rw [tsum_mul_right]
          congr 1
          simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hρ0.le (by linarith)]
          ring
      _ ≤ 2 * ρ * (c m * J₁ * |s|) := by
          have h1 : (1 - ρ)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]
            linarith
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left h1 hρ0.le).trans_eq (mul_comm _ _)) hcJ
      _ = 2 * (ρ * J₁) * (c m * |s|) := by ring
      _ ≤ 2 * (j₀ / 16) * (c m * |s|) := by
          gcongr
          exact mul_nonneg (hc0 m).le hs0
      _ = c m * j₀ * |s| / 8 := by ring
  have he : a m = ∑' k, a k - ∑ k ∈ Finset.range m, a k - ∑' j, a (j + (m + 1)) := by
    rw [← hsplit]; ring
  have hn : c m * j₀ * |s| / 2 ≤ ‖a m‖ := by
    rw [ham, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 m).le]
    have h1 := hmain s (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (hc0 m).le
    linarith
  have h3 : ‖a m‖ ≤ ‖∑' k, a k‖ + ‖∑ k ∈ Finset.range m, a k‖ + ‖∑' j, a (j + (m + 1))‖ := by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

end Real

/-! ## Relative separation from the flatness of every test -/

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F

local notation "lorder(" χ ", " a ", " p ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (p).1))
    (((a : ℝ) : ℂ) + (((p).2 : ℝ) : ℂ) * Complex.I)
local notation "mellin(" φ ", " η ", " w ")" =>
  (∫ g : C𝔽, (φ).val g * ideleClassNormTwist (η) (w) g ∂μ𝔽)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (what the theorem asks of the zeros on the line at
`2 < s < 3`, #7406). Named statement S_rel (open): relative polynomial separation of pairs on the
line `Re = a`. For every test `φ` there are `c > 0` and `N` such that, whenever `a + iγ`,
`a + iγ'` are distinct zeros of one angular type seen by `φ` and no third zero of that type lies
within `ρ ≤ 1` of `γ`, `|γ' - γ| ≥ c ρ^N (1 + |γ| + size)^(-N)`. A pair can be
super-polynomially close only if a third zero is super-polynomially close too. It is implied by
`LinePolySep`. With `ρ` fixed (the isolation radius `δ` of
`Isolated.spectralStripGeometricKernel_blocks_bddAbove_line_mid_flat`) it holds for ζ under the
Riemann hypothesis, by Littlewood's theorem on gaps. Without it, the third zero that Littlewood's
theorem provides may lie off the line, which the isolation here does not see. With `ρ` free it
is, as far as I know, open even under GRH (both *from memory*).
Reconstruction: The paper does not state this. It is the frozen definition of the scope note
on #7406 at width zero, with the archimedean size `heckeArchSize` of `Sec4b_LineSeparation`. The
note derives it for `2 < s ≤ 3`; here it is derived for `2 < s < 3`, and for `s = 3` in
`Sec4b_LineThreeRelSep`. -/
def LineRelPolySep (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽) : Prop :=
  ∀ φ : BruhatCompactSupport C𝔽, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') →
      (∃ w : ℂ, mellin(φ, χ p.1, w) ≠ 0) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → q ≠ p' → 0 < lorder(χ, a, q) →
          ρ ≤ |q.2 - p.2|) →
        c * ρ ^ N ≤ |p'.2 - p.2| * (1 + |p.2| + heckeArchSize (χ p.1)) ^ N

/-- If the zeros of `ψ` on the line `Re = a` are not relatively polynomially separated, then for
every step `m` there are isolated pairs, at radius `ρ ≤ 1`, at arbitrarily large height with
`e = |γ' - γ| / ρ^m ≤ 2^(-m)` and `e (1 + |γ|)^N` arbitrarily small (the relative version of the
private `lineSep_escape` of `Sec4b_LineSeparation`): apply the failure with exponent `N + m`, and
at bounded height there are finitely many zeros, so the gaps there are bounded below. -/
private theorem relSep_escape (a : ℝ) (ψ : PontryaginDual C𝔽) {Iso : ℝ → ℝ → ℝ → Prop}
    (hfail : ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ γ γ' : ℝ, γ' ≠ γ ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL ψ)
        (((a : ℝ) : ℂ) + ((γ : ℝ) : ℂ) * Complex.I) ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL ψ)
        (((a : ℝ) : ℂ) + ((γ' : ℝ) : ℂ) * Complex.I) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ Iso γ γ' ρ ∧ |γ' - γ| * (1 + |γ|) ^ N < c * ρ ^ N)
    (m N : ℕ) (T ε : ℝ) (hε : 0 < ε) :
    ∃ γ e : ℝ, (∃ γ' ρ : ℝ, γ' ≠ γ ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL ψ)
        (((a : ℝ) : ℂ) + ((γ : ℝ) : ℂ) * Complex.I) ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL ψ)
        (((a : ℝ) : ℂ) + ((γ' : ℝ) : ℂ) * Complex.I) ∧
      0 < ρ ∧ ρ ≤ 1 ∧ Iso γ γ' ρ ∧ e = |γ' - γ| / ρ ^ m ∧ e ≤ (1 / 2) ^ m) ∧
      T ≤ |γ| ∧ e * (1 + |γ|) ^ N < ε := by
  set Z := {γ : ℝ | |γ| ≤ |T| + 1 ∧ 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ)
      (((a : ℝ) : ℂ) + ((γ : ℝ) : ℂ) * Complex.I)} with hZ
  have hZf : Z.Finite := lineSep_zeros_finite a (|T| + 1) ψ
  set S := ((Z ×ˢ Z).image fun q : ℝ × ℝ ↦ |q.2 - q.1|) ∩ Ioi 0 with hS
  have hSf : S.Finite := ((hZf.prod hZf).image _).inter_of_left _
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ S, δ ≤ x := by
    rcases hSf.toFinset.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, le_rfl, fun x hx ↦ ?_⟩
      have : x ∈ hSf.toFinset := hSf.mem_toFinset.mpr hx
      rw [he] at this
      exact absurd this (Finset.notMem_empty x)
    · refine ⟨min 1 (hSf.toFinset.min' hne), lt_min one_pos ?_, min_le_left _ _,
        fun x hx ↦ (min_le_right _ _).trans (hSf.toFinset.min'_le x (hSf.mem_toFinset.mpr hx))⟩
      exact (hSf.mem_toFinset.mp (hSf.toFinset.min'_mem hne)).2
  have hc0 : 0 < min (min ε δ) ((1 / 2 : ℝ) ^ m) := lt_min (lt_min hε hδ0) (by positivity)
  obtain ⟨γ, γ', hne, hz, hz', ρ, hρ, hρ1, hI, hlt⟩ := hfail _ hc0 (N + m)
  have hR1 : 1 ≤ 1 + |γ| := by linarith [abs_nonneg γ]
  have hρm : 0 < ρ ^ m := pow_pos hρ m
  have hρN : ρ ^ N ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hcm : min (min ε δ) ((1 / 2 : ℝ) ^ m) * ρ ^ (N + m) ≤
      min (min ε δ) ((1 / 2 : ℝ) ^ m) * ρ ^ m := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hρm.le hρN) hc0.le
  have hkey : |γ' - γ| * (1 + |γ|) ^ N < min (min ε δ) ((1 / 2 : ℝ) ^ m) * ρ ^ m :=
    calc |γ' - γ| * (1 + |γ|) ^ N ≤ |γ' - γ| * (1 + |γ|) ^ (N + m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) (abs_nonneg _)
      _ < _ := hlt
      _ ≤ _ := hcm
  have hhlt : |γ' - γ| < min (min ε δ) ((1 / 2 : ℝ) ^ m) * ρ ^ m :=
    lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR1)) hkey
  refine ⟨γ, |γ' - γ| / ρ ^ m, ⟨γ', ρ, hne, hz, hz', hρ, hρ1, hI, rfl, ?_⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hρm]
    exact hhlt.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρm.le)
  · by_contra hTγ
    push Not at hTγ
    have hgap : δ ≤ |γ' - γ| := by
      by_cases hγ' : |γ'| ≤ |T| + 1
      · refine hδ _ ⟨⟨(γ, γ'), ⟨⟨?_, hz⟩, hγ', hz'⟩, rfl⟩, ?_⟩
        · linarith [le_abs_self T]
        · exact abs_pos.mpr (sub_ne_zero.mpr hne)
      · push Not at hγ'
        have h1 := abs_sub_abs_le_abs_sub γ' γ
        linarith [le_abs_self T]
    have hsmall : min (min ε δ) ((1 / 2 : ℝ) ^ m) * ρ ^ m ≤ δ :=
      (mul_le_of_le_one_right hc0.le (pow_le_one₀ hρ.le hρ1)).trans
        ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hρm]
    exact hkey.trans_le (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) hρm.le)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
The Mellin transform on the line, at the character `η`, of the test `conj η · G(L)` is
`c ∫ G(t) e^{iut} dt`, with `c = lineTwoScalar F` (the value version of the private
`lineSep_deriv_characterNormTest` of `Sec4b_LineSeparation`).
Reconstruction: The paper does not state this. It is a step of the gliding hump of
`lineTypeRelSep_of_forall_flat`, public for `forall_farField_of_blocks_bddAbove_line_mid` of
`Sec4b_LineTripleSep`. -/
theorem relSep_mellin_characterNormTest (η : PontryaginDual C𝔽) (G : ℝ → ℂ)
    (hG : Continuous G) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ x, φ.val x = ((η⁻¹ x : Circle) : ℂ) *
      G (Real.log ((ideleClassNorm F x : ℝ≥0) : ℝ))) (u : ℝ) :
    mellin(φ, η, (u : ℂ) * Complex.I) =
      (lineTwoScalar F : ℝ) • ∫ t : ℝ, G t * Complex.exp (↑(u * t) * Complex.I) := by
  have hint : ∀ g : C𝔽, φ.val g * ideleClassNormTwist η ((u : ℂ) * Complex.I) g =
      G (L g) * Complex.exp (↑(u * L g) * Complex.I) := by
    intro g
    rw [hφ, lineTwo_twist_line]
    have h1 : ((η⁻¹ g : Circle) : ℂ) * (η g : ℂ) = 1 := by
      have h0 : η⁻¹ g * η g = 1 := by
        change (η⁻¹ * η) g = 1
        rw [inv_mul_cancel]
        rfl
      rw [← Circle.coe_mul, h0, Circle.coe_one]
    calc _ = (((η⁻¹ g : Circle) : ℂ) * (η g : ℂ)) *
          (G (L g) * Complex.exp (↑(u * L g) * Complex.I)) := by ring
      _ = _ := by rw [h1, one_mul]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ G t * Complex.exp (↑(u * t) * Complex.I)) volume :=
    (by fun_prop : Continuous fun t : ℝ ↦ G t * Complex.exp (↑(u * t) * Complex.I))
      |>.aestronglyMeasurable
  rw [integral_congr_ae (ae_of_all _ hint),
    lineTwo_integral_comp_log (fun t : ℝ ↦ G t * Complex.exp (↑(u * t) * Complex.I)) hmeas]

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk M′ for one angular type. Suppose every test is
nearly constant next to every isolated pair of zeros on the line `Re = a`, with constants that
do not depend on the isolation radius: there are `C`, `A₁`, `ε₀ > 0` and `k` such that, if
`a + iγ` and `a + iγ'` are distinct zeros of one angular type `ω` and every other zero of that
type is at distance at least `ρ ∈ (0, 1]` from `γ`, then the Mellin transform
`M(u) = ∫ φ · twist(χ ω)(u i)` satisfies `‖M(t) - M(γ)‖ ≤ C (|γ' - γ| / |t - γ|)^θ` for every
`t` on the side of `γ` away from `γ'` with `A₁ |γ' - γ| ≤ |t - γ| ≤ ε₀ ρ^k`. Then the zeros of
each angular type `ω` are relatively polynomially separated: there are `c > 0` and `N` with
`|γ' - γ| ≥ c ρ^N (1 + |γ|)^(-N)` for every such pair. No such separation is known.
Reconstruction: The paper does not state this. If it fails, then for every step `m` there are
isolated pairs `(γ, γ')` at radius `ρ`, at heights as large as wanted, with
`e = |γ' - γ| / ρ^m ≤ 2^(-m)` and `e (1 + |γ|)^N` as small as wanted (`relSep_escape`). The
test `conj (χ ω) · f(L) · ∑ c_m e^{-i γ_m L}` (`exists_characterNormTest`), with a bump `f ≥ 0`
on `(1/2, 3/2)`, has `M(u) = c_F ∑ c_j ĝ(u - γ_j)`, where `ĝ(v) = ∫ e^{ivt} f(t) dt`. The
gliding hump for increments (`relSep_glidingHump`) chooses the pairs and `c_m ≥ 2^m e_m^θ` so
that `‖M(γ_m + s) - M(γ_m)‖ ≥ c_F c_m |s| ∫ t f(t) dt / 4` for `|s| ≤ 1/2`: the term `j = m`
is at least `(2/π) |s| ∫ t f(t) dt` since `sin x ≥ 2x/π` on `[0, π/2]`, and the mean value
theorem and the decay of `ĝ'` bound the others. At `|s| = min(ε₀, 1/2) ρ_m^k`, on the side away
from `γ_m'`, the window holds for large `m`, and `(|γ_m' - γ_m| / |s|)^θ ≤ e_m^θ ρ_m^k /
min(ε₀, 1/2)^θ` once `(m - k) θ ≥ k`, so the lower bound wins as `2^m → ∞`. -/
theorem lineTypeRelSep_of_forall_flat (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {θ : ℝ} (hθ : 0 < θ)
    (hflat : ∀ φ : BruhatCompactSupport C𝔽, ∃ C A₁ ε₀ : ℝ, ∃ k : ℕ, 0 < ε₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
        0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') →
        (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → q ≠ p' → 0 < lorder(χ, a, q) →
          ρ ≤ |q.2 - p.2|) →
        ∀ t : ℝ, (t - p.2) * (p'.2 - p.2) ≤ 0 → A₁ * |p'.2 - p.2| ≤ |t - p.2| →
          |t - p.2| ≤ ε₀ * ρ ^ k →
          ‖mellin(φ, χ p.1, (t : ℂ) * Complex.I) - mellin(φ, χ p.1, (p.2 : ℂ) * Complex.I)‖ ≤
            C * (|p'.2 - p.2| / |t - p.2|) ^ θ)
    (ω : PontryaginDual C₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ γ γ' : ℝ, γ' ≠ γ → 0 < lorder(χ, a, (ω, γ)) →
      0 < lorder(χ, a, (ω, γ')) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ γ'' : ℝ, γ'' ≠ γ → γ'' ≠ γ' → 0 < lorder(χ, a, (ω, γ'')) → ρ ≤ |γ'' - γ|) →
      c * ρ ^ N ≤ |γ' - γ| * (1 + |γ|) ^ N := by
  by_contra hneg
  push Not at hneg
  -- The failing pairs, indexed by the step `m`.
  let Iso : ℝ → ℝ → ℝ → Prop := fun γ γ' ρ ↦
    ∀ γ'' : ℝ, γ'' ≠ γ → γ'' ≠ γ' → 0 < lorder(χ, a, (ω, γ'')) → ρ ≤ |γ'' - γ|
  let Pair : ℕ → ℝ → ℝ → Prop := fun m γ e ↦ ∃ γ' ρ : ℝ, γ' ≠ γ ∧
      0 < lorder(χ, a, (ω, γ)) ∧ 0 < lorder(χ, a, (ω, γ')) ∧
      0 < ρ ∧ ρ ≤ 1 ∧ Iso γ γ' ρ ∧ e = |γ' - γ| / ρ ^ m ∧ e ≤ (1 / 2) ^ m
  have hesc : ∀ (m N : ℕ) (T ε : ℝ), 0 < ε →
      ∃ γ e : ℝ, Pair m γ e ∧ T ≤ |γ| ∧ e * (1 + |γ|) ^ N < ε :=
    fun m N T ε hε ↦ relSep_escape a (χ ω) (Iso := Iso) hneg m N T ε hε
  have hh : ∀ m γ e, Pair m γ e → 0 ≤ e := by
    rintro m γ e ⟨γ', ρ, -, -, -, hρ, -, -, rfl, -⟩
    positivity
  -- The profile and its Fourier transform.
  obtain ⟨f, hfs, hfc, hf0, hsupp, hm₁⟩ := relSep_profile
  set fc : ℝ → ℂ := fun t ↦ (f t : ℂ) with hfc_def
  have hfcs : ContDiff ℝ (⊤ : ℕ∞) fc := Complex.ofRealCLM.contDiff.comp hfs
  have hfcc : HasCompactSupport fc := hfc.comp_left Complex.ofReal_zero
  set g : ℝ → ℂ := fun v ↦ ∫ t : ℝ, Complex.exp (↑(v * t) * Complex.I) * fc t with hg
  set J : ℝ → ℂ := fun v ↦ ∫ t : ℝ, Complex.exp (↑(v * t) * Complex.I) * ((t : ℂ) * fc t)
    with hJ
  have hJ0v : J 0 = ((∫ t : ℝ, t * f t : ℝ) : ℂ) := by
    simp only [J, fc]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp
  have hJ0 : 0 < ‖J 0‖ := by
    rw [hJ0v, Complex.norm_real, Real.norm_of_nonneg hm₁.le]
    exact hm₁
  have hJd := lineSep_fourier_decay (g := fun t : ℝ ↦ (t : ℂ) * fc t)
    (Complex.ofRealCLM.contDiff.mul hfcs) hfcc.mul_left
  have hgJ : ∀ v s B : ℝ, (∀ w : ℝ, |w - v| ≤ |s| → ‖J w‖ ≤ B) → ‖g (v + s) - g v‖ ≤ B * |s| :=
    relSep_norm_sub_le (fun v ↦ relSep_hasDerivAt hfcs.continuous hfcc v)
  have hmain : ∀ s : ℝ, |s| ≤ 1 → ‖J 0‖ * |s| ≤ 2 * ‖g s - g 0‖ := by
    intro s hs
    rw [hJ0v, Complex.norm_real, Real.norm_of_nonneg hm₁.le]
    exact relSep_main hfs.continuous hfc hf0 hsupp hm₁.le hs
  -- The gliding hump.
  obtain ⟨γs, cs, es, hpair, hc0, hsumm, hce, hlow⟩ :=
    relSep_glidingHump hθ hJ0 hJd hgJ hmain hh hesc
  have hcsum : Summable cs := by simpa using hsumm 0
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ,
      E = fun t ↦ ∑' k, (cs k : ℂ) * Complex.exp (↑(-(γs k * t)) * Complex.I) := ⟨_, rfl⟩
  have hEs : ContDiff ℝ (⊤ : ℕ∞) E := hE ▸ lineSep_series_contDiff (fun k ↦ (hc0 k).le) hsumm
  have hGs : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ fc t * E t := hfcs.mul hEs
  have hGc : HasCompactSupport fun t ↦ fc t * E t := hfcc.mul_right
  obtain ⟨φ, hφ⟩ := exists_characterNormTest (χ ω)⁻¹ _ hGs hGc
  obtain ⟨C, A₁, ε₀, k, hε₀, hC⟩ := hflat φ
  have hcF0 : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  -- The Mellin transform of `φ` at the type `ω` on the line.
  have hgb (v : ℝ) : ‖g v‖ ≤ ∫ t : ℝ, ‖fc t‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
  have hsumg (u : ℝ) : Summable fun j ↦ (cs j : ℂ) * g (u - γs j) := by
    refine Summable.of_norm_bounded (hcsum.mul_right (∫ t : ℝ, ‖fc t‖)) fun j ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 j).le]
    exact mul_le_mul_of_nonneg_left (hgb _) (hc0 j).le
  have hMv (u : ℝ) : mellin(φ, χ ω, (u : ℂ) * Complex.I) =
      (lineTwoScalar F : ℝ) • ∑' j, (cs j : ℂ) * g (u - γs j) := by
    rw [relSep_mellin_characterNormTest (χ ω) _ hGs.continuous φ hφ u]
    congr 1
    rw [hE]
    exact relSep_integral_series hfcs.continuous hfcc (fun j ↦ (hc0 j).le) hcsum u
  -- The step `m`.
  have hε₁0 : 0 < min ε₀ (1 / 2) := lt_min hε₀ (by norm_num)
  have hε₁2 : min ε₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hε₁ε : min ε₀ (1 / 2) ≤ ε₀ := min_le_left _ _
  have hYθ : 0 < min ε₀ (1 / 2) ^ θ := Real.rpow_pos_of_pos hε₁0 θ
  have hK0 : 0 < (lineTwoScalar F : ℝ) * ‖J 0‖ * (min ε₀ (1 / 2) * min ε₀ (1 / 2) ^ θ) := by
    positivity
  obtain ⟨m, hm1, hm2, hm3⟩ := ((eventually_ge_atTop (k + ⌈(k : ℝ) / θ⌉₊)).and
    (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_gt_atTop
      (|A₁| / min ε₀ (1 / 2))).and
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_gt_atTop
      (4 * |C| / ((lineTwoScalar F : ℝ) * ‖J 0‖ *
        (min ε₀ (1 / 2) * min ε₀ (1 / 2) ^ θ)))))).exists
  have hkm : k ≤ m := le_trans (Nat.le_add_right _ _) hm1
  have hkθ : (k : ℝ) ≤ ((m - k : ℕ) : ℝ) * θ := by
    have h1 : (k : ℝ) / θ ≤ ⌈(k : ℝ) / θ⌉₊ := Nat.le_ceil _
    have h2 : (⌈(k : ℝ) / θ⌉₊ : ℝ) ≤ ((m - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈(k : ℝ) / θ⌉₊ ≤ m - k)
    exact (div_le_iff₀ hθ).mp (h1.trans h2)
  obtain ⟨γ', ρ, hne, hz, hz', hρ, hρ1, hiso, he, he1⟩ := hpair m
  have hh0 : 0 < |γ' - γs m| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hρm : 0 < ρ ^ m := pow_pos hρ m
  have hhe : |γ' - γs m| = es m * ρ ^ m := by rw [he, div_mul_cancel₀ _ hρm.ne']
  have he0 : 0 < es m := by rw [he]; positivity
  have hρmk : ρ ^ m ≤ ρ ^ k := pow_le_pow_of_le_one hρ.le hρ1 hkm
  have hb0 : 0 < min ε₀ (1 / 2) * ρ ^ k := by positivity
  have hb2 : min ε₀ (1 / 2) * ρ ^ k ≤ 1 / 2 :=
    calc min ε₀ (1 / 2) * ρ ^ k ≤ 1 / 2 * 1 :=
          mul_le_mul hε₁2 (pow_le_one₀ hρ.le hρ1) (by positivity) (by norm_num)
      _ = 1 / 2 := by ring
  obtain ⟨s, hsb, hside⟩ : ∃ s : ℝ, |s| = min ε₀ (1 / 2) * ρ ^ k ∧ s * (γ' - γs m) ≤ 0 := by
    rcases le_total (γ' - γs m) 0 with h0 | h0
    · exact ⟨_, abs_of_pos hb0, mul_nonpos_of_nonneg_of_nonpos hb0.le h0⟩
    · exact ⟨-(min ε₀ (1 / 2) * ρ ^ k), by rw [abs_neg, abs_of_pos hb0],
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb0.le) h0⟩
  -- The flatness at `t = γ_m + s`.
  have hA : A₁ * |γ' - γs m| ≤ |γs m + s - γs m| := by
    rw [add_sub_cancel_left, hsb]
    have hA2 : |A₁| * (1 / 2) ^ m ≤ min ε₀ (1 / 2) := by
      rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε₁0).mp hm2
      linarith
    calc A₁ * |γ' - γs m| ≤ |A₁| * |γ' - γs m| :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hh0.le
      _ ≤ |A₁| * ((1 / 2) ^ m * ρ ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [hhe]
          exact mul_le_mul he1 hρmk hρm.le (by positivity)
      _ = |A₁| * (1 / 2) ^ m * ρ ^ k := by ring
      _ ≤ min ε₀ (1 / 2) * ρ ^ k := mul_le_mul_of_nonneg_right hA2 (pow_nonneg hρ.le k)
  have hup : ‖mellin(φ, χ ω, ((γs m + s : ℝ) : ℂ) * Complex.I) -
      mellin(φ, χ ω, ((γs m : ℝ) : ℂ) * Complex.I)‖ ≤
      C * (|γ' - γs m| / (min ε₀ (1 / 2) * ρ ^ k)) ^ θ := by
    have h1 := hC ρ hρ hρ1 (ω, γs m) (ω, γ') rfl (fun h ↦ hne (congrArg Prod.snd h)) hz hz'
      (by
        rintro ⟨ω', γ''⟩ hq1 hq2 hq3 hq4
        simp only at hq1 hq4 ⊢
        rw [hq1] at hq4
        exact hiso γ'' (fun h ↦ hq2 (by rw [hq1, h])) (fun h ↦ hq3 (by rw [hq1, h])) hq4)
      (γs m + s)
      (show (γs m + s - γs m) * (γ' - γs m) ≤ 0 by rw [add_sub_cancel_left]; exact hside)
      hA
      (show |γs m + s - γs m| ≤ ε₀ * ρ ^ k by
        rw [add_sub_cancel_left, hsb]
        exact mul_le_mul_of_nonneg_right hε₁ε (pow_nonneg hρ.le k))
    simp only at h1
    rwa [add_sub_cancel_left, hsb] at h1
  -- The lower bound from the hump.
  have hdiff : mellin(φ, χ ω, ((γs m + s : ℝ) : ℂ) * Complex.I) -
      mellin(φ, χ ω, ((γs m : ℝ) : ℂ) * Complex.I) =
      (lineTwoScalar F : ℝ) • ∑' j, (cs j : ℂ) * (g (γs m - γs j + s) - g (γs m - γs j)) := by
    rw [hMv (γs m + s), hMv (γs m), ← smul_sub, ← (hsumg _).tsum_sub (hsumg _)]
    congr 1
    refine tsum_congr fun j ↦ ?_
    rw [mul_sub, show γs m + s - γs j = γs m - γs j + s by ring]
  have hnorm : (lineTwoScalar F : ℝ) * (cs m * ‖J 0‖ * |s| / 4) ≤
      ‖mellin(φ, χ ω, ((γs m + s : ℝ) : ℂ) * Complex.I) -
        mellin(φ, χ ω, ((γs m : ℝ) : ℂ) * Complex.I)‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hlow m s (by rw [hsb]; exact hb2)) (NNReal.coe_nonneg _)
  -- The comparison.
  have hq : |γ' - γs m| / (min ε₀ (1 / 2) * ρ ^ k) = es m / min ε₀ (1 / 2) * ρ ^ (m - k) := by
    rw [hhe, ← pow_sub_mul_pow ρ hkm]
    field_simp
  have hrpow : (|γ' - γs m| / (min ε₀ (1 / 2) * ρ ^ k)) ^ θ ≤
      es m ^ θ / min ε₀ (1 / 2) ^ θ * ρ ^ k := by
    rw [hq, Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow he0.le hε₁0.le θ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast_mul hρ.le, ← Real.rpow_natCast ρ k]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hkθ
  have hkey : 4 * |C| < 2 ^ m * ((lineTwoScalar F : ℝ) * ‖J 0‖ *
      (min ε₀ (1 / 2) * min ε₀ (1 / 2) ^ θ)) := (div_lt_iff₀ hK0).mp hm3
  have heθ : 0 < es m ^ θ := Real.rpow_pos_of_pos he0 θ
  have hlt : C * (|γ' - γs m| / (min ε₀ (1 / 2) * ρ ^ k)) ^ θ <
      (lineTwoScalar F : ℝ) * (cs m * ‖J 0‖ * |s| / 4) := by
    have hX : 0 ≤ (|γ' - γs m| / (min ε₀ (1 / 2) * ρ ^ k)) ^ θ := by positivity
    have hW : 0 < es m ^ θ * ρ ^ k / (4 * min ε₀ (1 / 2) ^ θ) := by positivity
    calc C * (|γ' - γs m| / (min ε₀ (1 / 2) * ρ ^ k)) ^ θ ≤
          |C| * (|γ' - γs m| / (min ε₀ (1 / 2) * ρ ^ k)) ^ θ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hX
      _ ≤ |C| * (es m ^ θ / min ε₀ (1 / 2) ^ θ * ρ ^ k) :=
          mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
      _ = (4 * |C|) * (es m ^ θ * ρ ^ k / (4 * min ε₀ (1 / 2) ^ θ)) := by
          field_simp
      _ < (2 ^ m * ((lineTwoScalar F : ℝ) * ‖J 0‖ * (min ε₀ (1 / 2) * min ε₀ (1 / 2) ^ θ))) *
            (es m ^ θ * ρ ^ k / (4 * min ε₀ (1 / 2) ^ θ)) := mul_lt_mul_of_pos_right hkey hW
      _ = (lineTwoScalar F : ℝ) * ((2 ^ m * es m ^ θ) * ‖J 0‖ * (min ε₀ (1 / 2) * ρ ^ k) / 4) := by
          field_simp
      _ ≤ (lineTwoScalar F : ℝ) * (cs m * ‖J 0‖ * |s| / 4) := by
          rw [hsb]
          gcongr
          exact hce m
  linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk M′ for a test that sees finitely many angular
types: under the flatness hypothesis of `lineTypeRelSep_of_forall_flat`, a test `φ₀` with a
nonzero Mellin transform at only finitely many angular types satisfies the clause of
`LineRelPolySep`.
Reconstruction: The paper does not state this. It is `lineTypeRelSep_of_forall_flat` for each of
the finitely many types, with the smallest constant and the largest exponent; since `ρ ≤ 1` a
larger exponent only lowers `c ρ^N`, and the archimedean size only enlarges `1 + |γ|`. -/
theorem lineRelPolySep_test_of_forall_flat (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {θ : ℝ} (hθ : 0 < θ)
    (hflat : ∀ φ : BruhatCompactSupport C𝔽, ∃ C A₁ ε₀ : ℝ, ∃ k : ℕ, 0 < ε₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
        0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') →
        (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → q ≠ p' → 0 < lorder(χ, a, q) →
          ρ ≤ |q.2 - p.2|) →
        ∀ t : ℝ, (t - p.2) * (p'.2 - p.2) ≤ 0 → A₁ * |p'.2 - p.2| ≤ |t - p.2| →
          |t - p.2| ≤ ε₀ * ρ ^ k →
          ‖mellin(φ, χ p.1, (t : ℂ) * Complex.I) - mellin(φ, χ p.1, (p.2 : ℂ) * Complex.I)‖ ≤
            C * (|p'.2 - p.2| / |t - p.2|) ^ θ)
    (φ₀ : BruhatCompactSupport C𝔽)
    (hfin : {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ₀, χ ω, w) ≠ 0}.Finite) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') →
      (∃ w : ℂ, mellin(φ₀, χ p.1, w) ≠ 0) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → q ≠ p' → 0 < lorder(χ, a, q) →
          ρ ≤ |q.2 - p.2|) →
        c * ρ ^ N ≤ |p'.2 - p.2| * (1 + |p.2| + heckeArchSize (χ p.1)) ^ N := by
  choose cω hcω Nω hNω using lineTypeRelSep_of_forall_flat a χ hθ hflat
  set S := hfin.toFinset
  have hsum0 : 0 ≤ ∑ ω ∈ S, 1 / cω ω := Finset.sum_nonneg fun ω _ ↦ (one_div_pos.mpr (hcω ω)).le
  have hden : 0 < 1 + ∑ ω ∈ S, 1 / cω ω := by linarith
  refine ⟨1 / (1 + ∑ ω ∈ S, 1 / cω ω), one_div_pos.mpr hden, ∑ ω ∈ S, Nω ω, ?_⟩
  rintro ⟨ω, γ⟩ ⟨ω', γ'⟩ hsame hne hz hz' hM ρ hρ hρ1 hiso
  simp only at hsame
  subst hsame
  have hmem : ω' ∈ S := hfin.mem_toFinset.mpr hM
  have hγne : γ' ≠ γ := fun h ↦ hne (by rw [h])
  have h1 := hNω ω' γ γ' hγne hz hz' ρ hρ hρ1 fun γ'' h1 h2 h3 ↦
    hiso (ω', γ'') rfl (fun h ↦ h1 (congrArg Prod.snd h)) (fun h ↦ h2 (congrArg Prod.snd h)) h3
  have hc_le : 1 / (1 + ∑ ω ∈ S, 1 / cω ω) ≤ cω ω' := by
    have hone := Finset.single_le_sum (f := fun ω ↦ 1 / cω ω)
      (fun ω _ ↦ (one_div_pos.mpr (hcω ω)).le) hmem
    rw [div_le_iff₀ hden]
    calc (1 : ℝ) = cω ω' * (1 / cω ω') := by field_simp [(hcω ω').ne']
      _ ≤ cω ω' * (1 + ∑ ω ∈ S, 1 / cω ω) :=
          mul_le_mul_of_nonneg_left (by linarith) (hcω ω').le
  have hN_le : Nω ω' ≤ ∑ ω ∈ S, Nω ω :=
    Finset.single_le_sum (f := Nω) (fun _ _ ↦ Nat.zero_le _) hmem
  have hb1 : 1 ≤ 1 + |γ| := by linarith [abs_nonneg γ]
  have hb2 : 1 + |γ| ≤ 1 + |γ| + heckeArchSize (χ ω') := by
    linarith [heckeArchSize_nonneg (χ ω')]
  calc 1 / (1 + ∑ ω ∈ S, 1 / cω ω) * ρ ^ (∑ ω ∈ S, Nω ω) ≤ cω ω' * ρ ^ Nω ω' :=
        mul_le_mul hc_le (pow_le_pow_of_le_one hρ.le hρ1 hN_le) (pow_nonneg hρ.le _) (hcω ω').le
    _ ≤ |γ' - γ| * (1 + |γ|) ^ Nω ω' := h1
    _ ≤ |γ' - γ| * (1 + |γ| + heckeArchSize (χ ω')) ^ (∑ ω ∈ S, Nω ω) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (pow_le_pow_left₀ (by linarith) hb2 _).trans
          (pow_le_pow_right₀ (hb1.trans hb2) hN_le)

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk M′ (`lineRelPolySep_of_forall_flat` of the research
note) when every test sees finitely many angular types: if every test is nearly constant next to
every isolated pair of zeros, with constants uniform in the isolation radius `ρ ≤ 1` and a window
`ε₀ ρ^k`, then the zeros on the line are relatively polynomially separated (`LineRelPolySep`).
Deviation: The frozen statement has no hypothesis `hfin`, and has the unused hypotheses `0 < a`,
`IsSpectralBasepointChoice χ` and a norm section on whose image `χ` is trivial, which are dropped.
Without `hfin` the proof needs a test that sees infinitely many failing angular types, with
prescribed modulations, as for `linePolySep_iff_forall_lineMellinSpacing_of_finite`; that such a
series is a test is not in Lean.
Reconstruction: The paper does not state this. It is `lineRelPolySep_test_of_forall_flat` for
every test. -/
theorem lineRelPolySep_of_forall_flat_of_finite (a : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) {θ : ℝ} (hθ : 0 < θ)
    (hflat : ∀ φ : BruhatCompactSupport C𝔽, ∃ C A₁ ε₀ : ℝ, ∃ k : ℕ, 0 < ε₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
        0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') →
        (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → q ≠ p' → 0 < lorder(χ, a, q) →
          ρ ≤ |q.2 - p.2|) →
        ∀ t : ℝ, (t - p.2) * (p'.2 - p.2) ≤ 0 → A₁ * |p'.2 - p.2| ≤ |t - p.2| →
          |t - p.2| ≤ ε₀ * ρ ^ k →
          ‖mellin(φ, χ p.1, (t : ℂ) * Complex.I) - mellin(φ, χ p.1, (p.2 : ℂ) * Complex.I)‖ ≤
            C * (|p'.2 - p.2| / |t - p.2|) ^ θ)
    (hfin : ∀ φ : BruhatCompactSupport C𝔽,
      {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ, χ ω, w) ≠ 0}.Finite) :
    LineRelPolySep a χ :=
  fun φ ↦ lineRelPolySep_test_of_forall_flat a χ hθ hflat φ (hfin φ)

/-! ## The open statement at width zero and `2 < s < 3` -/

section Blocks

open UniformSpace
open scoped NumberField.AdeleRing TensorProduct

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

/-- Paper: Theorem 10.4.3.5(2), p. 472. At width zero and Sobolev order `2 < s < 3`, the open
statement for every test and every basis realizing the strip jets makes every test nearly
constant next to every isolated pair of zeros on the line, with constants uniform in the
isolation radius: this is the hypothesis of `lineTypeRelSep_of_forall_flat`, with `θ = s - 2`.
Deviation: The scope note on #7406 states this for `2 < s ≤ 3`. The case `s = 3`, with
`θ = 1/2`, is `forall_flat_of_blocks_bddAbove_line_three` of `Sec4b_LineThreeRelSep`.
Reconstruction: The paper does not state this. For each test take the basis of
`spectralStripMarkushevichBasis` and a bound `B` of the block sums; at width zero the zeros of
the strip are the points `(ω, 0, γ)` with `a + iγ` a zero on the line, and
`lineMid_flat_uniform` gives the bound with constant `C B`. -/
theorem forall_flat_of_blocks_bddAbove_line_mid
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hline : α = 0) (hs2 : 2 < s) (hs3 : s < 3)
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
  refine ⟨s - 2, by linarith, fun φ ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbdd φ x f ⟨hb, hD⟩
  obtain ⟨C, A₁, ε₀, k, hε₀, hR⟩ := lineMid_flat_uniform a hα hs φ χ hχ x f ⟨hb, hD⟩ hline hs2 hs3
  refine ⟨C * B, A₁, ε₀, k, hε₀, fun ρ hρ hρ1 p p' h1 h2 hp hp' hiso t ht hA hwin ↦ ?_⟩
  obtain ⟨e1, e2, e3⟩ := hconv ρ p p' hp hp' h1 h2 hiso
  exact hR B (fun K ↦ hB ⟨K, rfl⟩) ρ hρ hρ1 (mk p hp) (mk p' hp') e1 e2 e3 t ht hA hwin

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk T for one angular type: at width zero and Sobolev
order `2 < s < 3`, the open statement for every test and every basis realizing the strip jets
implies that the zeros of each angular type `ω` on the line `Re = a` are relatively polynomially
separated: there are `c > 0` and `N` with `|γ' - γ| ≥ c ρ^N (1 + |γ|)^(-N)` whenever `a + iγ`
and `a + iγ'` are distinct zeros of type `ω` and every other zero of type `ω` is at distance at
least `ρ ∈ (0, 1]` from `γ`. No such separation is known.
Reconstruction: The paper does not state this. It is `forall_flat_of_blocks_bddAbove_line_mid`
followed by `lineTypeRelSep_of_forall_flat`. -/
theorem lineTypeRelSep_of_blocks_bddAbove_line_mid
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hline : α = 0) (hs2 : 2 < s) (hs3 : s < 3) (ω : PontryaginDual C₁) :
    (∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ γ γ' : ℝ, γ' ≠ γ → 0 < lorder(χ, a, (ω, γ)) →
        0 < lorder(χ, a, (ω, γ')) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        (∀ γ'' : ℝ, γ'' ≠ γ → γ'' ≠ γ' → 0 < lorder(χ, a, (ω, γ'')) → ρ ≤ |γ'' - γ|) →
        c * ρ ^ N ≤ |γ' - γ| * (1 + |γ|) ^ N := by
  intro hbdd
  obtain ⟨θ, hθ, hflat⟩ := forall_flat_of_blocks_bddAbove_line_mid a hα hs χ hχ hline hs2 hs3 hbdd
  exact lineTypeRelSep_of_forall_flat a χ hθ hflat ω

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk T for a test that sees finitely many angular
types: at width zero and Sobolev order `2 < s < 3`, the open statement for every test and every
basis realizing the strip jets implies the clause of `LineRelPolySep` for every test `φ₀` with a
nonzero Mellin transform at only finitely many angular types.
Reconstruction: The paper does not state this. It is `forall_flat_of_blocks_bddAbove_line_mid`
followed by `lineRelPolySep_test_of_forall_flat`. -/
theorem lineRelPolySep_test_of_blocks_bddAbove_line_mid
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hline : α = 0) (hs2 : 2 < s) (hs3 : s < 3) (φ₀ : BruhatCompactSupport C𝔽)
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
  obtain ⟨θ, hθ, hflat⟩ := forall_flat_of_blocks_bddAbove_line_mid a hα hs χ hχ hline hs2 hs3 hbdd
  exact lineRelPolySep_test_of_forall_flat a χ hθ hflat φ₀ hfin

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk T (`lineRelPolySep_of_blocks_bddAbove_line_mid` of
the scope note) when every test sees finitely many angular types: at width zero and Sobolev
order `2 < s < 3`, the open statement for every test and every basis realizing the strip jets
implies relative polynomial separation of the zeros on the line (`LineRelPolySep`).
Deviation: The frozen statement is for `2 < s ≤ 3`, has no hypothesis `hfin`, and has the unused
hypotheses `0 < a` and a norm section on whose image `χ` is trivial, which are dropped. The
case `s = 3` is `lineRelPolySep_of_blocks_bddAbove_line_three_of_finite` of
`Sec4b_LineThreeRelSep`. Without `hfin` chunk M′ needs a test that sees infinitely many
angular types with prescribed modulations, which is not in Lean (see
`lineRelPolySep_of_forall_flat_of_finite`).
Reconstruction: The paper does not state this. It is `forall_flat_of_blocks_bddAbove_line_mid`
followed by `lineRelPolySep_of_forall_flat_of_finite`. -/
theorem lineRelPolySep_of_blocks_bddAbove_line_mid_of_finite
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hline : α = 0) (hs2 : 2 < s) (hs3 : s < 3)
    (hfin : ∀ φ : BruhatCompactSupport C𝔽,
      {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ, χ ω, w) ≠ 0}.Finite) :
    (∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      LineRelPolySep a χ := by
  intro hbdd
  obtain ⟨θ, hθ, hflat⟩ := forall_flat_of_blocks_bddAbove_line_mid a hα hs χ hχ hline hs2 hs3 hbdd
  exact lineRelPolySep_of_forall_flat_of_finite a χ hθ hflat hfin

end Blocks

end RiemannMasullo
