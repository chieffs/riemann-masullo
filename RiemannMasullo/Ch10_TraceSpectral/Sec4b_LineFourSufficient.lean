module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSobolev
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSeparation
public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselInterpolation
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec3_TraceClass
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing
import RiemannMasullo.ForMathlib.Analysis.Fourier.SecondOrderPlancherel
import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselCutoff
import RiemannMasullo.ForMathlib.Analysis.Fourier.HatEnergy
import RiemannMasullo.ForMathlib.Topology.Algebra.InfiniteSum.PolynomialCount
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Polynomial separation of the zeros gives the geometric bound at width zero and order four

Theorem 10.4.3.5(2), p. 472 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove`), at width
`α = 0` and Sobolev order `s = 4`: the named open statement S₁ of `Sec4b_LineSeparation`,
polynomial separation of the zeros on the line (`LinePolySep`), implies the conclusion of the
open statement for every test and every Markushevich basis realizing the strip jets
(`lineFour_blocks_bddAbove_of_linePolySep`). This file does not import `Sec4b_Isolated`;
`Isolated.spectralStripGeometricKernel_blocks_bddAbove_line_four_between` places the result next
to the converse direction there.

At `s = 4` the Sobolev norm, read on the frequency line through the angular Fourier transform,
is the local form `∫ |ψ|² + 2 |ψ'|² + |ψ''|²` (`weighted_plancherel_two`). The proof has four
parts.
- B1, the bump competitor: a bump of width `h` at the ordinate, where `h ≤ 1` is at most the
  distance to the other zeros of the type, has the coordinates of the basis vector, so the lift
  has squared norm `O(h⁻³)` (`lineFour_lift_norm_sq_le`).
- B2, localization: the lift is a limit of profile vectors whose cut-off defects tend to zero
  (it is orthogonal to the theta subspace, and cutting the profile off away from the ordinate
  keeps every jet), so its energy at distance `R` from the ordinate is at most `θ^R` times its
  norm, with `θ < 1` independent of the configuration (hole filling).
- B3, the row bound: the output `A(φ) u - M(γ) u` has profile `(M - M(γ)) ψ`, whose energy is at
  most `8 ∫ μ e(ψ)`, with `μ = |M - M(γ)|² + |M'|² + |M''|²`. By localization and the rapid decay
  of `M` this is `O((1 + |γ| + κ)^(-2N))` times the norm of the lift.
- B4, the summation: by polynomial separation `h⁻³` is polynomial in `1 + |γ| + κ`, and Jensen's
  formula counts the zeros, as in `line_summable_sqrt_weightedEnergy`.

`spectralStripGeometricKernel_bddAbove_of_rankOne_rows`, which turns summable rank-one rows into
the trace-norm bound, is here rather than in `Sec4b_Isolated`, which uses it too.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set UniformSpace
open scoped NNReal ENNReal NumberField.AdeleRing TensorProduct Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## B1, real part: admissible profiles and their energy -/

section ProfilesReal

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the frequency-side profiles at width zero and order
four). A function `ψ` on the frequency line is admissible when it is `C²` and `ψ, ψ', ψ''` are
integrable and square integrable: the hypotheses of `weighted_plancherel_two`, under which the
vector with angular profile `ψ` lies in the Sobolev space of order four on the line and its
squared norm is the local energy `lineFourEnergy ψ`, up to a constant.
Reconstruction: The paper does not use this class; it is the setting of the hole-filling
argument for #7406. -/
def LineFourAdmissible (ψ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 ψ ∧ (∀ l ≤ 2, Integrable (iteratedDeriv l ψ)) ∧ ∀ l ≤ 2, MemLp (iteratedDeriv l ψ) 2

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the local form of the norm at order four). The energy
density `|ψ|² + 2 |ψ'|² + |ψ''|²` of a profile on the frequency line.
Reconstruction: The paper does not use it; `weighted_plancherel_two` identifies its integral with
the weighted norm `∫ |U|² (1 + τ²)²` of the inverse transform, up to `2π`. -/
def lineFourDensity (ψ : ℝ → ℂ) (ξ : ℝ) : ℝ :=
  ‖ψ ξ‖ ^ 2 + 2 * ‖deriv ψ ξ‖ ^ 2 + ‖iteratedDeriv 2 ψ ξ‖ ^ 2

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the local form of the norm at order four). The energy
`∫ |ψ|² + 2 |ψ'|² + |ψ''|²` of a profile on the frequency line.
Reconstruction: The paper does not use it; see `lineFourDensity`. -/
def lineFourEnergy (ψ : ℝ → ℂ) : ℝ := ∫ ξ, lineFourDensity ψ ξ

private theorem lineFourDensity_nonneg (ψ : ℝ → ℂ) (ξ : ℝ) : 0 ≤ lineFourDensity ψ ξ := by
  unfold lineFourDensity; positivity

/-- From explicit first and second derivatives with the integrability conditions to
admissibility. -/
private theorem lineFour_admissible_of_hasDerivAt {ψ ψ₁ ψ₂ : ℝ → ℂ}
    (h1 : ∀ x, HasDerivAt ψ (ψ₁ x) x) (h2 : ∀ x, HasDerivAt ψ₁ (ψ₂ x) x) (hc : Continuous ψ₂)
    (hi0 : Integrable ψ) (hi1 : Integrable ψ₁) (hi2 : Integrable ψ₂)
    (hm0 : MemLp ψ 2) (hm1 : MemLp ψ₁ 2) (hm2 : MemLp ψ₂ 2) :
    LineFourAdmissible ψ ∧ deriv ψ = ψ₁ ∧ iteratedDeriv 2 ψ = ψ₂ := by
  have hd1 : deriv ψ = ψ₁ := funext fun x ↦ (h1 x).deriv
  have hd1' : deriv ψ₁ = ψ₂ := funext fun x ↦ (h2 x).deriv
  have hd2 : iteratedDeriv 2 ψ = ψ₂ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd1']
  have hC : ContDiff ℝ 2 ψ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (h1 x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [hd1, contDiff_one_iff_deriv, hd1']
    exact ⟨fun x ↦ (h2 x).differentiableAt, hc⟩
  refine ⟨⟨hC, fun l hl ↦ ?_, fun l hl ↦ ?_⟩, hd1, hd2⟩
  · interval_cases l
    · simpa using hi0
    · simpa [iteratedDeriv_one, hd1] using hi1
    · simpa [hd2] using hi2
  · interval_cases l
    · simpa using hm0
    · simpa [iteratedDeriv_one, hd1] using hm1
    · simpa [hd2] using hm2

/-- The continuity and derivative facts of a `C²` function. -/
private theorem lineFour_contDiff_two_facts {ψ : ℝ → ℂ} (h : ContDiff ℝ 2 ψ) :
    Continuous ψ ∧ Continuous (deriv ψ) ∧ Continuous (iteratedDeriv 2 ψ) ∧
      (∀ x, HasDerivAt ψ (deriv ψ x) x) ∧ ∀ x, HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ x) x := by
  have h0 := h.continuous_iteratedDeriv 0 (by norm_num)
  have h1 := h.continuous_iteratedDeriv 1 (by norm_num)
  have h2 := h.continuous_iteratedDeriv 2 le_rfl
  have hd0 : Differentiable ℝ ψ := h.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv ψ) := by
    have := h.differentiable_iteratedDeriv 1 (by norm_num)
    simpa [iteratedDeriv_one] using this
  refine ⟨by simpa using h0, by simpa [iteratedDeriv_one] using h1, h2,
    fun x ↦ (hd0 x).hasDerivAt, fun x ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd1 x).hasDerivAt

/-- A bounded continuous factor keeps integrability and square integrability. -/
private theorem lineFour_bdd_mul {f g : ℝ → ℂ} {c : ℝ} (hf : Continuous f)
    (hfb : ∀ x, ‖f x‖ ≤ c) (hgi : Integrable g) (hgm : MemLp g 2) :
    Integrable (fun x ↦ f x * g x) ∧ MemLp (fun x ↦ f x * g x) 2 := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hfb 0)
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * g x) :=
    hf.aestronglyMeasurable.mul hgi.aestronglyMeasurable
  refine ⟨(hgi.norm.const_mul c).mono' hmeas (ae_of_all _ fun x ↦ ?_),
    (hgm.const_mul (c : ℂ)).of_le hmeas (ae_of_all _ fun x ↦ ?_)⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hfb x) (norm_nonneg _)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hfb x) (norm_nonneg _)

private theorem lineFour_admissible_parts {ψ : ℝ → ℂ} (h : LineFourAdmissible ψ) :
    Integrable ψ ∧ Integrable (deriv ψ) ∧ Integrable (iteratedDeriv 2 ψ) ∧
      MemLp ψ 2 ∧ MemLp (deriv ψ) 2 ∧ MemLp (iteratedDeriv 2 ψ) 2 := by
  have a0 : Integrable ψ := by simpa using h.2.1 0 (by norm_num)
  have a1 : Integrable (deriv ψ) := by simpa [iteratedDeriv_one] using h.2.1 1 (by norm_num)
  have b0 : MemLp ψ 2 := by simpa using h.2.2 0 (by norm_num)
  have b1 : MemLp (deriv ψ) 2 := by simpa [iteratedDeriv_one] using h.2.2 1 (by norm_num)
  exact ⟨a0, a1, h.2.1 2 le_rfl, b0, b1, h.2.2 2 le_rfl⟩

/-- The energy density of an admissible profile is integrable, and its integral is the sum of the
three integrals of `weighted_plancherel_two`. -/
private theorem lineFourDensity_integrable {ψ : ℝ → ℂ} (h : LineFourAdmissible ψ) :
    Integrable (lineFourDensity ψ) ∧
      lineFourEnergy ψ = (∫ ξ, ‖ψ ξ‖ ^ 2) + 2 * (∫ ξ, ‖deriv ψ ξ‖ ^ 2) +
        ∫ ξ, ‖iteratedDeriv 2 ψ ξ‖ ^ 2 := by
  obtain ⟨-, -, -, m0, m1, m2⟩ := lineFour_admissible_parts h
  have i0 := m0.integrable_norm_pow two_ne_zero
  have i1 := (m1.integrable_norm_pow two_ne_zero).const_mul 2
  have i2 := m2.integrable_norm_pow two_ne_zero
  have hA : Integrable (fun ξ ↦ ‖ψ ξ‖ ^ 2 + 2 * ‖deriv ψ ξ‖ ^ 2) := i0.add i1
  refine ⟨hA.add i2, ?_⟩
  unfold lineFourEnergy lineFourDensity
  rw [integral_add hA i2, integral_add i0 i1, integral_const_mul]

/-- The energy of an admissible profile is nonnegative. -/
private theorem lineFourEnergy_nonneg (ψ : ℝ → ℂ) : 0 ≤ lineFourEnergy ψ :=
  integral_nonneg (lineFourDensity_nonneg ψ)

/-- `‖a + b‖² ≤ 2 (‖a‖² + ‖b‖²)`. -/
private theorem lineFour_norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_add_le a b
  nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]

/-- `‖a + b + c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)`. -/
private theorem lineFour_norm_add3_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith [norm_add_le (a + b) c, norm_add_le a b]
  nlinarith [norm_nonneg (a + b + c), norm_nonneg a, norm_nonneg b, norm_nonneg c,
    sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- The pointwise Leibniz bound for the energy density of a product. -/
private theorem lineFour_density_mul_le (m0 m1 m2 p0 p1 p2 : ℂ) :
    ‖m0 * p0‖ ^ 2 + 2 * ‖m1 * p0 + m0 * p1‖ ^ 2 + ‖m2 * p0 + 2 * (m1 * p1) + m0 * p2‖ ^ 2 ≤
      8 * (‖m0‖ ^ 2 + ‖m1‖ ^ 2 + ‖m2‖ ^ 2) * (‖p0‖ ^ 2 + 2 * ‖p1‖ ^ 2 + ‖p2‖ ^ 2) := by
  have e1 := lineFour_norm_add_sq_le (m1 * p0) (m0 * p1)
  have e2 := lineFour_norm_add3_sq_le (m2 * p0) (2 * (m1 * p1)) (m0 * p2)
  simp only [norm_mul, mul_pow, Complex.norm_ofNat] at e1 e2 ⊢
  set a := ‖m0‖ ^ 2
  set b := ‖m1‖ ^ 2
  set c := ‖m2‖ ^ 2
  set x := ‖p0‖ ^ 2
  set y := ‖p1‖ ^ 2
  set z := ‖p2‖ ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have hz : 0 ≤ z := by positivity
  nlinarith [mul_nonneg ha hx, mul_nonneg ha hy, mul_nonneg ha hz, mul_nonneg hb hx,
    mul_nonneg hb hy, mul_nonneg hb hz, mul_nonneg hc hx, mul_nonneg hc hy, mul_nonneg hc hz]

/-- Multiplying an admissible profile by a `C²` function with bounded derivatives keeps it
admissible, and the energy density of the product is at most `8 (|m|² + |m'|² + |m''|²)` times
that of the profile. -/
private theorem lineFour_admissible_mul {m ψ : ℝ → ℂ} (hm : ContDiff ℝ 2 m) {B : ℝ}
    (hB : ∀ x, ‖m x‖ ≤ B ∧ ‖deriv m x‖ ≤ B ∧ ‖iteratedDeriv 2 m x‖ ≤ B)
    (hψ : LineFourAdmissible ψ) :
    LineFourAdmissible (fun x ↦ m x * ψ x) ∧ ∀ x, lineFourDensity (fun x ↦ m x * ψ x) x ≤
      8 * (‖m x‖ ^ 2 + ‖deriv m x‖ ^ 2 + ‖iteratedDeriv 2 m x‖ ^ 2) * lineFourDensity ψ x := by
  obtain ⟨mc0, mc1, mc2, md0, md1⟩ := lineFour_contDiff_two_facts hm
  obtain ⟨pc0, pc1, pc2, pd0, pd1⟩ := lineFour_contDiff_two_facts hψ.1
  obtain ⟨i0, i1, i2, l0, l1, l2⟩ := lineFour_admissible_parts hψ
  set ψ₁ : ℝ → ℂ := fun x ↦ deriv m x * ψ x + m x * deriv ψ x with hψ₁
  set ψ₂ : ℝ → ℂ := fun x ↦
    iteratedDeriv 2 m x * ψ x + 2 * (deriv m x * deriv ψ x) + m x * iteratedDeriv 2 ψ x with hψ₂
  have h1 (x : ℝ) : HasDerivAt (fun x ↦ m x * ψ x) (ψ₁ x) x := (md0 x).mul (pd0 x)
  have h2 (x : ℝ) : HasDerivAt ψ₁ (ψ₂ x) x := by
    have := ((md1 x).mul (pd0 x)).add ((md0 x).mul (pd1 x))
    convert this using 1
    simp only [hψ₂]
    ring
  have hB0 (x : ℝ) := (hB x).1
  have hB1 (x : ℝ) := (hB x).2.1
  have hB2 (x : ℝ) := (hB x).2.2
  obtain ⟨a00, b00⟩ := lineFour_bdd_mul mc0 hB0 i0 l0
  obtain ⟨a10, b10⟩ := lineFour_bdd_mul mc1 hB1 i0 l0
  obtain ⟨a01, b01⟩ := lineFour_bdd_mul mc0 hB0 i1 l1
  obtain ⟨a20, b20⟩ := lineFour_bdd_mul mc2 hB2 i0 l0
  obtain ⟨a11, b11⟩ := lineFour_bdd_mul mc1 hB1 i1 l1
  obtain ⟨a02, b02⟩ := lineFour_bdd_mul mc0 hB0 i2 l2
  obtain ⟨hadm, hd1, hd2⟩ := lineFour_admissible_of_hasDerivAt h1 h2
    (((mc2.mul pc0).add (continuous_const.mul (mc1.mul pc1))).add (mc0.mul pc2)) a00
    (a10.add a01) ((a20.add (a11.const_mul 2)).add a02) b00 (b10.add b01)
    ((b20.add (b11.const_mul 2)).add b02)
  refine ⟨hadm, fun x ↦ ?_⟩
  unfold lineFourDensity
  rw [hd1, hd2]
  exact lineFour_density_mul_le _ _ _ _ _ _

/-- A `C²` function that vanishes off `[-1/2, 1/2]` has its first two derivatives vanishing there
too. -/
private theorem lineFour_vanish_derivs {g : ℝ → ℂ} (hz : ∀ x, 1 / 2 < |x| → g x = 0) {x : ℝ}
    (hx : 1 / 2 < |x|) : g x = 0 ∧ deriv g x = 0 ∧ iteratedDeriv 2 g x = 0 := by
  have hev : g =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have hopen : IsOpen {y : ℝ | 1 / 2 < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hx] with y hy using hz y hy
  refine ⟨hz x hx, by rw [hev.deriv_eq]; simp, ?_⟩
  rw [hev.iteratedDeriv_eq 2]
  simp

/-- The scaled bump `ξ ↦ A g(h⁻¹ (ξ - γ))` of a `C²` function `g` supported in `[-1/2, 1/2]`, with
`|A| ≤ 1` and `0 < h ≤ 1`: it is admissible, it vanishes with its derivative at distance more
than `h/2` from `γ`, and its energy is `O(h⁻³)`. -/
private theorem lineFour_scaled {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (hz : ∀ x, 1 / 2 < |x| → g x = 0) :
    ∃ D, 0 ≤ D ∧ ∀ (A : ℂ) (h γ : ℝ), ‖A‖ ≤ 1 → 0 < h → h ≤ 1 →
      LineFourAdmissible (fun ξ ↦ A * g (h⁻¹ * (ξ - γ))) ∧
      deriv (fun ξ ↦ A * g (h⁻¹ * (ξ - γ))) γ = A * ((h⁻¹ : ℝ) * deriv g 0) ∧
      (∀ ξ, h / 2 < |ξ - γ| → A * g (h⁻¹ * (ξ - γ)) = 0 ∧
        deriv (fun ξ ↦ A * g (h⁻¹ * (ξ - γ))) ξ = 0) ∧
      lineFourEnergy (fun ξ ↦ A * g (h⁻¹ * (ξ - γ))) ≤ D / h ^ 3 := by
  obtain ⟨gc0, gc1, gc2, gd0, gd1⟩ := lineFour_contDiff_two_facts hg
  have hdc : Continuous (lineFourDensity g) := by
    unfold lineFourDensity; fun_prop
  have hdsupp : HasCompactSupport (lineFourDensity g) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (1 / 2)) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
    obtain ⟨h0, h1, h2⟩ := lineFour_vanish_derivs hz hx
    simp [lineFourDensity, h0, h1, h2]
  obtain ⟨D₀, hD₀⟩ := hdc.bounded_above_of_compact_support hdsupp
  have hD₀0 : 0 ≤ D₀ := (norm_nonneg _).trans (hD₀ 0)
  refine ⟨2 * D₀, by positivity, fun A h γ hA hh hh1 ↦ ?_⟩
  have hhi : 0 < h⁻¹ := inv_pos.mpr hh
  set ψ : ℝ → ℂ := fun ξ ↦ A * g (h⁻¹ * (ξ - γ)) with hψ
  set ψ₁ : ℝ → ℂ := fun ξ ↦ A * ((h⁻¹ : ℝ) * deriv g (h⁻¹ * (ξ - γ))) with hψ₁
  set ψ₂ : ℝ → ℂ := fun ξ ↦ A * ((h⁻¹ : ℝ) ^ 2 * iteratedDeriv 2 g (h⁻¹ * (ξ - γ))) with hψ₂
  have hin (ξ : ℝ) : HasDerivAt (fun ξ : ℝ ↦ h⁻¹ * (ξ - γ)) h⁻¹ ξ := by
    simpa using ((hasDerivAt_id ξ).sub_const γ).const_mul h⁻¹
  have h1 (ξ : ℝ) : HasDerivAt ψ (ψ₁ ξ) ξ := by
    have := ((gd0 (h⁻¹ * (ξ - γ))).scomp ξ (hin ξ)).const_mul A
    have e : A * h⁻¹ • deriv g (h⁻¹ * (ξ - γ)) = ψ₁ ξ := by simp [hψ₁, Complex.real_smul]
    rw [e] at this
    exact this
  have h2 (ξ : ℝ) : HasDerivAt ψ₁ (ψ₂ ξ) ξ := by
    have := (((gd1 (h⁻¹ * (ξ - γ))).scomp ξ (hin ξ)).const_mul ((h⁻¹ : ℝ) : ℂ)).const_mul A
    have e : A * (((h⁻¹ : ℝ) : ℂ) * h⁻¹ • iteratedDeriv 2 g (h⁻¹ * (ξ - γ))) = ψ₂ ξ := by
      simp only [hψ₂, Complex.real_smul]
      push_cast
      ring
    rw [e] at this
    exact this
  have hout (ξ : ℝ) (hξ : h / 2 < |ξ - γ|) : 1 / 2 < |h⁻¹ * (ξ - γ)| := by
    rw [abs_mul, abs_of_pos hhi, lt_inv_mul_iff₀ hh]
    linarith
  have hsupp (f : ℝ → ℂ) (hf : ∀ ξ, h / 2 < |ξ - γ| → f ξ = 0) : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall γ (h / 2)) fun ξ hξ ↦ hf ξ ?_
    rwa [Metric.mem_closedBall, Real.dist_eq, not_le] at hξ
  have hz0 (ξ : ℝ) (hξ : h / 2 < |ξ - γ|) : ψ ξ = 0 := by
    simp [hψ, (lineFour_vanish_derivs hz (hout ξ hξ)).1]
  have hz1 (ξ : ℝ) (hξ : h / 2 < |ξ - γ|) : ψ₁ ξ = 0 := by
    simp [hψ₁, (lineFour_vanish_derivs hz (hout ξ hξ)).2.1]
  have hz2 (ξ : ℝ) (hξ : h / 2 < |ξ - γ|) : ψ₂ ξ = 0 := by
    simp [hψ₂, (lineFour_vanish_derivs hz (hout ξ hξ)).2.2]
  have hc0 : Continuous ψ := by simp only [hψ]; fun_prop
  have hc1 : Continuous ψ₁ := by simp only [hψ₁]; fun_prop
  have hc2 : Continuous ψ₂ := by simp only [hψ₂]; fun_prop
  have hs0 := hsupp ψ hz0
  have hs1 := hsupp ψ₁ hz1
  have hs2 := hsupp ψ₂ hz2
  obtain ⟨hadm, hd1, hd2⟩ := lineFour_admissible_of_hasDerivAt h1 h2 hc2
    (hc0.integrable_of_hasCompactSupport hs0) (hc1.integrable_of_hasCompactSupport hs1)
    (hc2.integrable_of_hasCompactSupport hs2) (hc0.memLp_of_hasCompactSupport hs0)
    (hc1.memLp_of_hasCompactSupport hs1) (hc2.memLp_of_hasCompactSupport hs2)
  refine ⟨hadm, ?_, fun ξ hξ ↦ ⟨hz0 ξ hξ, by rw [hd1]; exact hz1 ξ hξ⟩, ?_⟩
  · rw [hd1]; simp [hψ₁]
  -- The energy bound.
  have hpt (ξ : ℝ) : lineFourDensity ψ ξ ≤
      (Icc (γ - h) (γ + h)).indicator (fun _ ↦ (h⁻¹) ^ 4 * D₀) ξ := by
    by_cases hξ : h / 2 < |ξ - γ|
    · have : lineFourDensity ψ ξ = 0 := by
        simp only [lineFourDensity, hd1, hd2, hz0 ξ hξ, hz1 ξ hξ, hz2 ξ hξ]; simp
      rw [this]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) ξ
    · push Not at hξ
      have hmem : ξ ∈ Icc (γ - h) (γ + h) := by
        rw [mem_Icc]; constructor <;> linarith [abs_le.mp (hξ.trans (by linarith : h / 2 ≤ h))]
      rw [Set.indicator_of_mem hmem]
      have hgx := hD₀ (h⁻¹ * (ξ - γ))
      rw [Real.norm_of_nonneg (lineFourDensity_nonneg _ _)] at hgx
      have hA2 : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
      have hi1 : 1 ≤ h⁻¹ := one_le_inv_iff₀.mpr ⟨hh, hh1⟩
      set x := h⁻¹ * (ξ - γ)
      have e0 : ‖ψ ξ‖ ^ 2 = ‖A‖ ^ 2 * ‖g x‖ ^ 2 := by
        simp only [hψ, norm_mul, mul_pow, x]
      have e1 : ‖deriv ψ ξ‖ ^ 2 = ‖A‖ ^ 2 * (h⁻¹ ^ 2 * ‖deriv g x‖ ^ 2) := by
        rw [hd1]
        simp only [hψ₁, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hhi.le, x]
      have e2 : ‖iteratedDeriv 2 ψ ξ‖ ^ 2 = ‖A‖ ^ 2 * (h⁻¹ ^ 4 * ‖iteratedDeriv 2 g x‖ ^ 2) := by
        rw [hd2]
        simp only [hψ₂, norm_mul, norm_pow, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg hhi.le, x]
        ring
      have hlg : lineFourDensity g x ≤ D₀ := hgx
      unfold lineFourDensity at hlg ⊢
      rw [e0, e1, e2]
      have p2 : h⁻¹ ^ 2 ≤ h⁻¹ ^ 4 := pow_le_pow_right₀ hi1 (by norm_num)
      have p0 : 1 ≤ h⁻¹ ^ 4 := one_le_pow₀ hi1
      have q0 : 0 ≤ ‖g x‖ ^ 2 := by positivity
      have q1 : 0 ≤ ‖deriv g x‖ ^ 2 := by positivity
      have q2 : 0 ≤ ‖iteratedDeriv 2 g x‖ ^ 2 := by positivity
      have hA0 : 0 ≤ ‖A‖ ^ 2 := by positivity
      have t0 : ‖A‖ ^ 2 * ‖g x‖ ^ 2 ≤ h⁻¹ ^ 4 * ‖g x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hA2.trans p0) q0
      have t1 : ‖A‖ ^ 2 * (h⁻¹ ^ 2 * ‖deriv g x‖ ^ 2) ≤ h⁻¹ ^ 4 * ‖deriv g x‖ ^ 2 := by
        calc ‖A‖ ^ 2 * (h⁻¹ ^ 2 * ‖deriv g x‖ ^ 2) ≤ 1 * (h⁻¹ ^ 4 * ‖deriv g x‖ ^ 2) :=
              mul_le_mul hA2 (mul_le_mul_of_nonneg_right p2 q1) (by positivity) zero_le_one
          _ = _ := one_mul _
      have t2 : ‖A‖ ^ 2 * (h⁻¹ ^ 4 * ‖iteratedDeriv 2 g x‖ ^ 2) ≤
          h⁻¹ ^ 4 * ‖iteratedDeriv 2 g x‖ ^ 2 :=
        mul_le_of_le_one_left (by positivity) hA2
      have t3 : h⁻¹ ^ 4 * (‖g x‖ ^ 2 + 2 * ‖deriv g x‖ ^ 2 + ‖iteratedDeriv 2 g x‖ ^ 2) ≤
          h⁻¹ ^ 4 * D₀ := mul_le_mul_of_nonneg_left hlg (by positivity)
      nlinarith
  have hint : Integrable ((Icc (γ - h) (γ + h)).indicator (fun _ ↦ (h⁻¹) ^ 4 * D₀)) :=
    (integrableOn_const (by simp [Real.volume_Icc]) ).integrable_indicator measurableSet_Icc
  calc lineFourEnergy ψ ≤ ∫ ξ, (Icc (γ - h) (γ + h)).indicator (fun _ ↦ (h⁻¹) ^ 4 * D₀) ξ :=
        integral_mono (lineFourDensity_integrable hadm).1 hint hpt
    _ = 2 * h * ((h⁻¹) ^ 4 * D₀) := by
        rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring
    _ = 2 * D₀ / h ^ 3 := by
        field_simp

end ProfilesReal

/-! ## B1, adelic part: profile vectors and the bump competitor -/

section ProfilesAdelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the log-line profiles at width zero). The log-line profile
`c⁻¹ · angularInvFourier ψ` whose angular Fourier transform `∫ U τ e^{itτ} dτ` is `c⁻¹ ψ`, with
`c = lineTwoScalar F`, so that the vector `conj η · (U ∘ L)` pairs with the jet of `η` at `t` to
`ψ t` (`lineFour_profile_jet_zero`).
Reconstruction: The paper does not use it; it is the profile of the competitors of
`Sec4b_LineMid` (`lineMid_lift`), at order four. -/
def lineFourLogProfile (F : Type*) [Field F] [NumberField F] (ψ : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * angularInvFourier ψ τ

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the vectors of one angular type at width zero, order
four). A vector `v` of the Sobolev space has profile `ψ` for the character `η` when it is
`conj η · (lineFourLogProfile F ψ ∘ L)` almost everywhere: its pairing with the jet of `η` at `t` is
`ψ t`, and its squared norm is `(2π c)⁻¹ lineFourEnergy ψ` (`lineFour_profile_norm_sq`).
Reconstruction: The paper does not use it; see `lineFourLogProfile`. -/
def LineFourHasProfile (η : PontryaginDual C𝔽) (v : W₄) (ψ : ℝ → ℂ) : Prop :=
  (v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * lineFourLogProfile F ψ (L y)

/-- The facts of `weighted_plancherel_two` for an admissible profile, in terms of
`lineFourEnergy`. -/
private theorem lineFour_plancherel {ψ : ℝ → ℂ} (hψ : LineFourAdmissible ψ) :
    Measurable (angularInvFourier ψ) ∧ Integrable (angularInvFourier ψ) ∧
    (∀ t : ℝ, ∫ τ, angularInvFourier ψ τ * Complex.exp (↑(t * τ) * Complex.I) = ψ t) ∧
    Integrable (fun τ : ℝ ↦ ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ 2) ∧
    ∫ τ, ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 = (2 * Real.pi)⁻¹ * lineFourEnergy ψ := by
  obtain ⟨hUi, hUinv, hUwi, hUw⟩ := weighted_plancherel_two hψ.1 hψ.2.1 hψ.2.2
  refine ⟨measurable_angularInvFourier (lineFour_contDiff_two_facts hψ.1).1.measurable, hUi,
    hUinv, hUwi, ?_⟩
  rw [hUw, (lineFourDensity_integrable hψ).2]

/-- The profile of an admissible function is measurable, and its weighted square is
integrable. -/
private theorem lineFour_profile_facts {ψ : ℝ → ℂ} (hψ : LineFourAdmissible ψ) :
    Measurable (lineFourLogProfile F ψ) ∧
    Integrable (fun τ ↦ ‖lineFourLogProfile F ψ τ‖ ^ 2 * intervalSobolevDensity (-0) 0 4 τ) ∧
    ∫ τ, ‖lineFourLogProfile F ψ τ‖ ^ 2 * intervalSobolevDensity (-0) 0 4 τ =
      ((lineTwoScalar F : ℝ)⁻¹) ^ 2 * ((2 * Real.pi)⁻¹ * lineFourEnergy ψ) := by
  obtain ⟨hm, -, -, hwi, hw⟩ := lineFour_plancherel hψ
  have hpt (τ : ℝ) : ‖lineFourLogProfile F ψ τ‖ ^ 2 * intervalSobolevDensity (-0) 0 4 τ =
      ((lineTwoScalar F : ℝ)⁻¹) ^ 2 * (‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ 2) := by
    rw [stripSpacing_line_density_four, lineFourLogProfile, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr lineTwoScalar_pos.le)]
    ring
  refine ⟨measurable_const.mul hm, ?_, ?_⟩
  · simp_rw [hpt]
    exact hwi.const_mul _
  · simp_rw [hpt]
    rw [integral_const_mul, hw]

/-- Every admissible function is the profile of a vector, for every character. -/
private theorem lineFour_exists_profile (η : PontryaginDual C𝔽) {ψ : ℝ → ℂ}
    (hψ : LineFourAdmissible ψ) : ∃ v : W₄, LineFourHasProfile η v ψ := by
  obtain ⟨hm, hi, -⟩ := lineFour_profile_facts (F := F) hψ
  exact ⟨stripVec (α := 0) η (lineFourLogProfile F ψ) hm hi, stripVec_ae η _ hm hi⟩

/-- The squared norm of a vector with an admissible profile is `(2π c)⁻¹` times its energy. -/
private theorem lineFour_profile_norm_sq {η : PontryaginDual C𝔽} {v : W₄} {ψ : ℝ → ℂ}
    (hψ : LineFourAdmissible ψ) (hv : LineFourHasProfile η v ψ) :
    ‖v‖ ^ 2 = (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ * lineFourEnergy ψ := by
  obtain ⟨hm, -, hI⟩ := lineFour_profile_facts (F := F) hψ
  rw [stripSpacing_norm_sq v (fun y ↦ star (η y : ℂ)) (fun y ↦ by simp) _ hm hv, hI]
  have hc : (lineTwoScalar F : ℝ) ≠ 0 := lineTwoScalar_pos.ne'
  field_simp

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line). The jet of order `m` of the
character `η` at the point `0 + it` of the line is `η · e^{itL} · L^m`, where `L` is the log norm.
Reconstruction: The paper does not state this; it unfolds `spectralZeroJet` at offset zero, as
`lineTwo_jet_eq` does at order zero. -/
theorem lineFour_spectralZeroJet_eq (η : PontryaginDual C𝔽) (t : ℝ) (m : ℕ) (g : C𝔽) :
    spectralZeroJet η 0 t m g =
      (η g : ℂ) * Complex.exp (↑(t * L g) * Complex.I) * (L g : ℂ) ^ m := by
  rw [← lineTwo_jet_eq]
  simp [spectralZeroJet]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line, at every order). Pairing a profile
vector `conj η · (U ∘ L)` with the jet of order `m` of `η` at `t` gives
`c ∫ U τ e^{itτ} τ^m dτ`, with `c = lineTwoScalar F`. The vector is any function on the idele
class group, so this holds in the Sobolev space of every order.
Reconstruction: The paper does not state this; it is the change of variables along the log norm
(`lineTwo_integral_comp_log`). -/
theorem lineFour_jet_pairing (η : PontryaginDual C𝔽) (t : ℝ) (m : ℕ) (v : C𝔽 → ℂ)
    (U : ℝ → ℂ) (hU : Measurable U) (hv : v =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * U (L y)) :
    ∫ y, v y * spectralZeroJet η 0 t m y ∂μ𝔽 =
      (lineTwoScalar F : ℂ) * ∫ τ, U τ * Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m := by
  have hone (y : C𝔽) : star (η y : ℂ) * (η y : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]
  calc
    _ = ∫ y, U (L y) * Complex.exp (↑(t * L y) * Complex.I) * (L y : ℂ) ^ m ∂μ𝔽 := by
      refine integral_congr_ae (hv.mono fun y hy ↦ ?_)
      dsimp only at hy ⊢
      rw [hy, lineFour_spectralZeroJet_eq]
      linear_combination (U (L y) * Complex.exp (↑(t * L y) * Complex.I) * (L y : ℂ) ^ m) * hone y
    _ = _ := by
      rw [lineTwo_integral_comp_log (fun τ ↦ U τ * Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m)
        (by fun_prop), Complex.real_smul]

/-- The pairing of a vector with profile `ψ` with the jet of order zero of its character at `t`
is `ψ t`. -/
private theorem lineFour_profile_jet_zero {η : PontryaginDual C𝔽} {v : W₄} {ψ : ℝ → ℂ}
    (hψ : LineFourAdmissible ψ) (hv : LineFourHasProfile η v ψ) (t : ℝ) :
    ∫ y, v y * spectralZeroJet η 0 t 0 y ∂μ𝔽 = ψ t := by
  obtain ⟨hm, -, hinv, -⟩ := lineFour_plancherel hψ
  have hU : Measurable (lineFourLogProfile F ψ) := measurable_const.mul hm
  rw [lineFour_jet_pairing η t 0 v _ hU hv]
  unfold lineFourLogProfile
  simp only [pow_zero, mul_one]
  simp_rw [mul_assoc]
  rw [integral_const_mul, hinv t, ← mul_assoc]
  have hc : (lineTwoScalar F : ℂ) ≠ 0 := by exact_mod_cast lineTwoScalar_pos.ne'
  push_cast
  field_simp

/-- `|τ| a ≤ ½ (a² (1 + τ²)² + (1 + τ²)⁻¹)`. -/
private theorem lineFour_abs_mul_le (a τ : ℝ) :
    |τ| * a ≤ 2⁻¹ * (a ^ 2 * (1 + τ ^ 2) ^ 2 + (1 + τ ^ 2)⁻¹) := by
  set p := 1 + τ ^ 2 with hpdef
  have hp : 0 < p := by positivity
  have hb2 : |τ| ^ 2 = τ ^ 2 := sq_abs τ
  have key : 0 ≤ (a * p - |τ| / p) ^ 2 := sq_nonneg _
  have e : (a * p - |τ| / p) ^ 2 = a ^ 2 * p ^ 2 - 2 * (|τ| * a) + |τ| ^ 2 / p ^ 2 := by
    field_simp
    ring
  rw [hb2] at e
  have h2 : τ ^ 2 / p ^ 2 ≤ p⁻¹ := by
    calc τ ^ 2 / p ^ 2 ≤ p / p ^ 2 := by gcongr; linarith
      _ = p⁻¹ := by field_simp
  nlinarith

/-- The pairing of a vector with profile `ψ` with the jet of order one of its character at `t` is
`-i ψ' t`. -/
private theorem lineFour_profile_jet_one {η : PontryaginDual C𝔽} {v : W₄} {ψ : ℝ → ℂ}
    (hψ : LineFourAdmissible ψ) (hv : LineFourHasProfile η v ψ) (t : ℝ) :
    ∫ y, v y * spectralZeroJet η 0 t 1 y ∂μ𝔽 = -Complex.I * deriv ψ t := by
  obtain ⟨hm, hUi, -, hwi, -⟩ := lineFour_plancherel hψ
  obtain ⟨c0, c1, -, d0, -⟩ := lineFour_contDiff_two_facts hψ.1
  obtain ⟨i0, i1, -⟩ := lineFour_admissible_parts hψ
  have hdiff : Differentiable ℝ ψ := fun x ↦ (d0 x).differentiableAt
  have hU' (τ : ℝ) : angularInvFourier (deriv ψ) τ = ((τ : ℂ) * Complex.I) * angularInvFourier ψ τ :=
    angularInvFourier_deriv hdiff i0 i1 τ
  have hU'i : Integrable (angularInvFourier (deriv ψ)) := by
    have hb : Integrable (fun τ : ℝ ↦ 2⁻¹ * (‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 +
        (1 + τ ^ 2)⁻¹)) := (hwi.add integrable_inv_one_add_sq).const_mul _
    refine hb.mono' (measurable_angularInvFourier c1.measurable).aestronglyMeasurable
      (ae_of_all _ fun τ ↦ ?_)
    rw [hU', norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact lineFour_abs_mul_le _ τ
  have hinv' := integral_angularInvFourier_mul_cexp i1 c1 hU'i t
  have hU : Measurable (lineFourLogProfile F ψ) := measurable_const.mul hm
  rw [lineFour_jet_pairing η t 1 v _ hU hv, ← hinv']
  unfold lineFourLogProfile
  simp only [pow_one, hU']
  have e : ∀ τ : ℝ, (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * angularInvFourier ψ τ *
      Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) =
      (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
        ((τ : ℂ) * Complex.I * angularInvFourier ψ τ * Complex.exp (↑(t * τ) * Complex.I)) := by
    intro τ
    have : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    linear_combination (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * angularInvFourier ψ τ *
      Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) * (-this)
  simp_rw [e]
  rw [integral_const_mul, ← mul_assoc, ← mul_assoc]
  have hc : (lineTwoScalar F : ℂ) ≠ 0 := by exact_mod_cast lineTwoScalar_pos.ne'
  push_cast
  field_simp
  rw [neg_inj]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  ring_nf

/-- A vector with a profile for `η` pairs to zero with every jet of a character `θ` that differs
from `η` at a norm-one class. -/
private theorem lineFour_profile_jet_other {η θ : PontryaginDual C𝔽} {v : W₄} {ψ : ℝ → ℂ}
    (hv : LineFourHasProfile η v ψ) (k : (ideleClassNorm F).ker)
    (hk : (η k.val : ℂ) ≠ (θ k.val : ℂ)) (t : ℝ) (m : ℕ) :
    ∫ y, v y * spectralZeroJet θ 0 t m y ∂μ𝔽 = 0 := by
  calc ∫ y, v y * spectralZeroJet θ 0 t m y ∂μ𝔽 =
        ∫ y, star (η y : ℂ) * (fun τ ↦ lineFourLogProfile F ψ τ *
          Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m) (L y) * (θ y : ℂ) ∂μ𝔽 := by
        refine integral_congr_ae (hv.mono fun y hy ↦ ?_)
        dsimp only at hy ⊢
        rw [hy, lineFour_spectralZeroJet_eq]
        ring
    _ = 0 := lineTwo_integral_orthogonal k hk (fun τ ↦ lineFourLogProfile F ψ τ *
          Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m)

/-- Profiles are linear: the difference of two profile vectors has the difference of the
profiles. -/
private theorem lineFour_profile_sub {η : PontryaginDual C𝔽} {v w : W₄} {ψ φ : ℝ → ℂ}
    (hψ : LineFourAdmissible ψ) (hφ : LineFourAdmissible φ)
    (hv : LineFourHasProfile η v ψ) (hw : LineFourHasProfile η w φ) :
    LineFourHasProfile η (v - w) (fun ξ ↦ ψ ξ - φ ξ) := by
  have hac := lineTwo_ac (F := F) 0 4
  have hi0 : Integrable ψ := (lineFour_admissible_parts hψ).1
  have hi1 : Integrable φ := (lineFour_admissible_parts hφ).1
  have hlin (τ : ℝ) : lineFourLogProfile F (fun ξ ↦ ψ ξ - φ ξ) τ =
      lineFourLogProfile F ψ τ - lineFourLogProfile F φ τ := by
    have hb (f : ℝ → ℂ) (hf : Integrable f) :
        Integrable (fun ξ ↦ f ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)) :=
      hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun ξ ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    simp only [lineFourLogProfile, angularInvFourier, sub_mul]
    rw [integral_sub (hb ψ hi0) (hb φ hi1)]
    ring
  filter_upwards [hac.ae_le (Lp.coeFn_sub v w), hv, hw] with y h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, hlin]
  ring

/-- Profiles are linear: a scalar multiple. -/
private theorem lineFour_profile_smul {η : PontryaginDual C𝔽} {v : W₄} {ψ : ℝ → ℂ}
    (hv : LineFourHasProfile η v ψ) (a : ℂ) :
    LineFourHasProfile η (a • v) (fun ξ ↦ a * ψ ξ) := by
  have hac := lineTwo_ac (F := F) 0 4
  have hlin (τ : ℝ) : lineFourLogProfile F (fun ξ ↦ a * ψ ξ) τ = a * lineFourLogProfile F ψ τ := by
    simp only [lineFourLogProfile, angularInvFourier]
    simp_rw [mul_assoc a]
    rw [integral_const_mul]
    ring
  filter_upwards [hac.ae_le (Lp.coeFn_smul a v), hv] with y h1 h2
  rw [h1, Pi.smul_apply, h2, hlin, smul_eq_mul]
  ring

/-- Profiles are linear: a sum. -/
private theorem lineFour_profile_add {η : PontryaginDual C𝔽} {v w : W₄} {ψ φ : ℝ → ℂ}
    (hψ : Integrable ψ) (hφ : Integrable φ)
    (hv : LineFourHasProfile η v ψ) (hw : LineFourHasProfile η w φ) :
    LineFourHasProfile η (v + w) (fun ξ ↦ ψ ξ + φ ξ) := by
  have hac := lineTwo_ac (F := F) 0 4
  have hlin (τ : ℝ) : lineFourLogProfile F (fun ξ ↦ ψ ξ + φ ξ) τ =
      lineFourLogProfile F ψ τ + lineFourLogProfile F φ τ := by
    have hb (f : ℝ → ℂ) (hf : Integrable f) :
        Integrable (fun ξ ↦ f ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)) :=
      hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun ξ ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    simp only [lineFourLogProfile, angularInvFourier, add_mul]
    rw [integral_add (hb ψ hψ) (hb φ hφ)]
    ring
  filter_upwards [hac.ae_le (Lp.coeFn_add v w), hv, hw] with y h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, hlin]
  ring

end ProfilesAdelic

/-! ## B1: the bump competitor -/

section Competitor

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets retained at width zero and order four). Every
index of `SpectralStripJetIndex χ a 0 4` has offset zero and jet order at most one: on the line
`α = 0` a zero keeps at most `⌈(4 - 1)/2⌉ = 2` jets.
Reconstruction: The paper does not state this; it reads off `spectralStripMultiplicity` at the
boundary of the strip. -/
theorem lineFour_jetIndex_data {a : ℝ}
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a 0 4) : l.val.2.1 = 0 ∧ l.val.2.2.2 ≤ 1 := by
  obtain ⟨h1, -⟩ := l.mem_strip_order_pos (le_refl (0 : ℝ))
  have hb : l.val.2.1 = 0 := by
    rw [mem_Icc] at h1
    linarith [h1.1, h1.2]
  refine ⟨hb, ?_⟩
  have h := l.property
  rw [spectralStripMultiplicity_boundary (le_refl (0 : ℝ)) (Or.inr hb),
    spectralBoundaryMultiplicity] at h
  have hc : Nat.ceil (((4 : ℝ) - 1) / 2) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  rw [hc] at h
  omega

/-- The isometric lift of a class is no longer than any representative (a tool for the bump
competitors of #7406). -/
theorem lineFour_lift_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N : Submodule ℂ E) [N.HasOrthogonalProjection] (x : E ⧸ N) (v : E) (hv : N.mkQ v = x) :
    ‖(N.quotientEquivOrthogonal x).val‖ ≤ ‖v‖ := by
  rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, ← hv]
  exact Submodule.Quotient.norm_mk_le N v

open Classical in
/-- The coordinates of a vector with an admissible profile for `χ ω`: at a jet of type `ω` the
value or `-i` times the derivative of the profile at the ordinate, at a jet of another type zero. -/
private theorem lineFour_coord (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (l : SpectralStripJetIndex χ a 0 4) {ω : PontryaginDual (ideleClassNorm F).ker} {v : W₄}
    {ψ : ℝ → ℂ} (hψ : LineFourAdmissible ψ) (hv : LineFourHasProfile (χ ω) v ψ) :
    f l ((globalThetaSobolev F a hI hs).mkQ v) =
      if l.val.1 = ω then (if l.val.2.2.2 = 0 then ψ l.val.2.2.1
        else -Complex.I * deriv ψ l.val.2.2.1) else 0 := by
  obtain ⟨hl0, hl1⟩ := lineFour_jetIndex_data χ l
  rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hf l) v, hl0]
  split_ifs with hω hm
  · rw [hω, hm]
    exact lineFour_profile_jet_zero hψ hv _
  · rw [hω, show l.val.2.2.2 = 1 by omega]
    exact lineFour_profile_jet_one hψ hv _
  · obtain ⟨k, hk⟩ := lineMid_exists_ne χ hχ hω
    exact lineFour_profile_jet_other hv k (Ne.symm hk) _ _

/-- The smooth bump of the competitor: one on `[-1/4, 1/4]`, supported in `(-1/2, 1/2)` (the
bump of chunk B1 of #7406, at every order). -/
def lineFourBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The bump `lineFourBump`, as a complex function, is `C²`, vanishes off `[-1/2, 1/2]`, is one
at the origin and has derivative zero there. -/
theorem lineFourBump_facts :
    ContDiff ℝ 2 (fun x : ℝ ↦ ((lineFourBump x : ℝ) : ℂ)) ∧
    (∀ x : ℝ, 1 / 2 < |x| → ((lineFourBump x : ℝ) : ℂ) = 0) ∧
    ((lineFourBump 0 : ℝ) : ℂ) = 1 ∧ deriv (fun x : ℝ ↦ ((lineFourBump x : ℝ) : ℂ)) 0 = 0 := by
  have hev : (fun x : ℝ ↦ ((lineFourBump x : ℝ) : ℂ)) =ᶠ[𝓝 0] fun _ ↦ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [lineFourBump.one_of_mem_closedBall hx]
    simp
  refine ⟨Complex.ofRealCLM.contDiff.comp lineFourBump.contDiff, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [lineFourBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx.le)]
    simp
  · rw [lineFourBump.one_of_mem_closedBall (Metric.mem_closedBall_self lineFourBump.rIn_pos.le)]
    simp
  · rw [hev.deriv_eq]
    simp

open Classical in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B1 of the backward direction of #7406). At width
zero and order four, let `j` be a jet of type `ω` at the ordinate `γ`, and let `0 < h ≤ 1` be at
most the distance from `γ` to every other ordinate of a jet of type `ω`. Then the isometric lift
`S_a x_j` has squared norm at most `C / h³`, with `C` independent of `j` and `h`. The vector with
profile `ξ ↦ β((ξ - γ)/h)` (order zero) or `ξ ↦ i (ξ - γ) β((ξ - γ)/h)` (order one), for a fixed
bump `β`, has the coordinates of `x_j`, and its squared norm is `(2π c)⁻¹` times its energy,
which is `O(h⁻³)`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
bump competitor of the scope note for #7406 (chunk B1). -/
theorem lineFour_lift_norm_sq_le (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ 4) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 4 → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : SpectralStripJetIndex χ a 0 4) (h : ℝ), 0 < h → h ≤ 1 →
      (∀ l : SpectralStripJetIndex χ a 0 4, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        h ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ^ 2 ≤ C / h ^ 3 := by
  obtain ⟨hβc, hβz, hβ0, hβd⟩ := lineFourBump_facts
  set g₀ : ℝ → ℂ := fun x ↦ ((lineFourBump x : ℝ) : ℂ) with hg₀
  set g₁ : ℝ → ℂ := fun x ↦ Complex.I * (x : ℂ) * g₀ x with hg₁
  have hg₁c : ContDiff ℝ 2 g₁ :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hβc
  have hg₀0 : g₀ 0 = 1 := hβ0
  have hg₀d : deriv g₀ 0 = 0 := hβd
  have hg₁z (x : ℝ) (hx : 1 / 2 < |x|) : g₁ x = 0 := by
    show Complex.I * (x : ℂ) * g₀ x = 0
    rw [show g₀ x = 0 from hβz x hx, mul_zero]
  have hg₁0 : g₁ 0 = 0 := by simp [hg₁]
  have hg₁d : deriv g₁ 0 = Complex.I := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) (Complex.I * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul Complex.I
    have h2 : HasDerivAt g₀ (deriv g₀ 0) 0 :=
      (hβc.differentiable (by norm_num) 0).hasDerivAt
    have h3 : HasDerivAt g₁ (Complex.I * 1 * g₀ 0 + Complex.I * ((0 : ℝ) : ℂ) * deriv g₀ 0) 0 :=
      h1.mul h2
    rw [h3.deriv, hg₀0, hg₀d]
    simp
  obtain ⟨D₀, hD₀, H₀⟩ := lineFour_scaled hβc hβz
  obtain ⟨D₁, hD₁, H₁⟩ := lineFour_scaled hg₁c hg₁z
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  refine ⟨(2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ * max D₀ D₁, by positivity,
    fun j h hh hh1 hsep ↦ ?_⟩
  obtain ⟨hj0, hj1⟩ := lineFour_jetIndex_data χ j
  set ω := j.val.1 with hω
  set γ := j.val.2.2.1 with hγ
  -- The competitor profile.
  obtain ⟨ψ, hψ, hval, hder, hfar, hE⟩ : ∃ ψ : ℝ → ℂ, LineFourAdmissible ψ ∧
      ψ γ = (if j.val.2.2.2 = 0 then 1 else 0) ∧
      -Complex.I * deriv ψ γ = (if j.val.2.2.2 = 0 then 0 else 1) ∧
      (∀ ξ, h / 2 < |ξ - γ| → ψ ξ = 0 ∧ deriv ψ ξ = 0) ∧
      lineFourEnergy ψ ≤ max D₀ D₁ / h ^ 3 := by
    by_cases hm : j.val.2.2.2 = 0
    · obtain ⟨had, hd, hz, hen⟩ := H₀ 1 h γ (by simp) hh hh1
      refine ⟨_, had, ?_, ?_, hz, hen.trans (by gcongr; exact le_max_left _ _)⟩
      · simp only [hm, ite_true, sub_self, mul_zero, one_mul]
        exact hβ0
      · rw [hd]
        simp only [hm, ite_true]
        rw [hβd]
        simp
    · obtain ⟨had, hd, hz, hen⟩ := H₁ (h : ℂ) h γ (by simp [abs_of_pos hh, hh1]) hh hh1
      refine ⟨_, had, ?_, ?_, hz, hen.trans (by gcongr; exact le_max_right _ _)⟩
      · simp only [hm, ite_false, sub_self, mul_zero]
        rw [hg₁0, mul_zero]
      · rw [hd]
        simp only [hm, ite_false]
        rw [hg₁d]
        have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        push_cast
        field_simp
        rw [Complex.I_sq, neg_neg]
  obtain ⟨v, hv⟩ := lineFour_exists_profile (χ ω) hψ
  -- Its coordinates are those of `x j`.
  have hq : (globalThetaSobolev F a hI hs).mkQ v = x j := by
    refine lineMid_eq_of_coords x f hb.1 fun l ↦ ?_
    rw [lineFour_coord a hα hI hs χ hχ f hb.2 l hψ hv]
    obtain ⟨hl0, hl1⟩ := lineFour_jetIndex_data χ l
    by_cases hlj : l = j
    · rw [hlj, hb.1.1, ite_eq_left rfl]
      split_ifs with hm
      · rw [hval, ite_eq_left hm]
      · rw [hder, ite_eq_right hm]
    · rw [hb.1.2.1 j l (Ne.symm hlj)]
      by_cases hω' : l.val.1 = ω
      · rw [ite_eq_left hω']
        by_cases hγl : l.val.2.2.1 = γ
        · have hm : l.val.2.2.2 ≠ j.val.2.2.2 := fun hm ↦ hlj (Subtype.ext (Prod.ext hω'
            (Prod.ext (hl0.trans hj0.symm) (Prod.ext hγl hm))))
          rw [hγl]
          split_ifs with hl
          · rw [hval, ite_eq_right (by omega)]
          · rw [hder, ite_eq_left (by omega)]
        · have hfar' := hfar l.val.2.2.1 (by have := hsep l hω' hγl; linarith)
          split_ifs
          · exact hfar'.1
          · rw [hfar'.2, mul_zero]
      · rw [ite_eq_right hω']
  have hle := lineFour_lift_norm_le _ (x j) v hq
  calc ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ * lineFourEnergy ψ := lineFour_profile_norm_sq hψ hv
    _ ≤ (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ * (max D₀ D₁ / h ^ 3) := by gcongr
    _ = _ := by ring

end Competitor

/-! ## B4: summation over the zeros -/

section Summation

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1


variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

open Classical in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B4 of the backward direction of #7406, the
summation). Let `χ` be a basepoint choice trivial on the image of a norm section `τ`, and let
`κ`, `C`, `d` be the size function and the type count of `exists_spectralLevel τ hτ φ`. A
nonnegative family on the zeros of the strip of half-width `α` that vanishes on the angular types
the test does not see and is at most `D (1 + κ + |γ|)^{-(d + 4)}` is summable: Jensen's formula
puts at most `O(1 + κ + |k|)` zeros of one type in the window `⌊γ⌋ = k`.
Reconstruction: The paper does not state this; it is the counting step of
`line_summable_sqrt_weightedEnergy` (`Sec4b_LineTwo`), for a family given by its decay. -/
theorem lineFour_summable_of_decay (a α : ℝ) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : Function.RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (κ : PontryaginDual C𝔽 → ℝ) (hκ0 : ∀ ψ, 0 ≤ κ ψ)
    (hκpar : ∀ ψ : PontryaginDual C𝔽, (∀ t : ℝ≥0ˣ, ψ (τ t) = 1) →
        ∀ w : InfinitePlace F, if hw : w.IsReal then
            ‖(realHeckeCharacter_parameters ψ w hw).exists.choose.1‖ ≤ 1 + κ ψ
          else
            let p := (complexHeckeCharacter_parameters ψ w
              (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
            ‖p.1‖ ≤ 1 + κ ψ ∧ (p.2.natAbs : ℝ) ≤ 1 + κ ψ)
    (C d : ℕ) (hcount : ∀ T : ℕ, {ψ : PontryaginDual C𝔽 | (∀ t : ℝ≥0ˣ, ψ (τ t) = 1) ∧
          (∃ w : ℂ, (∫ g : C𝔽, φ.val g * ideleClassNormTwist (F := F) ψ w g ∂μ𝔽) ≠ 0) ∧
          κ ψ ≤ (T : ℝ)}.encard ≤ ((C * (T + 1) ^ d : ℕ) : ℕ∞))
    (g : {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-α) α ∧
        0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.1))
          (((a + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)} → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hg0 : ∀ z, 0 ≤ g z)
    (hgzero : ∀ z, (∀ w : ℂ, (∫ y : C𝔽, φ.val y * ideleClassNormTwist (χ z.val.1) w y ∂μ𝔽) = 0) →
      g z = 0)
    (hgdecay : ∀ z, g z ≤ D / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4)) :
    Summable g := by
  classical
  obtain ⟨A₀, hA₀⟩ := bruhatCompactSupport_mellin_logConductor_le φ
  have hρ : 0 < |a - 2| + |α| + 1 := by positivity
  obtain ⟨CJ, hCJ0, hCJ⟩ := continuedCompletedHeckeL_closedBall_zeros_le_log_uniform F hρ A₀
  obtain ⟨CJ1, hCJ10, hCJ1⟩ := continuedCompletedHeckeL_one_closedBall_zeros_le_log F hρ
  let CJ' : ℝ := max CJ CJ1
  have hCJ' : 0 ≤ CJ' := hCJ0.trans (le_max_left _ _)
  let M (ω : PontryaginDual C₁) (w : ℂ) : ℂ :=
    ∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ ω) w g ∂μ𝔽
  let S : Set (PontryaginDual C₁) := {ω | ∃ w : ℂ, M ω w ≠ 0}
  have hinjχ : Function.Injective χ := fun ω ω' h ↦ by rw [← hχ ω, ← hχ ω', h]
  have hχ1 : χ 1 = 1 := by
    ext g : 1
    have hk : g / τ (ideleClassNorm F g) ∈ (ideleClassNorm F).ker := by
      rw [MonoidHom.mem_ker, map_div, hτ, div_self']
    have h1 : χ 1 (g / τ (ideleClassNorm F g)) = 1 :=
      show (χ 1) (⟨_, hk⟩ : (ideleClassNorm F).ker).val = (1 : PontryaginDual C₁) ⟨_, hk⟩ from
        DFunLike.congr_fun (hχ 1) ⟨_, hk⟩
    calc χ 1 g = χ 1 (g / τ (ideleClassNorm F g) * τ (ideleClassNorm F g)) := by
          rw [div_mul_cancel]
      _ = 1 := by rw [map_mul, h1, hχτ, one_mul]
  have hnontriv (ω : PontryaginDual C₁) (hω : ω ≠ 1) :
      (χ ω).toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 := by
    intro h
    apply hω
    rw [← hχ ω]
    ext x : 1
    exact DFunLike.congr_fun h x
  refine lineTwo_summable_of_windowCount (fun z ↦ z.val.1) (fun z ↦ z.val.2.2) g
    hg0 S (fun ω ↦ κ (χ ω)) (fun ω _ ↦ hκ0 _) C d ?_ (4 * CJ') D hD ?_ ?_ ?_
  · -- The angular types that see the test, counted by their size.
    intro T
    refine le_trans ?_ (hcount T)
    rw [← hinjχ.injOn.encard_image]
    refine Set.encard_mono ?_
    rintro _ ⟨ω, ⟨hS, hk⟩, rfl⟩
    exact ⟨hχτ ω, hS, hk⟩
  · -- The zeros of one angular type in one window (Jensen).
    intro ω hS k u hu
    obtain ⟨w₀, hw₀⟩ := hS
    let pt : _ → ℂ := fun z : {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-α) α ∧
        0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.1))
          (((a + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)} ↦
      (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)
    have hinj : Set.InjOn pt u := by
      intro z hz z' hz' h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [pt, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
      exact Subtype.ext (Prod.ext ((hu z hz).1.trans (hu z' hz').1.symm)
        (Prod.ext (by linarith) (by linarith)))
    have hmult : ∀ z ∈ u, (1 : ℝ) ≤
        (((meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) (pt z)).untop₀.toNat : ℕ) : ℝ) := by
      intro z hz
      have hp : 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.val.1))
          (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I) := z.property.2
      rw [(hu z hz).1] at hp
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (lineTwo_order_ne_top (χ ω) (pt z))
      change 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) (pt z) at hp
      rw [← hn] at hp ⊢
      have hn0 : 0 < n := by exact_mod_cast hp
      rw [WithTop.untop₀_coe]
      exact_mod_cast (by omega : 1 ≤ n.toNat)
    have hball : ∀ z ∈ u,
        pt z ∈ Metric.closedBall (⟨2, (k : ℝ) + 1 / 2⟩ : ℂ) (|a - 2| + |α| + 1) := by
      intro z hz
      have hb : z.val.2.1 ∈ Icc (-α) α := z.property.1
      have hk : ⌊z.val.2.2⌋ = k := (hu z hz).2
      have hk1 : (k : ℝ) ≤ z.val.2.2 := by rw [← hk]; exact Int.floor_le _
      have hk2 : z.val.2.2 < k + 1 := by rw [← hk]; exact Int.lt_floor_add_one _
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hre : (pt z - ⟨2, (k : ℝ) + 1 / 2⟩).re = a + z.val.2.1 - 2 := by
        simp [pt]
      have him : (pt z - ⟨2, (k : ℝ) + 1 / 2⟩).im = z.val.2.2 - ((k : ℝ) + 1 / 2) := by
        simp [pt]
      rw [hre, him]
      have h1 : |a + z.val.2.1 - 2| ≤ |a - 2| + |α| := by
        have hzα : |z.val.2.1| ≤ |α| := (abs_le.mpr ⟨hb.1, hb.2⟩).trans (le_abs_self α)
        calc |a + z.val.2.1 - 2| = |(a - 2) + z.val.2.1| := by ring_nf
          _ ≤ |a - 2| + |z.val.2.1| := abs_add_le _ _
          _ ≤ _ := by linarith
      have h2 : |z.val.2.2 - ((k : ℝ) + 1 / 2)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hS' : ∀ w ∈ u.image pt,
        w ∈ Metric.closedBall (⟨2, (k : ℝ) + 1 / 2⟩ : ℂ) (|a - 2| + |α| + 1) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact hball z hz
    have hY1 : 1 ≤ 1 + κ (χ ω) := by linarith [hκ0 (χ ω)]
    have hlog0 : 0 ≤ Real.log ((1 + κ (χ ω)) + |(k : ℝ) + 1 / 2| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg ((k : ℝ) + 1 / 2)])
    have hjensen : ∑ w ∈ u.image pt,
        (((meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) w).untop₀.toNat : ℕ) : ℝ) ≤
          CJ' * Real.log ((1 + κ (χ ω)) + |(k : ℝ) + 1 / 2| + 2) := by
      by_cases h1 : ω = 1
      · have hχω : χ ω = 1 := by rw [h1]; exact hχ1
        rw [hχω]
        rw [hχω] at hlog0 hY1
        refine (hCJ1 _ _ hS').trans ?_
        exact mul_le_mul (le_max_right _ _)
          (Real.log_le_log (by positivity) (by linarith))
          (Real.log_nonneg (by linarith [abs_nonneg ((k : ℝ) + 1 / 2)])) hCJ'
      · exact (hCJ (χ ω) (hnontriv ω h1) (hA₀ (χ ω) w₀ hw₀) (1 + κ (χ ω)) hY1
          (hκpar (χ ω) (hχτ ω)) _ _ hS').trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0)
    have hcard_le : ((u.image pt).card : ℝ) ≤ ∑ w ∈ u.image pt,
        (((meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) w).untop₀.toNat : ℕ) : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact hmult z hz
    have hpos : 0 < (1 + κ (χ ω)) + |(k : ℝ) + 1 / 2| + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have habs : |(k : ℝ) + 1 / 2| ≤ |(k : ℝ)| + 1 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [← Finset.card_image_of_injOn hinj]
    calc ((u.image pt).card : ℝ) ≤ CJ' * Real.log ((1 + κ (χ ω)) + |(k : ℝ) + 1 / 2| + 2) :=
          hcard_le.trans hjensen
      _ ≤ CJ' * (4 * (1 + κ (χ ω) + |(k : ℝ)|)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCJ'
          linarith [hκ0 (χ ω), abs_nonneg (k : ℝ)]
      _ = 4 * CJ' * (1 + κ (χ ω) + |(k : ℝ)|) := by ring
  · -- The decay of one term.
    intro z _
    exact hgdecay z
  · -- The angular types that do not see the test.
    intro z hz
    refine hgzero z fun w ↦ ?_
    by_contra h
    exact hz ⟨w, h⟩

end Summation

/-! ## B3, real part: tails, and the multiplier bound by tails -/

section TailsReal

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the localization of the lifts at order four). The energy
of a profile `ψ` at distance at least `R` from the ordinate `γ`:
`∫_{|ξ - γ| ≥ R} |ψ|² + 2 |ψ'|² + |ψ''|²`.
Reconstruction: The paper does not use it; it is the quantity of the hole-filling argument for
#7406. -/
def lineFourTail (ψ : ℝ → ℂ) (γ R : ℝ) : ℝ :=
  ∫ ξ, {ξ : ℝ | R ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ

private theorem lineFour_measurableSet_tail (γ R : ℝ) : MeasurableSet {ξ : ℝ | R ≤ |ξ - γ|} :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const γ))

private theorem lineFourTail_nonneg (ψ : ℝ → ℂ) (γ R : ℝ) : 0 ≤ lineFourTail ψ γ R :=
  integral_nonneg fun ξ ↦ Set.indicator_nonneg (fun ξ _ ↦ lineFourDensity_nonneg ψ ξ) ξ

private theorem lineFourTail_integrable {ψ : ℝ → ℂ} (hψ : LineFourAdmissible ψ) (γ R : ℝ) :
    Integrable ({ξ : ℝ | R ≤ |ξ - γ|}.indicator (lineFourDensity ψ)) :=
  (lineFourDensity_integrable hψ).1.indicator (lineFour_measurableSet_tail γ R)

private theorem lineFourTail_le_energy {ψ : ℝ → ℂ} (hψ : LineFourAdmissible ψ) (γ R : ℝ) :
    lineFourTail ψ γ R ≤ lineFourEnergy ψ :=
  integral_mono (lineFourTail_integrable hψ γ R) (lineFourDensity_integrable hψ).1
    (Set.indicator_le_self' fun ξ _ ↦ lineFourDensity_nonneg ψ ξ)

/-- The weight `μ` against the energy density, cut into the shells `k ≤ |ξ - γ| < k + 1`: if
`μ ≤ B (1 + |ξ - γ|)^{2N}` and `μ ≤ B∞`, then `∫ μ e(ψ)` is at most
`B ∑_{k < K} (k + 2)^{2N} T(k) + B∞ T(K)`, with `T` the tails. -/
private theorem lineFour_weighted_le_tails {ψ : ℝ → ℂ} (hψ : LineFourAdmissible ψ) {μ : ℝ → ℝ}
    (hμc : Continuous μ) (hμ0 : ∀ ξ, 0 ≤ μ ξ) (γ : ℝ) {B Binf : ℝ} (N : ℕ) (hB : 0 ≤ B)
    (hμ : ∀ ξ, μ ξ ≤ B * (1 + |ξ - γ|) ^ (2 * N)) (hμinf : ∀ ξ, μ ξ ≤ Binf) (K : ℕ) :
    ∫ ξ, μ ξ * lineFourDensity ψ ξ ≤
      B * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) * lineFourTail ψ γ k +
        Binf * lineFourTail ψ γ K := by
  have hBinf : 0 ≤ Binf := (hμ0 0).trans (hμinf 0)
  have hdi := (lineFourDensity_integrable hψ).1
  have hti (R : ℝ) := lineFourTail_integrable hψ γ R
  have hlhs : Integrable (fun ξ ↦ μ ξ * lineFourDensity ψ ξ) :=
    hdi.bdd_mul (c := Binf) hμc.aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (hμ0 ξ)]; exact hμinf ξ)
  have hsum : Integrable (fun ξ ↦ ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) *
      {ξ : ℝ | (k : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ) :=
    integrable_finsetSum (Finset.range K) fun k _ ↦ (hti k).const_mul (((k : ℝ) + 2) ^ (2 * N))
  have hrhs : Integrable (fun ξ ↦ B * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) *
      {ξ : ℝ | (k : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ +
      Binf * {ξ : ℝ | (K : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ) :=
    (hsum.const_mul B).add ((hti K).const_mul Binf)
  have hpt (ξ : ℝ) : μ ξ * lineFourDensity ψ ξ ≤ B * ∑ k ∈ Finset.range K,
      ((k : ℝ) + 2) ^ (2 * N) * {ξ : ℝ | (k : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ +
      Binf * {ξ : ℝ | (K : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ := by
    have he := lineFourDensity_nonneg ψ ξ
    have hterms : ∀ k ∈ Finset.range K, 0 ≤ ((k : ℝ) + 2) ^ (2 * N) *
        {ξ : ℝ | (k : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ := fun k _ ↦
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun ξ _ ↦ lineFourDensity_nonneg ψ ξ) ξ)
    by_cases hK : (K : ℝ) ≤ |ξ - γ|
    · rw [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | (K : ℝ) ≤ |ξ - γ|} from hK)]
      have h1 : 0 ≤ B * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) *
          {ξ : ℝ | (k : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ :=
        mul_nonneg hB (Finset.sum_nonneg hterms)
      nlinarith [mul_le_mul_of_nonneg_right (hμinf ξ) he]
    · push Not at hK
      set k₀ := ⌊|ξ - γ|⌋₊ with hk₀
      have hk₀K : k₀ < K := by
        rw [hk₀]
        exact Nat.floor_lt (abs_nonneg _) |>.mpr hK
      have hk₀le : (k₀ : ℝ) ≤ |ξ - γ| := Nat.floor_le (abs_nonneg _)
      have hk₀lt : |ξ - γ| < k₀ + 1 := Nat.lt_floor_add_one _
      have hmem : k₀ ∈ Finset.range K := Finset.mem_range.mpr hk₀K
      have hsingle := Finset.single_le_sum hterms hmem
      rw [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | (k₀ : ℝ) ≤ |ξ - γ|} from hk₀le)] at hsingle
      have hpow : (1 + |ξ - γ|) ^ (2 * N) ≤ ((k₀ : ℝ) + 2) ^ (2 * N) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hK0 : 0 ≤ Binf * {ξ : ℝ | (K : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ :=
        mul_nonneg hBinf (Set.indicator_nonneg (fun ξ _ ↦ lineFourDensity_nonneg ψ ξ) ξ)
      calc μ ξ * lineFourDensity ψ ξ ≤ B * (1 + |ξ - γ|) ^ (2 * N) * lineFourDensity ψ ξ :=
            mul_le_mul_of_nonneg_right (hμ ξ) he
        _ ≤ B * (((k₀ : ℝ) + 2) ^ (2 * N) * lineFourDensity ψ ξ) := by
            rw [mul_assoc]; gcongr
        _ ≤ B * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) *
              {ξ : ℝ | (k : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ :=
            mul_le_mul_of_nonneg_left hsingle hB
        _ ≤ _ := le_add_of_nonneg_right hK0
  calc ∫ ξ, μ ξ * lineFourDensity ψ ξ ≤ ∫ ξ, (B * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) *
        {ξ : ℝ | (k : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ +
        Binf * {ξ : ℝ | (K : ℝ) ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ) :=
        integral_mono hlhs hrhs hpt
    _ = _ := by
        rw [integral_add (hsum.const_mul B) ((hti K).const_mul Binf), integral_const_mul,
          integral_const_mul, integral_finsetSum (Finset.range K)
            fun k _ ↦ (hti k).const_mul (((k : ℝ) + 2) ^ (2 * N))]
        simp only [integral_const_mul, lineFourTail]

/-- The energy of `m ψ` is at most `8 ∫ (|m|² + |m'|² + |m''|²) e(ψ)`. -/
private theorem lineFour_energy_mul_le {m ψ : ℝ → ℂ} (hm : ContDiff ℝ 2 m) {B : ℝ}
    (hB : ∀ x, ‖m x‖ ≤ B ∧ ‖deriv m x‖ ≤ B ∧ ‖iteratedDeriv 2 m x‖ ≤ B)
    (hψ : LineFourAdmissible ψ) :
    lineFourEnergy (fun x ↦ m x * ψ x) ≤
      8 * ∫ ξ, (‖m ξ‖ ^ 2 + ‖deriv m ξ‖ ^ 2 + ‖iteratedDeriv 2 m ξ‖ ^ 2) * lineFourDensity ψ ξ := by
  obtain ⟨hadm, hpt⟩ := lineFour_admissible_mul hm hB hψ
  obtain ⟨mc0, mc1, mc2, -, -⟩ := lineFour_contDiff_two_facts hm
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  have hint : Integrable (fun ξ ↦ (‖m ξ‖ ^ 2 + ‖deriv m ξ‖ ^ 2 + ‖iteratedDeriv 2 m ξ‖ ^ 2) *
      lineFourDensity ψ ξ) :=
    (lineFourDensity_integrable hψ).1.bdd_mul (c := 3 * B ^ 2) (by fun_prop)
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have h0 := (hB ξ).1
        have h1 := (hB ξ).2.1
        have h2 := (hB ξ).2.2
        nlinarith [norm_nonneg (m ξ), norm_nonneg (deriv m ξ), norm_nonneg (iteratedDeriv 2 m ξ)])
  rw [← integral_const_mul]
  refine integral_mono (lineFourDensity_integrable hadm).1 (hint.const_mul 8) fun ξ ↦ ?_
  have := hpt ξ
  simp only
  linarith

end TailsReal

/-! ## B3: from localization to the bound on the output -/

section Localized

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the localization of the lifts at order four, chunk B2 of
#7406). A vector `u` of the Sobolev space of order four on the line is localized at the
ordinate `γ` with rate `θ`, for the character `η`, when it is approximated, to every precision
`ε`, by vectors with admissible profiles `ψ` whose energy at distance `k ≤ K` from `γ` is at most
`θ^k` times their whole energy, up to `ε`, for every `K`. For the lift of a basis vector this
says that its frequency profile decays like `θ^{|ξ - γ|}` in energy, away from its ordinate.
Reconstruction: The paper does not use this; it is the localization hypothesis of the backward
direction of #7406 (scope note, chunk B2), in a form that does not need the profile of the lift
itself to be admissible. -/
def LineFourLocalized (η : PontryaginDual C𝔽) (u : W₄) (γ θ : ℝ) : Prop :=
  ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∃ (ψ : ℝ → ℂ) (v : W₄), LineFourAdmissible ψ ∧
    LineFourHasProfile η v ψ ∧ ‖v - u‖ ≤ ε ∧
    ∀ k ≤ K, lineFourTail ψ γ k ≤ θ ^ k * lineFourEnergy ψ + ε

/-- The series `∑ (k + 2)^p θ^k` converges for `0 < θ < 1` (the shell sums of the row bounds of
#7406). -/
theorem lineFour_summable_shell {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (p : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 2) ^ p * θ ^ k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) p
    (r := θ) (by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1)
  have h2 := (summable_nat_add_iff 2).mpr h
  refine (h2.mul_left (θ ^ 2)⁻¹).congr fun k ↦ ?_
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_add]
  field_simp

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B3 of the backward direction of #7406, the core
estimate). Let `u` be localized at `γ` with rate `θ ∈ (0, 1)` for the character `η`, and let `T`
be a continuous map that multiplies admissible profiles of `η` by a `C²` function `m` with
bounded derivatives, whose weight `μ = |m|² + |m'|² + |m''|²` is at most
`B (1 + |ξ - γ|)^{2N}`. Then `‖T u‖² ≤ 8 B (∑ (k + 2)^{2N} θ^k) ‖u‖²`. For `T = A(φ) - M(γ)` and
`m = M - M(γ)` this bounds the output of the lift by the decay of `M` at the ordinate.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
shell decomposition of the scope note for #7406 (chunk B3). -/
theorem lineFour_apply_norm_sq_le_of_localized {η : PontryaginDual C𝔽} {u : W₄} {γ θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hloc : LineFourLocalized η u γ θ) (T : W₄ → W₄)
    (hTc : Continuous T) {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) {B Binf : ℝ} {N : ℕ} (hB : 0 ≤ B)
    (hμ : ∀ ξ, ‖m ξ‖ ^ 2 + ‖deriv m ξ‖ ^ 2 + ‖iteratedDeriv 2 m ξ‖ ^ 2 ≤
      B * (1 + |ξ - γ|) ^ (2 * N))
    (hBinf : ∀ ξ, ‖m ξ‖ ≤ Binf ∧ ‖deriv m ξ‖ ≤ Binf ∧ ‖iteratedDeriv 2 m ξ‖ ≤ Binf)
    (hT : ∀ ψ v, LineFourAdmissible ψ → LineFourHasProfile η v ψ →
      LineFourHasProfile η (T v) (fun ξ ↦ m ξ * ψ ξ)) :
    ‖T u‖ ^ 2 ≤ 8 * B * (∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k) * ‖u‖ ^ 2 := by
  obtain ⟨mc0, mc1, mc2, -, -⟩ := lineFour_contDiff_two_facts hm
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  set κc : ℝ := (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ with hκc
  have hκc0 : 0 < κc := by positivity
  set μ : ℝ → ℝ := fun ξ ↦ ‖m ξ‖ ^ 2 + ‖deriv m ξ‖ ^ 2 + ‖iteratedDeriv 2 m ξ‖ ^ 2 with hμdef
  have hμc : Continuous μ := by simp only [hμdef]; fun_prop
  have hμ0 (ξ : ℝ) : 0 ≤ μ ξ := by positivity
  have hBinf0 : 0 ≤ Binf := (norm_nonneg _).trans (hBinf 0).1
  have hμinf (ξ : ℝ) : μ ξ ≤ 3 * Binf ^ 2 := by
    have h0 := (hBinf ξ).1
    have h1 := (hBinf ξ).2.1
    have h2 := (hBinf ξ).2.2
    simp only [hμdef]
    nlinarith [norm_nonneg (m ξ), norm_nonneg (deriv m ξ), norm_nonneg (iteratedDeriv 2 m ξ)]
  set S : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k with hS
  have hSs := lineFour_summable_shell hθ0 hθ1 (2 * N)
  -- Step 1: the bound with a finite sum and a tail term, for every `K`.
  have hstep (K : ℕ) : ‖T u‖ ^ 2 ≤ 8 * (B * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k +
      3 * Binf ^ 2 * θ ^ K) * ‖u‖ ^ 2 := by
    choose ψs vs hψs hvs hdist htail using fun n : ℕ ↦ hloc K (1 / ((n : ℝ) + 1)) (by positivity)
    set P := ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k with hP
    set Q₀ := ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) with hQ₀
    set A := 8 * (B * P + 3 * Binf ^ 2 * θ ^ K) with hA
    set Cst := 8 * κc * (B * Q₀ + 3 * Binf ^ 2) with hCst
    have hbound (n : ℕ) : ‖T (vs n)‖ ^ 2 ≤ A * ‖vs n‖ ^ 2 + Cst * (1 / ((n : ℝ) + 1)) := by
      set ε := 1 / ((n : ℝ) + 1) with hε
      have hε0 : 0 ≤ ε := by positivity
      have hadm := (lineFour_admissible_mul hm hBinf (hψs n)).1
      have hnormT := lineFour_profile_norm_sq hadm (hT _ _ (hψs n) (hvs n))
      have hnormv := lineFour_profile_norm_sq (hψs n) (hvs n)
      have hE := lineFour_energy_mul_le hm hBinf (hψs n)
      have hW := lineFour_weighted_le_tails (hψs n) hμc hμ0 γ N hB hμ hμinf K
      set Qn := lineFourEnergy (ψs n) with hQn
      have hQn0 : 0 ≤ Qn := lineFourEnergy_nonneg _
      have hsumT : ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) * lineFourTail (ψs n) γ k ≤
          P * Qn + Q₀ * ε := by
        calc ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) * lineFourTail (ψs n) γ k
            ≤ ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) * (θ ^ k * Qn + ε) :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (htail n k (Finset.mem_range.mp hk).le) (by positivity)
          _ = P * Qn + Q₀ * ε := by
              rw [hP, hQ₀, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
      have htK := htail n K le_rfl
      have hμint : ∫ ξ, μ ξ * lineFourDensity (ψs n) ξ ≤
          B * (P * Qn + Q₀ * ε) + 3 * Binf ^ 2 * (θ ^ K * Qn + ε) :=
        hW.trans (add_le_add (mul_le_mul_of_nonneg_left hsumT hB)
          (mul_le_mul_of_nonneg_left htK (by positivity)))
      have hv2 : ‖vs n‖ ^ 2 = κc * Qn := hnormv
      rw [hnormT, hv2]
      calc κc * lineFourEnergy (fun ξ ↦ m ξ * ψs n ξ)
          ≤ κc * (8 * (B * (P * Qn + Q₀ * ε) + 3 * Binf ^ 2 * (θ ^ K * Qn + ε))) := by
            refine mul_le_mul_of_nonneg_left (hE.trans ?_) hκc0.le
            exact mul_le_mul_of_nonneg_left hμint (by norm_num)
        _ = A * (κc * Qn) + Cst * ε := by rw [hA, hCst]; ring
    have hv_tend : Tendsto vs atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n ↦ norm_nonneg _) hdist tendsto_one_div_add_atTop_nhds_zero_nat
    have hL : Tendsto (fun n ↦ ‖T (vs n)‖ ^ 2) atTop (𝓝 (‖T u‖ ^ 2)) :=
      (((hTc.tendsto u).comp hv_tend).norm).pow 2
    have hR : Tendsto (fun n : ℕ ↦ A * ‖vs n‖ ^ 2 + Cst * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (A * ‖u‖ ^ 2 + Cst * 0)) :=
      ((hv_tend.norm.pow 2).const_mul A).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Cst)
    have := le_of_tendsto_of_tendsto' hL hR hbound
    rwa [mul_zero, add_zero] at this
  -- Step 2: let `K → ∞`.
  have hstep' (K : ℕ) : ‖T u‖ ^ 2 ≤ 8 * (B * S + 3 * Binf ^ 2 * θ ^ K) * ‖u‖ ^ 2 := by
    refine (hstep K).trans ?_
    gcongr
    exact hSs.sum_le_tsum _ fun k _ ↦ by positivity
  have hlim : Tendsto (fun K : ℕ ↦ 8 * (B * S + 3 * Binf ^ 2 * θ ^ K) * ‖u‖ ^ 2) atTop
      (𝓝 (8 * (B * S + 3 * Binf ^ 2 * 0) * ‖u‖ ^ 2)) := by
    refine ((((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul
      (3 * Binf ^ 2)).const_add (B * S)).const_mul 8).mul_const _
  have := ge_of_tendsto' hlim hstep'
  rw [mul_zero, add_zero] at this
  linarith

end Localized

/-! ## B3, adelic part: the output of a profile vector, the projection, the jet functionals -/

section Output

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

/-- Convolution by the test of a vector `conj η · (U ∘ L)`, minus a multiple of it, is
`conj η` times the output profile. This is the private `lineTwo_output_ae` of `Sec4b_Isolated`
for an arbitrary character `η` and scalar `Mz` at `α = 0`, `s = 4`; that lemma is stated at a
zero `z` of the strip, with `η = χ z.1` and `Mz` the Mellin value at `z`, for every `α` and `s`,
so neither statement is a case of the other. -/
private theorem lineFour_output_ae (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (φ : BruhatCompactSupport C𝔽) (η : PontryaginDual C𝔽) (Mz : ℂ) (v : W₄) (U : ℝ → ℂ)
    (hv : (v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * U (L y)) :
    ((hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v - Mz • v : W₄) :
        C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * outputProfile η φ Mz U (L y) := by
  have hac := lineTwo_ac (F := F) 0 4
  have hA := hardySobolevTestAction_apply μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v
  have hconv (x₀ : C𝔽) :
      lcaConvolution μ𝔽 φ.val v x₀ =
        star (η x₀ : ℂ) * ∫ y, φ.val y * (η y : ℂ) * U (L x₀ - L y) ∂μ𝔽 := by
    have hq := (quasiMeasurePreserving_div_left μ𝔽 x₀).ae_eq_comp hv
    unfold lcaConvolution
    rw [← integral_const_mul]
    refine integral_congr_ae (hq.mono fun y hy ↦ ?_)
    simp only [Function.comp_apply] at hy
    dsimp only
    rw [show y⁻¹ * x₀ = x₀ / y by rw [div_eq_mul_inv, mul_comm], hy, lineTwo_star_char_div,
      lineTwo_logNorm_div]
    ring
  filter_upwards [hac.ae_le (Lp.coeFn_sub
      (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v) (Mz • v)),
    hac.ae_le (Lp.coeFn_smul Mz v), hA, hv] with y h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, hconv, h4, smul_eq_mul]
  unfold outputProfile
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a profile vector at width zero, order
four). If `v` has the admissible profile `ψ` for `η`, then `A(φ) v - M_z v` has the profile
`(M - M_z) ψ`, where `M = lineMellin η φ` is the Mellin transform of the test on the line.
Reconstruction: The paper does not state this; it is `outputProfile_fourier_of_integrable` read
through Fourier inversion. -/
theorem lineFour_output_profile (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (φ : BruhatCompactSupport C𝔽) (η : PontryaginDual C𝔽) (Mz : ℂ) {v : W₄} {ψ : ℝ → ℂ}
    (hψ : LineFourAdmissible ψ) (hv : LineFourHasProfile η v ψ) :
    LineFourHasProfile η
      (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v - Mz • v)
      (fun ξ ↦ (lineMellin η φ ξ - Mz) * ψ ξ) := by
  obtain ⟨hm, hUi, hinv, -, -⟩ := lineFour_plancherel hψ
  have hψi : Integrable ψ := (lineFour_admissible_parts hψ).1
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  set P := lineFourLogProfile F ψ with hP
  have hPc : Continuous P :=
    continuous_const.mul (continuous_const.mul (continuous_integral_mul_cexp_neg hψi))
  have hPi : Integrable P := hUi.const_mul _
  have hPb (τ : ℝ) : ‖P τ‖ ≤ (lineTwoScalar F : ℝ)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ ξ, ‖ψ ξ‖) := by
    simp only [hP, lineFourLogProfile, angularInvFourier, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    gcongr
    · rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (ae_of_all _ fun ξ ↦ ?_)))
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨-, hOc, hOi, hOf⟩ := outputProfile_fourier_of_integrable η φ Mz hPc hPi hPb
  -- The transform of the profile is `c⁻¹ ψ`.
  have hPf (ξ : ℝ) : ∫ τ, P τ * Complex.exp (↑(ξ * τ) * Complex.I) =
      (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * ψ ξ := by
    simp only [hP, lineFourLogProfile]
    simp_rw [mul_assoc]
    rw [integral_const_mul, hinv ξ]
  have hMb (ξ : ℝ) : ‖lineMellin η φ ξ - Mz‖ ≤ (∫ g, ‖φ.val g‖ ∂μ𝔽) + ‖Mz‖ :=
    by linarith [lineMellin_norm_le η φ ξ, norm_sub_le (lineMellin η φ ξ) Mz]
  have hMc : Continuous (lineMellin η φ) := (lineMellin_C1 η φ).1.continuous
  have hTi : Integrable (fun ξ ↦ ∫ τ, outputProfile η φ Mz P τ *
      Complex.exp (↑(ξ * τ) * Complex.I)) := by
    simp_rw [hOf, hPf]
    refine (hψi.norm.const_mul (((∫ g, ‖φ.val g‖ ∂μ𝔽) + ‖Mz‖) *
      (lineTwoScalar F : ℝ)⁻¹)).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      mul_assoc]
    exact mul_le_mul_of_nonneg_right (hMb ξ) (by positivity)
  -- Fourier inversion identifies the output profile.
  have hO (τ : ℝ) : outputProfile η φ Mz P τ =
      lineFourLogProfile F (fun ξ ↦ (lineMellin η φ ξ - Mz) * ψ ξ) τ := by
    have h := fourierInv_angular hOi hOc hTi τ
    simp_rw [hOf, hPf] at h
    have h2π : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hcC : ((lineTwoScalar F : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    unfold lineFourLogProfile angularInvFourier
    have e : ∫ ξ, (lineMellin η φ ξ - Mz) * ((((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * ψ ξ) *
        Complex.exp (↑(-(ξ * τ)) * Complex.I) = (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ξ, (lineMellin η φ ξ - Mz) * ψ ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      ring
    rw [e] at h
    rw [show outputProfile η φ Mz P τ =
      (2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi * outputProfile η φ Mz P τ) by field_simp, ← h]
    ring
  filter_upwards [lineFour_output_ae hI hs φ η Mz v P hv] with y hy
  rw [hy, hO]

/-- The projection onto the theta subspace is at most the distance to any vector of its
orthogonal complement (a tool for the row bounds of #7406). -/
theorem lineFour_starProjection_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (N : Submodule ℂ E) [N.HasOrthogonalProjection] (w y : E)
    (hy : y ∈ Nᗮ) : ‖N.starProjection w‖ ≤ ‖w - y‖ := by
  have h0 : N.starProjection y = 0 := (Submodule.starProjection_apply_eq_zero_iff N).mpr hy
  have h := Submodule.norm_starProjection_apply_le N (w - y)
  rwa [map_sub, h0, sub_zero] at h

/-- At width zero and order four, every jet functional, pulled back to the Sobolev space, has
norm at most `√(c π)`. -/
private theorem lineFour_functional_norm_le (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ 4) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a 0 4) (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs l).toLp
        (spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2)) :
    ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ ≤
      Real.sqrt ((lineTwoScalar F : ℝ) * Real.pi) := by
  obtain ⟨hl0, hl1⟩ := lineFour_jetIndex_data χ l
  set t := l.val.2.2.1
  set m := l.val.2.2.2
  set R : ℝ → ℂ := fun τ ↦ Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m with hR
  have hRm : Measurable R := by simp only [hR]; fun_prop
  have hpt (τ : ℝ) : ‖R τ‖ ^ 2 * (intervalSobolevDensity (-0) 0 4 τ)⁻¹ ≤ (1 + τ ^ 2)⁻¹ := by
    rw [stripSpacing_line_density_four]
    simp only [hR, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    have hp : 0 < 1 + τ ^ 2 := by positivity
    have hm1 : (|τ| ^ m) ^ 2 ≤ 1 + τ ^ 2 := by
      interval_cases m
      · simp; positivity
      · simp [sq_abs]
    calc (|τ| ^ m) ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹ ≤ (1 + τ ^ 2) * ((1 + τ ^ 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hm1 (by positivity)
      _ = (1 + τ ^ 2)⁻¹ := by field_simp
  have hRi : Integrable (fun τ ↦ ‖R τ‖ ^ 2 * (intervalSobolevDensity (-0) 0 4 τ)⁻¹) :=
    integrable_inv_one_add_sq.mono' (by
      have := stripSpacing_density_measurable 0 4
      fun_prop) (ae_of_all _ fun τ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (by
          rw [stripSpacing_line_density_four]; positivity)))]
        exact hpt τ)
  have hI0 : ∫ τ, ‖R τ‖ ^ 2 * (intervalSobolevDensity (-0) 0 4 τ)⁻¹ ≤ Real.pi := by
    rw [← integral_univ_inv_one_add_sq]
    exact integral_mono hRi integrable_inv_one_add_sq hpt
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
  change ‖Λ ((globalThetaSobolev F a hI hs).mkQ y)‖ ≤ _
  rw [stripSpacing_functional_apply a hα hI hs χ l Λ hΛ y, hl0]
  have hpair := (stripSpacing_pairing_le (χ l.val.1) R hRm hRi y).2
  have heq : ∫ g, y g * spectralZeroJet (χ l.val.1) 0 t m g ∂μ𝔽 =
      ∫ g, y g * (((χ l.val.1) g : ℂ) * R (L g)) ∂μ𝔽 := by
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    simp only [lineFour_spectralZeroJet_eq, hR]
    ring
  rw [heq]
  refine hpair.trans ?_
  rw [mul_comm]
  gcongr

end Output

/-! ## B3: the Mellin multiplier and the row bound -/

section Row

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

/-- `C²` from explicit first and second derivatives. -/
private theorem lineFour_contDiff_two_of_hasDerivAt {g g₁ g₂ : ℝ → ℂ}
    (h1 : ∀ x, HasDerivAt g (g₁ x) x) (h2 : ∀ x, HasDerivAt g₁ (g₂ x) x) (hc : Continuous g₂) :
    ContDiff ℝ 2 g ∧ deriv g = g₁ ∧ iteratedDeriv 2 g = g₂ := by
  have hd1 : deriv g = g₁ := funext fun x ↦ (h1 x).deriv
  have hd1' : deriv g₁ = g₂ := funext fun x ↦ (h2 x).deriv
  refine ⟨?_, hd1, by rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd1']⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (h1 x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [hd1, contDiff_one_iff_deriv, hd1']
  exact ⟨fun x ↦ (h2 x).differentiableAt, hc⟩

/-- The Cauchy estimate on circles of radius one: decay of an entire function on the strip
`|Re w| ≤ W + 1` gives the same decay, up to `2^N`, for its derivative on `|Re w| ≤ W`. -/
theorem lineFour_cauchy_strip {f : ℂ → ℂ} (hf : Differentiable ℂ f) {κ K W : ℝ} {N : ℕ}
    (hκ : 0 ≤ κ) (hK : ∀ w : ℂ, |w.re| ≤ W + 1 → (1 + ‖w‖ + κ) ^ N * ‖f w‖ ≤ K) (w : ℂ)
    (hw : |w.re| ≤ W) : (1 + ‖w‖ + κ) ^ N * ‖deriv f w‖ ≤ 2 ^ N * K := by
  have hpos : 0 < 1 + ‖w‖ + κ := by positivity
  have hC : ∀ z ∈ Metric.sphere w 1, ‖f z‖ ≤ 2 ^ N * K / (1 + ‖w‖ + κ) ^ N := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hre : |z.re| ≤ W + 1 := by
      have h1 : |z.re - w.re| ≤ 1 := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans hz.le
      have h2 := abs_sub_abs_le_abs_sub z.re w.re
      linarith
    have hnorm : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_sub_norm_le w z
      rw [norm_sub_rev, hz] at this
      linarith
    have h2 : 1 + ‖w‖ + κ ≤ 2 * (1 + ‖z‖ + κ) := by linarith [norm_nonneg z]
    rw [le_div_iff₀ (pow_pos hpos N)]
    calc ‖f z‖ * (1 + ‖w‖ + κ) ^ N ≤ ‖f z‖ * (2 * (1 + ‖z‖ + κ)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le h2 N) (norm_nonneg _)
      _ = 2 ^ N * ((1 + ‖z‖ + κ) ^ N * ‖f z‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ N * K := mul_le_mul_of_nonneg_left (hK z hre) (by positivity)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hf.diffContOnCl hC
  rw [div_one, le_div_iff₀ (pow_pos hpos N)] at this
  linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Mellin multiplier of the row bounds of #7406). The
Mellin multiplier `m = M - M(γ)` on the line, `M = lineMellin η φ`: it is `C²`, its first two
derivatives are bounded, and if the Mellin transform decays like `K₀ (1 + |w| + κ)^{-N}` on the
strip `|Re w| ≤ 2`, then `|m|² + |m'|² + |m''|² ≤ 6 (4^N K₀)² (1 + |γ| + κ)^{-2N}
(1 + |ξ - γ|)^{2N}`. The bound does not depend on the Sobolev order.
Reconstruction: The paper does not state this; the Cauchy estimates on circles of radius one
and Peetre's inequality. -/
theorem lineFour_mellin_multiplier (η : PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽)
    (γ : ℝ) {κ K₀ : ℝ} {N : ℕ} (hκ : 0 ≤ κ)
    (hK : ∀ w : ℂ, |w.re| ≤ 2 →
      (1 + ‖w‖ + κ) ^ N * ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist η w g ∂μ𝔽‖ ≤ K₀) :
    ContDiff ℝ 2 (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ∧
    (∃ Binf, ∀ ξ, ‖lineMellin η φ ξ - lineMellin η φ γ‖ ≤ Binf ∧
      ‖deriv (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ξ‖ ≤ Binf ∧
      ‖iteratedDeriv 2 (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ξ‖ ≤ Binf) ∧
    ∀ ξ, ‖lineMellin η φ ξ - lineMellin η φ γ‖ ^ 2 +
      ‖deriv (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ξ‖ ^ 2 +
      ‖iteratedDeriv 2 (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ξ‖ ^ 2 ≤
        6 * (4 ^ N * K₀) ^ 2 / (1 + |γ| + κ) ^ (2 * N) * (1 + |ξ - γ|) ^ (2 * N) := by
  obtain ⟨hd, hq⟩ := spectralStripTest_mellin_iteratedDeriv η φ
  set f : ℂ → ℂ := fun w ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist η w g ∂μ𝔽 with hf
  have hd1 : Differentiable ℂ (deriv f) :=
    differentiableOn_univ.mp (hd.differentiableOn.deriv isOpen_univ)
  have hd2 : Differentiable ℂ (deriv (deriv f)) :=
    differentiableOn_univ.mp (hd1.differentiableOn.deriv isOpen_univ)
  have hK0 : 0 ≤ K₀ := (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)).trans
    (hK 0 (by simp))
  have hline (u : ℝ) : HasDerivAt (fun w : ℝ ↦ ((w : ℂ) * Complex.I)) Complex.I u := by
    simpa using ((hasDerivAt_id (u : ℂ)).mul_const Complex.I).comp_ofReal
  have hM (u : ℝ) : lineMellin η φ u = f ((u : ℂ) * Complex.I) := rfl
  have h1 (u : ℝ) : HasDerivAt (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ)
      (deriv f ((u : ℂ) * Complex.I) * Complex.I) u := by
    have := ((hd ((u : ℂ) * Complex.I)).hasDerivAt.comp u (hline u)).sub_const
      (lineMellin η φ γ)
    exact this
  have h2 (u : ℝ) : HasDerivAt (fun ξ : ℝ ↦ deriv f ((ξ : ℂ) * Complex.I) * Complex.I)
      (deriv (deriv f) ((u : ℂ) * Complex.I) * Complex.I * Complex.I) u := by
    have := ((hd1 ((u : ℂ) * Complex.I)).hasDerivAt.comp u (hline u)).mul_const Complex.I
    exact this
  have hc2 : Continuous fun u : ℝ ↦ deriv (deriv f) ((u : ℂ) * Complex.I) * Complex.I * Complex.I :=
    ((hd2.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      continuous_const).mul continuous_const
  obtain ⟨hC2, hD1, hD2⟩ := lineFour_contDiff_two_of_hasDerivAt h1 h2 hc2
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  -- Uniform bounds on the line.
  have hiq (q : ℕ) (u : ℝ) : ‖iteratedDeriv q f ((u : ℂ) * Complex.I)‖ ≤
      ∫ g, ‖φ.val g‖ * |L g| ^ q ∂μ𝔽 := by
    rw [hq q]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (ae_of_all _ fun g ↦ ?_)))
    simp only [norm_mul, lineTwo_twist_line, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I,
      mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  set B0 := ∫ g, ‖φ.val g‖ * |L g| ^ 0 ∂μ𝔽
  set B1 := ∫ g, ‖φ.val g‖ * |L g| ^ 1 ∂μ𝔽
  set B2 := ∫ g, ‖φ.val g‖ * |L g| ^ 2 ∂μ𝔽
  have hB0 : 0 ≤ B0 := integral_nonneg fun g ↦ by positivity
  have hB1 : 0 ≤ B1 := integral_nonneg fun g ↦ by positivity
  have hB2 : 0 ≤ B2 := integral_nonneg fun g ↦ by positivity
  have hf0 (u : ℝ) : ‖f ((u : ℂ) * Complex.I)‖ ≤ B0 := by
    have := hiq 0 u
    rwa [iteratedDeriv_zero] at this
  have hf1 (u : ℝ) : ‖deriv f ((u : ℂ) * Complex.I)‖ ≤ B1 := by
    have := hiq 1 u
    rwa [iteratedDeriv_one] at this
  have hf2 (u : ℝ) : ‖deriv (deriv f) ((u : ℂ) * Complex.I)‖ ≤ B2 := by
    have := hiq 2 u
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  refine ⟨hC2, ⟨2 * B0 + B1 + B2, fun ξ ↦ ⟨?_, ?_, ?_⟩⟩, fun ξ ↦ ?_⟩
  · rw [hM, hM]
    linarith [norm_sub_le (f ((ξ : ℂ) * Complex.I)) (f ((γ : ℂ) * Complex.I)), hf0 ξ, hf0 γ]
  · rw [hD1, norm_mul, Complex.norm_I, mul_one]
    linarith [hf1 ξ]
  · rw [hD2, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one]
    linarith [hf2 ξ]
  -- Decay through the Cauchy estimates.
  have hK1 := lineFour_cauchy_strip hd hκ (W := 1) (by norm_num at hK ⊢; exact hK)
  have hK2 := lineFour_cauchy_strip hd1 hκ (W := 0) (by norm_num at hK1 ⊢; exact hK1)
  set K' := 4 ^ N * K₀ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set D : ℝ → ℝ := fun u ↦ K' / (1 + |u| + κ) ^ N with hD
  have hline_norm (u : ℝ) : ‖(u : ℂ) * Complex.I‖ = |u| := by simp
  have hline_re (u : ℝ) : |((u : ℂ) * Complex.I).re| = 0 := by simp
  have hdec (u : ℝ) (A : ℝ) (hA : 0 ≤ A) (hAK : A ≤ K') (z : ℂ)
      (hz : (1 + |u| + κ) ^ N * ‖z‖ ≤ A) : ‖z‖ ≤ D u := by
    have hp : 0 < (1 + |u| + κ) ^ N := by positivity
    rw [hD, le_div_iff₀ hp, mul_comm]
    linarith
  have hd0 (u : ℝ) : ‖f ((u : ℂ) * Complex.I)‖ ≤ D u := by
    refine hdec u K₀ hK0 ?_ (f ((u : ℂ) * Complex.I)) ?_
    · rw [hK']; exact le_mul_of_one_le_left hK0 (one_le_pow₀ (by norm_num))
    · have := hK ((u : ℂ) * Complex.I) (by rw [hline_re]; norm_num)
      rwa [hline_norm] at this
  have hd1' (u : ℝ) : ‖deriv f ((u : ℂ) * Complex.I)‖ ≤ D u := by
    refine hdec u (2 ^ N * K₀) (by positivity) ?_ (deriv f ((u : ℂ) * Complex.I)) ?_
    · rw [hK']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) N) hK0
    · have := hK1 ((u : ℂ) * Complex.I) (by rw [hline_re]; norm_num)
      rwa [hline_norm] at this
  have hd2' (u : ℝ) : ‖deriv (deriv f) ((u : ℂ) * Complex.I)‖ ≤ D u := by
    refine hdec u (2 ^ N * (2 ^ N * K₀)) (by positivity) ?_
      (deriv (deriv f) ((u : ℂ) * Complex.I)) ?_
    · rw [hK', ← mul_assoc, ← mul_pow]; norm_num
    · have := hK2 ((u : ℂ) * Complex.I) (by rw [hline_re])
      rwa [hline_norm] at this
  -- Peetre's inequality.
  have hPu : D ξ ≤ K' / (1 + |γ| + κ) ^ N * (1 + |ξ - γ|) ^ N := by
    have hY : 0 < 1 + |γ| + κ := by positivity
    have hX : 0 < 1 + |ξ| + κ := by positivity
    have hp : 1 + |γ| + κ ≤ (1 + |ξ| + κ) * (1 + |ξ - γ|) := by
      have : |γ| ≤ |ξ| + |ξ - γ| := by
        calc |γ| = |ξ - (ξ - γ)| := by ring_nf
          _ ≤ |ξ| + |ξ - γ| := abs_sub _ _
      nlinarith [abs_nonneg (ξ - γ), abs_nonneg ξ]
    rw [hD, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hX _) (pow_pos hY _)]
    calc K' * (1 + |γ| + κ) ^ N ≤ K' * ((1 + |ξ| + κ) * (1 + |ξ - γ|)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY.le hp _) hK'0
      _ = K' * (1 + |ξ - γ|) ^ N * (1 + |ξ| + κ) ^ N := by rw [mul_pow]; ring
  have hPγ : D γ ≤ K' / (1 + |γ| + κ) ^ N * (1 + |ξ - γ|) ^ N := by
    rw [hD]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg (ξ - γ)]))
  set E := K' / (1 + |γ| + κ) ^ N * (1 + |ξ - γ|) ^ N with hE
  have hD0 (u : ℝ) : 0 ≤ D u := by rw [hD]; positivity
  have e1 : ‖lineMellin η φ ξ - lineMellin η φ γ‖ ≤ 2 * E := by
    rw [hM, hM]
    linarith [norm_sub_le (f ((ξ : ℂ) * Complex.I)) (f ((γ : ℂ) * Complex.I)), hd0 ξ, hd0 γ]
  have e2 : ‖deriv (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ξ‖ ≤ E := by
    rw [hD1, norm_mul, Complex.norm_I, mul_one]
    linarith [hd1' ξ]
  have e3 : ‖iteratedDeriv 2 (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ξ‖ ≤ E := by
    rw [hD2, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one]
    linarith [hd2' ξ]
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hsq : E ^ 2 = K' ^ 2 / (1 + |γ| + κ) ^ (2 * N) * (1 + |ξ - γ|) ^ (2 * N) := by
    rw [hE, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm N 2]
  calc _ ≤ (2 * E) ^ 2 + E ^ 2 + E ^ 2 := by
        gcongr
    _ = 6 * E ^ 2 := by ring
    _ = _ := by rw [hsq]; ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B3 of the backward direction of #7406, the row
bound). At width zero and order four, let `j` be a jet of type `ω` at the ordinate `γ` whose
lift `u = S_a x_j` is localized at `γ` with rate `θ ∈ (0, 1)`, and suppose that the Mellin
transform of the test for the type `ω` decays like `K₀ (1 + |w| + κ)^{-N}` on the strip
`|Re w| ≤ 2`. Then the row `‖f_j ∘ q‖ ‖G A(φ) u‖` of the geometric kernel is at most
`√(c π) · √(48 ∑ (k + 2)^{2N} θ^k) · 4^N K₀ (1 + |γ| + κ)^{-N} ‖u‖`. The projection `G` onto the
theta subspace moves `A(φ) u` at most as far as `A(φ) u - M(γ) u`, and that output is bounded by
`lineFour_apply_norm_sq_le_of_localized` with the multiplier `M - M(γ)`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
row bound of the scope note for #7406 (chunk B3), for every jet, simple or double. -/
theorem lineFour_row_le (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (φ : BruhatCompactSupport C𝔽) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (x : SpectralStripJetIndex χ a 0 4 → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (j : SpectralStripJetIndex χ a 0 4)
    (hloc : LineFourLocalized (χ j.val.1)
      ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val j.val.2.2.1 θ)
    {κ K₀ : ℝ} {N : ℕ} (hκ : 0 ≤ κ)
    (hK : ∀ w : ℂ, |w.re| ≤ 2 →
      (1 + ‖w‖ + κ) ^ N * ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ j.val.1) w g ∂μ𝔽‖ ≤ K₀) :
    ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
      ‖(globalThetaSobolev F a hI hs).starProjection
        (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ
          ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val)‖ ≤
      Real.sqrt ((lineTwoScalar F : ℝ) * Real.pi) *
        (Real.sqrt (48 * ∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k) *
          (4 ^ N * K₀) / (1 + |j.val.2.2.1| + κ) ^ N) *
        ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ := by
  obtain ⟨u, hu⟩ : ∃ u, u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val :=
    ⟨_, rfl⟩
  have huN : u ∈ (globalThetaSobolev F a hI hs)ᗮ :=
    hu ▸ ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).property
  rw [← hu]
  rw [← hu] at hloc
  obtain ⟨A, hA⟩ : ∃ A, A = hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ :=
    ⟨_, rfl⟩
  rw [← hA]
  obtain ⟨Mz, hMz⟩ : ∃ Mz, Mz = lineMellin (χ j.val.1) φ j.val.2.2.1 := ⟨_, rfl⟩
  let T : W₄ → W₄ := fun v ↦ A v - Mz • v
  have hTv (v : W₄) : T v = A v - Mz • v := rfl
  have hTc : Continuous T := (map_continuous A).sub (continuous_const_smul Mz)
  obtain ⟨hmC, ⟨Binf, hBinf⟩, hμ⟩ := lineFour_mellin_multiplier (χ j.val.1) φ j.val.2.2.1 hκ hK
  have hK0 : 0 ≤ K₀ := (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)).trans
    (hK 0 (by simp))
  have hY : 0 < 1 + |j.val.2.2.1| + κ := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun k ↦ by positivity
  have hTb := lineFour_apply_norm_sq_le_of_localized hθ0 hθ1 hloc T hTc hmC
    (B := 6 * (4 ^ N * K₀) ^ 2 / (1 + |j.val.2.2.1| + κ) ^ (2 * N)) (by positivity) hμ hBinf
    (fun ψ v hψ hv ↦ by
      rw [hTv, ← hMz]
      rw [hA]
      exact lineFour_output_profile hI hs φ (χ j.val.1) Mz hψ hv)
  rw [← hS] at hTb
  have hproj : ‖(globalThetaSobolev F a hI hs).starProjection (A u)‖ ≤ ‖T u‖ := by
    rw [hTv]
    exact lineFour_starProjection_le _ (A u) (Mz • u)
      ((globalThetaSobolev F a hI hs)ᗮ.smul_mem Mz huN)
  have hTu' : ‖T u‖ ≤ Real.sqrt (48 * S) * (4 ^ N * K₀) / (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖ := by
    have hR : 0 ≤ Real.sqrt (48 * S) * (4 ^ N * K₀) / (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖ := by positivity
    rw [← Real.sqrt_sq (norm_nonneg (T u)), ← Real.sqrt_sq hR]
    refine Real.sqrt_le_sqrt (hTb.trans (le_of_eq ?_))
    have hsq : (Real.sqrt (48 * S) * (4 ^ N * K₀) / (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖) ^ 2 =
        48 * S * (4 ^ N * K₀) ^ 2 / (1 + |j.val.2.2.1| + κ) ^ (2 * N) * ‖u‖ ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm N 2]
    rw [hsq]
    ring
  have hfn := lineFour_functional_norm_le a hα hI hs χ j (f j) (hf j)
  calc ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖(globalThetaSobolev F a hI hs).starProjection (A u)‖ ≤
        Real.sqrt ((lineTwoScalar F : ℝ) * Real.pi) *
          (Real.sqrt (48 * S) * (4 ^ N * K₀) / (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖) :=
        mul_le_mul hfn (hproj.trans hTu') (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Row

/-! ## B2, real part: cut-offs and hole filling -/

section HoleFilling

/-- The one-sided smooth step `y ↦ smoothTransition (1 - 4y)`, as a complex function: one for
`y ≤ 0`, zero for `y ≥ 1/4` (the step of the cut-offs of #7406). -/
def lineFourStep (y : ℝ) : ℂ := ((Real.smoothTransition (1 - 4 * y) : ℝ) : ℂ)

/-- The step `lineFourStep` is `C²`. -/
theorem lineFourStep_contDiff : ContDiff ℝ 2 lineFourStep :=
  Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff (n := 2)).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The step `lineFourStep` is identically one near every `y < 0`. -/
theorem lineFourStep_eventually_one {y : ℝ} (hy : y < 0) :
    lineFourStep =ᶠ[𝓝 y] fun _ ↦ 1 := by
  filter_upwards [Iio_mem_nhds hy] with z hz
  rw [lineFourStep, Real.smoothTransition.one_of_one_le (by rw [mem_Iio] at hz; linarith)]
  simp

/-- The step `lineFourStep` is identically zero near every `y > 1/4`. -/
theorem lineFourStep_eventually_zero {y : ℝ} (hy : 1 / 4 < y) :
    lineFourStep =ᶠ[𝓝 y] fun _ ↦ 0 := by
  filter_upwards [Ioi_mem_nhds hy] with z hz
  rw [lineFourStep, Real.smoothTransition.zero_of_nonpos (by rw [mem_Ioi] at hz; linarith)]
  simp

/-- The step `lineFourStep` and its first two derivatives are bounded. -/
theorem lineFourStep_bound : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ y, ‖lineFourStep y‖ ≤ B₀ ∧
    ‖deriv lineFourStep y‖ ≤ B₀ ∧ ‖iteratedDeriv 2 lineFourStep y‖ ≤ B₀ := by
  obtain ⟨-, c1, c2, -, -⟩ := lineFour_contDiff_two_facts lineFourStep_contDiff
  have hloc (y : ℝ) (hy : 1 < |y|) : lineFourStep =ᶠ[𝓝 y] fun _ ↦ lineFourStep y := by
    rcases lt_abs.mp hy with hy | hy
    · have h := lineFourStep_eventually_zero (by linarith : 1 / 4 < y)
      rw [h.eq_of_nhds]
      exact h
    · have h := lineFourStep_eventually_one (by linarith : y < 0)
      rw [h.eq_of_nhds]
      exact h
  have hs1 : HasCompactSupport (deriv lineFourStep) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 1) fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hy
    rw [(hloc y hy).deriv_eq]
    simp
  have hs2 : HasCompactSupport (iteratedDeriv 2 lineFourStep) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 1) fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hy
    rw [(hloc y hy).iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  obtain ⟨b1, hb1⟩ := c1.bounded_above_of_compact_support hs1
  obtain ⟨b2, hb2⟩ := c2.bounded_above_of_compact_support hs2
  have hb1' : 0 ≤ b1 := (norm_nonneg _).trans (hb1 0)
  have hb2' : 0 ≤ b2 := (norm_nonneg _).trans (hb2 0)
  refine ⟨1 + b1 + b2, by positivity, fun y ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [lineFourStep, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    linarith [Real.smoothTransition.le_one (1 - 4 * y)]
  · linarith [hb1 y]
  · linarith [hb2 y]

/-- The cut-offs: for every centre `γ` and radius `R ≥ 0` a `C²` function `η` that is one near
the points at distance less than `R + 1/2` from `γ` and zero near those at distance more than
`R + 3/4`, with `η, 1 - η` and their first two derivatives bounded by a constant `B` independent
of `γ` and `R`. -/
private theorem lineFour_cutoff : ∃ B : ℝ, 1 ≤ B ∧ ∀ γ R : ℝ, 0 ≤ R → ∃ η : ℝ → ℂ,
    ContDiff ℝ 2 η ∧ ContDiff ℝ 2 (fun ξ ↦ 1 - η ξ) ∧
    (∀ ξ, ‖η ξ‖ ≤ B ∧ ‖deriv η ξ‖ ≤ B ∧ ‖iteratedDeriv 2 η ξ‖ ≤ B) ∧
    (∀ ξ, ‖1 - η ξ‖ ≤ B ∧ ‖deriv (fun ξ ↦ 1 - η ξ) ξ‖ ≤ B ∧
      ‖iteratedDeriv 2 (fun ξ ↦ 1 - η ξ) ξ‖ ≤ B) ∧
    (∀ ξ, |ξ - γ| < R + 1 / 2 → η =ᶠ[𝓝 ξ] fun _ ↦ 1) ∧
    (∀ ξ, R + 3 / 4 < |ξ - γ| → η =ᶠ[𝓝 ξ] fun _ ↦ 0) := by
  obtain ⟨B₀, hB₀, hB⟩ := lineFourStep_bound
  obtain ⟨-, -, sc2, sd0, sd1⟩ := lineFour_contDiff_two_facts lineFourStep_contDiff
  refine ⟨2 * B₀ + 2, by linarith, fun γ R hR ↦ ?_⟩
  set η : ℝ → ℂ := fun ξ ↦ lineFourStep (ξ - γ - R - 1 / 2) + lineFourStep (-(ξ - γ) - R - 1 / 2) - 1
    with hη
  have ha (ξ : ℝ) : HasDerivAt (fun ξ : ℝ ↦ ξ - γ - R - 1 / 2) 1 ξ := by
    simpa using ((hasDerivAt_id ξ).sub_const γ).sub_const R |>.sub_const (1 / 2)
  have hb (ξ : ℝ) : HasDerivAt (fun ξ : ℝ ↦ -(ξ - γ) - R - 1 / 2) (-1) ξ := by
    simpa using (((hasDerivAt_id ξ).sub_const γ).neg.sub_const R).sub_const (1 / 2)
  have h1 (ξ : ℝ) : HasDerivAt η (deriv lineFourStep (ξ - γ - R - 1 / 2) -
      deriv lineFourStep (-(ξ - γ) - R - 1 / 2)) ξ := by
    have := (((sd0 _).scomp ξ (ha ξ)).add ((sd0 _).scomp ξ (hb ξ))).sub_const 1
    simp only [one_smul, neg_smul] at this
    rw [← sub_eq_add_neg] at this
    exact this
  have h2 (ξ : ℝ) : HasDerivAt (fun ξ ↦ deriv lineFourStep (ξ - γ - R - 1 / 2) -
      deriv lineFourStep (-(ξ - γ) - R - 1 / 2)) (iteratedDeriv 2 lineFourStep (ξ - γ - R - 1 / 2) +
      iteratedDeriv 2 lineFourStep (-(ξ - γ) - R - 1 / 2)) ξ := by
    have := ((sd1 _).scomp ξ (ha ξ)).sub ((sd1 _).scomp ξ (hb ξ))
    simp only [one_smul, neg_smul, sub_neg_eq_add] at this
    exact this
  have hc2 : Continuous fun ξ ↦ iteratedDeriv 2 lineFourStep (ξ - γ - R - 1 / 2) +
      iteratedDeriv 2 lineFourStep (-(ξ - γ) - R - 1 / 2) := by fun_prop
  obtain ⟨hC, hD1, hD2⟩ := lineFour_contDiff_two_of_hasDerivAt h1 h2 hc2
  have h1' (ξ : ℝ) : HasDerivAt (fun ξ ↦ 1 - η ξ) (-(deriv lineFourStep (ξ - γ - R - 1 / 2) -
      deriv lineFourStep (-(ξ - γ) - R - 1 / 2))) ξ := by
    have := (h1 ξ).const_sub 1
    exact this
  have h2' (ξ : ℝ) : HasDerivAt (fun ξ ↦ -(deriv lineFourStep (ξ - γ - R - 1 / 2) -
      deriv lineFourStep (-(ξ - γ) - R - 1 / 2))) (-(iteratedDeriv 2 lineFourStep (ξ - γ - R - 1 / 2) +
      iteratedDeriv 2 lineFourStep (-(ξ - γ) - R - 1 / 2))) ξ := (h2 ξ).neg
  obtain ⟨hC', hD1', hD2'⟩ := lineFour_contDiff_two_of_hasDerivAt h1' h2' hc2.neg
  refine ⟨η, hC, hC', fun ξ ↦ ⟨?_, ?_, ?_⟩, fun ξ ↦ ⟨?_, ?_, ?_⟩, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · calc ‖η ξ‖ ≤ ‖lineFourStep (ξ - γ - R - 1 / 2)‖ + ‖lineFourStep (-(ξ - γ) - R - 1 / 2)‖ + 1 := by
          simp only [hη]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          exact add_le_add_left (norm_add_le _ _) 1
      _ ≤ _ := by linarith [(hB (ξ - γ - R - 1 / 2)).1, (hB (-(ξ - γ) - R - 1 / 2)).1]
  · rw [hD1]
    exact (norm_sub_le _ _).trans (by
      linarith [(hB (ξ - γ - R - 1 / 2)).2.1, (hB (-(ξ - γ) - R - 1 / 2)).2.1])
  · rw [hD2]
    exact (norm_add_le _ _).trans (by
      linarith [(hB (ξ - γ - R - 1 / 2)).2.2, (hB (-(ξ - γ) - R - 1 / 2)).2.2])
  · calc ‖1 - η ξ‖ = ‖2 - lineFourStep (ξ - γ - R - 1 / 2) -
          lineFourStep (-(ξ - γ) - R - 1 / 2)‖ := by
          simp only [hη]; ring_nf
      _ ≤ 2 + ‖lineFourStep (ξ - γ - R - 1 / 2)‖ + ‖lineFourStep (-(ξ - γ) - R - 1 / 2)‖ := by
          refine (norm_sub_le _ _).trans ?_
          refine add_le_add_left ((norm_sub_le _ _).trans ?_) _
          rw [show ‖(2 : ℂ)‖ = 2 by simp]
      _ ≤ _ := by linarith [(hB (ξ - γ - R - 1 / 2)).1, (hB (-(ξ - γ) - R - 1 / 2)).1]
  · rw [hD1', norm_neg]
    exact (norm_sub_le _ _).trans (by
      linarith [(hB (ξ - γ - R - 1 / 2)).2.1, (hB (-(ξ - γ) - R - 1 / 2)).2.1])
  · rw [hD2', norm_neg]
    exact (norm_add_le _ _).trans (by
      linarith [(hB (ξ - γ - R - 1 / 2)).2.2, (hB (-(ξ - γ) - R - 1 / 2)).2.2])
  · have hA : ξ - γ - R - 1 / 2 < 0 := by linarith [le_abs_self (ξ - γ)]
    have hB' : -(ξ - γ) - R - 1 / 2 < 0 := by linarith [neg_abs_le (ξ - γ)]
    have e1 := ((ha ξ).continuousAt.tendsto).eventually (lineFourStep_eventually_one hA)
    have e2 := ((hb ξ).continuousAt.tendsto).eventually (lineFourStep_eventually_one hB')
    filter_upwards [e1, e2] with ζ h1 h2
    simp only [hη, h1, h2]
    ring
  · rcases lt_abs.mp hξ with h | h
    · have hA : 1 / 4 < ξ - γ - R - 1 / 2 := by linarith
      have hB' : -(ξ - γ) - R - 1 / 2 < 0 := by linarith
      have e1 := ((ha ξ).continuousAt.tendsto).eventually (lineFourStep_eventually_zero hA)
      have e2 := ((hb ξ).continuousAt.tendsto).eventually (lineFourStep_eventually_one hB')
      filter_upwards [e1, e2] with ζ h1 h2
      simp only [hη, h1, h2]
      ring
    · have hA : ξ - γ - R - 1 / 2 < 0 := by linarith
      have hB' : 1 / 4 < -(ξ - γ) - R - 1 / 2 := by linarith
      have e1 := ((ha ξ).continuousAt.tendsto).eventually (lineFourStep_eventually_one hA)
      have e2 := ((hb ξ).continuousAt.tendsto).eventually (lineFourStep_eventually_zero hB')
      filter_upwards [e1, e2] with ζ h1 h2
      simp only [hη, h1, h2]
      ring

/-- The energy density only depends on the germ. -/
private theorem lineFourDensity_congr {f g : ℝ → ℂ} {ξ : ℝ} (h : f =ᶠ[𝓝 ξ] g) :
    lineFourDensity f ξ = lineFourDensity g ξ := by
  unfold lineFourDensity
  rw [h.eq_of_nhds, h.deriv_eq, h.iteratedDeriv_eq 2]

private theorem lineFourDensity_zero (ξ : ℝ) : lineFourDensity (fun _ ↦ (0 : ℂ)) ξ = 0 := by
  unfold lineFourDensity
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp

/-- One step of hole filling. Let `η` be a cut-off that is one near the points at distance less
than `R + 1/2` from `γ` and zero near those at distance more than `R + 3/4`, bounded by `B` with
`1 - η` and the first two derivatives. Then, with `C = 48 B² + 1` and `T` the tails of an
admissible profile `ψ`, `(2 + C) T(R + 1) ≤ C T(R) + |Q(ηψ) - Q(ψ) - Q((1 - η)ψ)|`. -/
private theorem lineFour_hole_step {ψ : ℝ → ℂ} (hψ : LineFourAdmissible ψ) {η : ℝ → ℂ}
    {B γ R : ℝ} (hηC : ContDiff ℝ 2 η) (h1ηC : ContDiff ℝ 2 (fun ξ ↦ 1 - η ξ))
    (hηB : ∀ ξ, ‖η ξ‖ ≤ B ∧ ‖deriv η ξ‖ ≤ B ∧ ‖iteratedDeriv 2 η ξ‖ ≤ B)
    (h1ηB : ∀ ξ, ‖1 - η ξ‖ ≤ B ∧ ‖deriv (fun ξ ↦ 1 - η ξ) ξ‖ ≤ B ∧
      ‖iteratedDeriv 2 (fun ξ ↦ 1 - η ξ) ξ‖ ≤ B)
    (hin : ∀ ξ, |ξ - γ| < R + 1 / 2 → η =ᶠ[𝓝 ξ] fun _ ↦ 1)
    (hout : ∀ ξ, R + 3 / 4 < |ξ - γ| → η =ᶠ[𝓝 ξ] fun _ ↦ 0) :
    (2 + (48 * B ^ 2 + 1)) * lineFourTail ψ γ (R + 1) ≤
      (48 * B ^ 2 + 1) * lineFourTail ψ γ R +
        |lineFourEnergy (fun ξ ↦ η ξ * ψ ξ) - lineFourEnergy ψ -
          lineFourEnergy (fun ξ ↦ (1 - η ξ) * ψ ξ)| := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hηB 0).1
  obtain ⟨ad1, pt1⟩ := lineFour_admissible_mul hηC hηB hψ
  obtain ⟨ad2, pt2⟩ := lineFour_admissible_mul h1ηC h1ηB hψ
  have i0 := (lineFourDensity_integrable hψ).1
  have i1 := (lineFourDensity_integrable ad1).1
  have i2 := (lineFourDensity_integrable ad2).1
  set C : ℝ := 48 * B ^ 2 + 1 with hC
  set D : ℝ → ℝ := fun ξ ↦ lineFourDensity (fun ξ ↦ η ξ * ψ ξ) ξ - lineFourDensity ψ ξ -
    lineFourDensity (fun ξ ↦ (1 - η ξ) * ψ ξ) ξ with hD
  have hDi : Integrable D := (i1.sub i0).sub i2
  have hDint : ∫ ξ, D ξ = lineFourEnergy (fun ξ ↦ η ξ * ψ ξ) - lineFourEnergy ψ -
      lineFourEnergy (fun ξ ↦ (1 - η ξ) * ψ ξ) := by
    have hA : Integrable (fun ξ ↦ lineFourDensity (fun ξ ↦ η ξ * ψ ξ) ξ - lineFourDensity ψ ξ) :=
      i1.sub i0
    simp only [hD, lineFourEnergy]
    rw [integral_sub hA i2, integral_sub i1 i0]
  have hti (R' : ℝ) := lineFourTail_integrable hψ γ R'
  let ind : ℝ → ℝ → ℝ := fun R' ξ ↦ {ξ : ℝ | R' ≤ |ξ - γ|}.indicator (lineFourDensity ψ) ξ
  have hindi (R' : ℝ) : Integrable (ind R') := hti R'
  have hindT (R' : ℝ) : ∫ ξ, ind R' ξ = lineFourTail ψ γ R' := rfl
  -- The pointwise bound `|D| ≤ C e(ψ)`.
  have hμ (m : ℝ → ℂ) (hm : ∀ ξ, ‖m ξ‖ ≤ B ∧ ‖deriv m ξ‖ ≤ B ∧ ‖iteratedDeriv 2 m ξ‖ ≤ B)
      (ξ : ℝ) : 8 * (‖m ξ‖ ^ 2 + ‖deriv m ξ‖ ^ 2 + ‖iteratedDeriv 2 m ξ‖ ^ 2) ≤ 24 * B ^ 2 := by
    obtain ⟨h0, h1, h2⟩ := hm ξ
    nlinarith [norm_nonneg (m ξ), norm_nonneg (deriv m ξ), norm_nonneg (iteratedDeriv 2 m ξ)]
  have hDbound (ξ : ℝ) : |D ξ| ≤ C * lineFourDensity ψ ξ := by
    have e0 := lineFourDensity_nonneg ψ ξ
    have e1 := lineFourDensity_nonneg (fun ξ ↦ η ξ * ψ ξ) ξ
    have e2 := lineFourDensity_nonneg (fun ξ ↦ (1 - η ξ) * ψ ξ) ξ
    have b1 := (pt1 ξ).trans (mul_le_mul_of_nonneg_right (hμ η hηB ξ) e0)
    have b2 := (pt2 ξ).trans (mul_le_mul_of_nonneg_right (hμ (fun ξ ↦ 1 - η ξ) h1ηB ξ) e0)
    rw [abs_le]
    constructor <;> simp only [hD, hC] <;> nlinarith
  -- The pointwise lower bound for `-D`.
  have hpt (ξ : ℝ) : 2 * ind (R + 1) ξ - C * (ind R ξ - ind (R + 1) ξ) ≤ -D ξ := by
    have e0 := lineFourDensity_nonneg ψ ξ
    have hC0 : 0 ≤ C := by positivity
    by_cases h1 : |ξ - γ| < R + 1 / 2
    · have hev1 : (fun ξ ↦ η ξ * ψ ξ) =ᶠ[𝓝 ξ] ψ := by
        filter_upwards [hin ξ h1] with ζ hζ; rw [hζ, one_mul]
      have hev2 : (fun ξ ↦ (1 - η ξ) * ψ ξ) =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
        filter_upwards [hin ξ h1] with ζ hζ; rw [hζ, sub_self, zero_mul]
      have hD0 : D ξ = 0 := by
        simp only [hD]
        rw [lineFourDensity_congr hev1, lineFourDensity_congr hev2, lineFourDensity_zero]
        ring
      have hi1 : ind (R + 1) ξ = 0 := Set.indicator_of_notMem (by
        simp only [Set.mem_ofPred_eq, not_le]; linarith) _
      have hi0 : 0 ≤ ind R ξ := Set.indicator_nonneg (fun ξ _ ↦ lineFourDensity_nonneg ψ ξ) ξ
      rw [hD0, hi1]
      nlinarith
    · by_cases h2 : R + 1 ≤ |ξ - γ|
      · have h3 : R + 3 / 4 < |ξ - γ| := by linarith
        have hev1 : (fun ξ ↦ η ξ * ψ ξ) =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
          filter_upwards [hout ξ h3] with ζ hζ; rw [hζ, zero_mul]
        have hev2 : (fun ξ ↦ (1 - η ξ) * ψ ξ) =ᶠ[𝓝 ξ] ψ := by
          filter_upwards [hout ξ h3] with ζ hζ; rw [hζ, sub_zero, one_mul]
        have hD0 : D ξ = -2 * lineFourDensity ψ ξ := by
          simp only [hD]
          rw [lineFourDensity_congr hev1, lineFourDensity_congr hev2, lineFourDensity_zero]
          ring
        have hi1 : ind (R + 1) ξ = lineFourDensity ψ ξ := Set.indicator_of_mem h2 _
        have hi0 : ind R ξ = lineFourDensity ψ ξ := Set.indicator_of_mem (show R ≤ |ξ - γ| by
          linarith) _
        rw [hD0, hi1, hi0]
        ring_nf
        rfl
      · push Not at h1 h2
        have hi1 : ind (R + 1) ξ = 0 := Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq, not_le]; exact h2) _
        have hi0 : ind R ξ = lineFourDensity ψ ξ := Set.indicator_of_mem (show R ≤ |ξ - γ| by
          linarith) _
        rw [hi1, hi0]
        have := hDbound ξ
        rw [abs_le] at this
        linarith
  have ha : Integrable (fun ξ ↦ 2 * ind (R + 1) ξ) := (hindi (R + 1)).const_mul 2
  have hc : Integrable (fun ξ ↦ ind R ξ - ind (R + 1) ξ) := (hindi R).sub (hindi (R + 1))
  have hb : Integrable (fun ξ ↦ C * (ind R ξ - ind (R + 1) ξ)) := hc.const_mul C
  have hlhs : Integrable (fun ξ ↦ 2 * ind (R + 1) ξ - C * (ind R ξ - ind (R + 1) ξ)) := ha.sub hb
  have hnegD : Integrable (fun ξ ↦ -D ξ) := hDi.neg
  have hint := integral_mono hlhs hnegD hpt
  rw [integral_neg, hDint] at hint
  have hcalc : ∫ ξ, (2 * ind (R + 1) ξ - C * (ind R ξ - ind (R + 1) ξ)) =
      2 * lineFourTail ψ γ (R + 1) - C * (lineFourTail ψ γ R - lineFourTail ψ γ (R + 1)) := by
    rw [integral_sub ha hb, integral_const_mul, integral_const_mul,
      integral_sub (hindi R) (hindi (R + 1)), hindT, hindT]
  rw [hcalc] at hint
  have habs := neg_le_abs (lineFourEnergy (fun ξ ↦ η ξ * ψ ξ) - lineFourEnergy ψ -
    lineFourEnergy (fun ξ ↦ (1 - η ξ) * ψ ξ))
  linarith

/-- Iterating the hole-filling step: if `(2 + C) T(R + 1) ≤ C T(R) + δ_R` for every `R`, then
`T(k) ≤ θ^k T(0) + ∑_{R < k} δ_R` with `θ = C / (2 + C)`. -/
private theorem lineFour_tail_iterate {T δ : ℕ → ℝ} {C Q : ℝ} (hC : 0 < C) (hδ : ∀ R, 0 ≤ δ R)
    (hT0 : T 0 ≤ Q) (hstep : ∀ R : ℕ, (2 + C) * T (R + 1) ≤ C * T R + δ R) :
    ∀ k : ℕ, T k ≤ (C / (2 + C)) ^ k * Q + ∑ R ∈ Finset.range k, δ R := by
  have hθ0 : 0 ≤ C / (2 + C) := by positivity
  have hθ1 : C / (2 + C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  intro k
  induction k with
  | zero => simpa using hT0
  | succ k ih =>
    have h2C : 0 < 2 + C := by positivity
    have hs := hstep k
    have hT : T (k + 1) ≤ C / (2 + C) * T k + δ k / (2 + C) := by
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h2C]
      linarith
    have hδk : δ k / (2 + C) ≤ δ k := div_le_self (hδ k) (by linarith)
    have hsum0 : 0 ≤ ∑ R ∈ Finset.range k, δ R := Finset.sum_nonneg fun R _ ↦ hδ R
    calc T (k + 1) ≤ C / (2 + C) * T k + δ k / (2 + C) := hT
      _ ≤ C / (2 + C) * ((C / (2 + C)) ^ k * Q + ∑ R ∈ Finset.range k, δ R) + δ k :=
          add_le_add (mul_le_mul_of_nonneg_left ih hθ0) hδk
      _ ≤ (C / (2 + C)) ^ (k + 1) * Q + ∑ R ∈ Finset.range (k + 1), δ R := by
          rw [Finset.sum_range_succ, pow_succ]
          nlinarith [mul_le_of_le_one_left hsum0 hθ1]

end HoleFilling

/-! ## B2: the Riesz vectors at order four have admissible profiles -/

section Kernel

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Sobolev weight on the frequency line at width zero
and order four). The weight `(1 + τ²)⁻²`, as a complex function: the inverse of
`intervalSobolevDensity (-0) 0 4 τ = (1 + τ²)²` (`stripSpacing_line_density_four`).
Reconstruction: The paper does not use it; the kernels `lineFourKer` are its Fourier integrals. -/
def lineFourWeight (τ : ℝ) : ℂ := ((((1 + τ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Gram kernel of the jets on the line at width zero and
order four). The kernel `k_j(x) = ∫ (iτ)^j (1 + τ²)⁻² e^{ixτ} dτ`: `k₀` is the Bessel kernel of
order two, `(π/2) (1 + |x|) e^{-|x|}`, and for `j ≤ 2`, `k_j` is its derivative of order `j`
(`lineFourKer_hasDerivAt`, `lineFourKer_one`, `lineFourKer_two`).
Reconstruction: The paper does not use it; at order four the coordinates of the Riesz vectors of
the jets on the line are these kernels at the differences of the ordinates, up to constant
factors. -/
def lineFourKer (j : ℕ) (x : ℝ) : ℂ :=
  ∫ τ : ℝ, (Complex.I * (τ : ℂ)) ^ j * lineFourWeight τ * Complex.exp (↑(x * τ) * Complex.I)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Sobolev weight at width zero and order four). For
`j ≤ 2`, `|(iτ)^j (1 + τ²)⁻²| ≤ (1 + τ²)⁻¹`.
Reconstruction: The paper does not state this; `|τ|^j ≤ 1 + τ²` for `j ≤ 2`. -/
theorem lineFourWeight_norm_le (j : ℕ) (hj : j ≤ 2) (τ : ℝ) :
    ‖(Complex.I * (τ : ℂ)) ^ j * lineFourWeight τ‖ ≤ (1 + τ ^ 2)⁻¹ := by
  have hp : 0 < 1 + τ ^ 2 := by positivity
  have e : ‖(Complex.I * (τ : ℂ)) ^ j * lineFourWeight τ‖ = |τ| ^ j * ((1 + τ ^ 2) ^ 2)⁻¹ := by
    simp only [lineFourWeight, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ((1 + τ ^ 2) ^ 2)⁻¹)]
  rw [e]
  have hτ : |τ| ^ j ≤ 1 + τ ^ 2 := by
    interval_cases j
    · simp; positivity
    · simp only [pow_one]
      nlinarith [abs_nonneg τ, sq_abs τ, sq_nonneg (|τ| - 1)]
    · rw [sq_abs]; linarith
  calc |τ| ^ j * ((1 + τ ^ 2) ^ 2)⁻¹ ≤ (1 + τ ^ 2) * ((1 + τ ^ 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hτ (by positivity)
    _ = (1 + τ ^ 2)⁻¹ := by field_simp

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Sobolev weight at width zero and order four). For
`j ≤ 2`, `(iτ)^j (1 + τ²)⁻²` is integrable.
Reconstruction: The paper does not state this; it is dominated by `(1 + τ²)⁻¹`
(`lineFourWeight_norm_le`). -/
theorem lineFourWeight_integrable (j : ℕ) (hj : j ≤ 2) :
    Integrable (fun τ : ℝ ↦ (Complex.I * (τ : ℂ)) ^ j * lineFourWeight τ) :=
  integrable_inv_one_add_sq.mono' (by unfold lineFourWeight; fun_prop)
    (ae_of_all _ fun τ ↦ lineFourWeight_norm_le j hj τ)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Gram kernel at width zero and order four). For
`j ≤ 1`, `lineFourKer j` has derivative `lineFourKer (j + 1)` at every point.
Reconstruction: The paper does not state this; it is differentiation under the integral sign,
with the integrable bound `(1 + τ²)⁻¹` (`lineFourWeight_norm_le`). -/
theorem lineFourKer_hasDerivAt (j : ℕ) (hj : j ≤ 1) (x : ℝ) :
    HasDerivAt (lineFourKer j) (lineFourKer (j + 1) x) x := by
  set H : ℝ → ℂ := fun τ : ℝ ↦ (Complex.I * (τ : ℂ)) ^ j * lineFourWeight τ with hH
  have hHi : Integrable H := lineFourWeight_integrable j (by omega)
  have hH1 : Integrable (fun τ : ℝ ↦ (Complex.I * (τ : ℂ)) ^ (j + 1) * lineFourWeight τ) :=
    lineFourWeight_integrable (j + 1) (by omega)
  have hderiv (τ y : ℝ) : HasDerivAt (fun y : ℝ ↦ H τ * Complex.exp (↑(y * τ) * Complex.I))
      ((Complex.I * (τ : ℂ)) ^ (j + 1) * lineFourWeight τ * Complex.exp (↑(y * τ) * Complex.I)) y := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (↑(y * τ) : ℂ) * Complex.I) ((τ : ℂ) * Complex.I) y := by
      have := ((hasDerivAt_id y).mul_const τ).ofReal_comp.mul_const Complex.I
      simpa using this
    have := (h1.cexp).const_mul (H τ)
    convert this using 1
    simp only [hH, pow_succ]
    ring
  have hmeas : ∀ y : ℝ, AEStronglyMeasurable (fun τ ↦ H τ * Complex.exp (↑(y * τ) * Complex.I)) :=
    fun y ↦ hHi.aestronglyMeasurable.mul (by fun_prop)
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (y : ℝ) (τ : ℝ) ↦ H τ * Complex.exp (↑(y * τ) * Complex.I))
    (F' := fun (y : ℝ) (τ : ℝ) ↦ (Complex.I * (τ : ℂ)) ^ (j + 1) * lineFourWeight τ *
      Complex.exp (↑(y * τ) * Complex.I)) (x₀ := x)
    (bound := fun τ : ℝ ↦ (1 + τ ^ 2)⁻¹) Filter.univ_mem (Eventually.of_forall hmeas)
    (hHi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun τ ↦ by
      rw [Complex.norm_exp_ofReal_mul_I]))
    (hH1.aestronglyMeasurable.mul (by fun_prop))
    (ae_of_all _ fun τ y _ ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lineFourWeight_norm_le (j + 1) (by omega) τ)
    integrable_inv_one_add_sq (ae_of_all _ fun τ y _ ↦ hderiv τ y)
  exact h

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Gram kernel at width zero and order four). For
`j ≤ 2`, `lineFourKer j` is continuous.
Reconstruction: The paper does not state this; it is continuity of a parametric integral with
the integrable bound `(1 + τ²)⁻¹` (`lineFourWeight_norm_le`). -/
theorem lineFourKer_continuous (j : ℕ) (hj : j ≤ 2) : Continuous (lineFourKer j) := by
  unfold lineFourKer
  refine continuous_of_dominated (bound := fun τ : ℝ ↦ (1 + τ ^ 2)⁻¹)
    (fun y ↦ (lineFourWeight_integrable j hj).aestronglyMeasurable.mul (by fun_prop))
    (fun y ↦ ae_of_all _ fun τ ↦ ?_) integrable_inv_one_add_sq
    (ae_of_all _ fun τ ↦ by fun_prop)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact lineFourWeight_norm_le j hj τ

private theorem lineFourKer_norm_le (j : ℕ) (hj : j ≤ 2) (x : ℝ) :
    ‖lineFourKer j x‖ ≤ ∫ τ : ℝ, (1 + τ ^ 2)⁻¹ := by
  unfold lineFourKer
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun τ ↦ norm_nonneg _) integrable_inv_one_add_sq (ae_of_all _ fun τ ↦ ?_))
  simp only
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact lineFourWeight_norm_le j hj τ

/-- The kernel is the Bessel kernel of order two. -/
private theorem lineFourKer_zero (x : ℝ) : lineFourKer 0 x = (besselKernel 2 x : ℂ) := by
  rw [← besselKernel_fourier (by norm_num : (1 : ℝ) / 2 < 2) x]
  unfold lineFourKer lineFourWeight
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  simp only [pow_zero, one_mul, Real.rpow_two]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Gram kernel at width zero and order four).
`k₂ = k₀ - π e^{-|x|}`: `lineFourKer 2 x = lineFourKer 0 x - π e^{-|x|}`.
Reconstruction: The paper does not state this; `(iτ)² (1 + τ²)⁻² = (1 + τ²)⁻² - (1 + τ²)⁻¹`, and
`∫ (1 + τ²)⁻¹ e^{ixτ} dτ = π e^{-|x|}` (`integral_cexp_mul_inv_one_add_sq`). -/
theorem lineFourKer_two (x : ℝ) :
    lineFourKer 2 x = lineFourKer 0 x - ((Real.pi * Real.exp (-|x|) : ℝ) : ℂ) := by
  rw [← integral_cexp_mul_inv_one_add_sq x]
  unfold lineFourKer
  have hi0 := (lineFourWeight_integrable 0 (by norm_num)).mul_bdd (c := 1)
    (by fun_prop : AEStronglyMeasurable fun τ : ℝ ↦ Complex.exp (↑(x * τ) * Complex.I))
    (ae_of_all _ fun τ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hi1 : Integrable fun τ : ℝ ↦ Complex.exp (↑(x * τ) * Complex.I) *
      (((1 + τ ^ 2)⁻¹ : ℝ) : ℂ) :=
    integrable_inv_one_add_sq.ofReal.bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun τ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [← integral_sub hi0 hi1]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  have hp : (1 + τ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne'
  simp only [lineFourWeight, pow_zero, one_mul]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `|x| e^{-|x|} ≤ 2 e^{-|x|/2}`. -/
private theorem lineFour_abs_mul_exp_le (x : ℝ) :
    |x| * Real.exp (-|x|) ≤ 2 * Real.exp (-(2 * (1 / 4)) * |x|) := by
  have h1 : |x| ≤ 2 * Real.exp (|x| / 2) := by
    have := Real.add_one_le_exp (|x| / 2)
    linarith
  have h2 : Real.exp (|x| / 2) * Real.exp (-|x|) = Real.exp (-(2 * (1 / 4)) * |x|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| * Real.exp (-|x|) ≤ 2 * Real.exp (|x| / 2) * Real.exp (-|x|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * Real.exp (-(2 * (1 / 4)) * |x|) := by rw [mul_assoc, h2]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Gram kernel at width zero and order four).
`k₁(x) = -(π/2) x e^{-|x|}`: `lineFourKer 1 x = -(π/2) x e^{-|x|}`.
Reconstruction: The paper does not state this; `iτ (1 + τ²)⁻² = -(i/2) ((1 + τ²)⁻¹)'`, and an
integration by parts against `e^{ixτ}` reduces it to `∫ (1 + τ²)⁻¹ e^{ixτ} dτ = π e^{-|x|}`. -/
theorem lineFourKer_one (x : ℝ) :
    lineFourKer 1 x = -((Real.pi / 2 * x * Real.exp (-|x|) : ℝ) : ℂ) := by
  set h : ℝ → ℂ := fun τ ↦ ((1 : ℂ) + (τ : ℂ) ^ 2)⁻¹ with hh
  have hne (τ : ℝ) : (1 : ℂ) + (τ : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne'
  have hd (τ : ℝ) : HasDerivAt h (-(2 * (τ : ℂ)) / ((1 : ℂ) + (τ : ℂ) ^ 2) ^ 2) τ := by
    have hc : HasDerivAt (fun τ : ℝ ↦ (1 : ℂ) + (τ : ℂ) ^ 2) (2 * (τ : ℂ)) τ := by
      have := (((hasDerivAt_id τ).ofReal_comp).pow 2).const_add 1
      simpa using this
    exact hc.inv (hne τ)
  have hderiv : deriv h = fun τ : ℝ ↦ -(2 * (τ : ℂ)) / ((1 : ℂ) + (τ : ℂ) ^ 2) ^ 2 := by
    funext τ
    exact (hd τ).deriv
  have hhr (τ : ℝ) : h τ = (((1 + τ ^ 2)⁻¹ : ℝ) : ℂ) := by simp [hh]
  have hi : Integrable h := by
    refine integrable_inv_one_add_sq.ofReal.congr (ae_of_all _ fun τ ↦ ?_)
    rw [hhr]
    rfl
  have hi' : Integrable (deriv h) := by
    rw [hderiv]
    refine (integrable_inv_one_add_sq.const_mul 2).mono'
      (Continuous.aestronglyMeasurable (by
        refine Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ pow_ne_zero 2 (hne τ)))
      (ae_of_all _ fun τ ↦ ?_)
    have hp : 0 < 1 + τ ^ 2 := by positivity
    have e : ‖-(2 * (τ : ℂ)) / ((1 : ℂ) + (τ : ℂ) ^ 2) ^ 2‖ = 2 * |τ| / (1 + τ ^ 2) ^ 2 := by
      rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, show (1 : ℂ) + (τ : ℂ) ^ 2 = ((1 + τ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hp.le]
    rw [e, div_le_iff₀ (by positivity)]
    have : |τ| ≤ 1 + τ ^ 2 := by nlinarith [abs_nonneg τ, sq_abs τ, sq_nonneg (|τ| - 1)]
    calc 2 * |τ| ≤ 2 * (1 + τ ^ 2) := by linarith
      _ = 2 * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2 := by field_simp
  have hibp := integral_deriv_mul_cexp_neg (fun τ ↦ (hd τ).differentiableAt) hi hi' (-x)
  have hpi : ∫ ξ, h ξ * Complex.exp (↑(-(ξ * -x)) * Complex.I) =
      ((Real.pi * Real.exp (-|x|) : ℝ) : ℂ) := by
    rw [← integral_cexp_mul_inv_one_add_sq x]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [hhr, mul_neg, neg_neg]
    ring_nf
  rw [hpi] at hibp
  unfold lineFourKer
  have e (τ : ℝ) : (Complex.I * (τ : ℂ)) ^ 1 * lineFourWeight τ * Complex.exp (↑(x * τ) * Complex.I) =
      (-(Complex.I / 2)) * (deriv h τ * Complex.exp (↑(-(τ * -x)) * Complex.I)) := by
    rw [hderiv, lineFourWeight]
    have hp : (1 : ℂ) + (τ : ℂ) ^ 2 ≠ 0 := hne τ
    push_cast
    field_simp
  simp_rw [e]
  rw [integral_const_mul, hibp]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The kernel and its two derivatives are integrable. -/
private theorem lineFourKer_integrable (j : ℕ) (hj : j ≤ 2) : Integrable (lineFourKer j) := by
  have h0 : Integrable (lineFourKer 0) := by
    refine (integrable_besselKernel (by norm_num : (1 : ℝ) / 2 < 2)).ofReal.congr
      (ae_of_all _ fun x ↦ ?_)
    rw [lineFourKer_zero]
    rfl
  have hexp : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
    have := stripSpacing_integrable_exp_neg_abs (by norm_num : (0 : ℝ) < 1 / 2)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only
    congr 1
    ring
  interval_cases j
  · exact h0
  · refine ((stripSpacing_integrable_exp_neg_abs (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (Real.pi / 2 * 2)).mono' (lineFourKer_continuous 1 (by norm_num)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [lineFourKer_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2), mul_assoc,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (lineFour_abs_mul_exp_le x) (by positivity)
  · refine (h0.sub ((hexp.const_mul Real.pi).ofReal)).congr (ae_of_all _ fun x ↦ ?_)
    rw [lineFourKer_two]
    simp

end Kernel

/-! ## B2: finite combinations of Riesz vectors are profile vectors -/

section RieszProfile

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

/-- Sums of admissible profiles are admissible. -/
private theorem lineFour_admissible_add {ψ φ : ℝ → ℂ} (hψ : LineFourAdmissible ψ)
    (hφ : LineFourAdmissible φ) : LineFourAdmissible (fun ξ ↦ ψ ξ + φ ξ) := by
  obtain ⟨-, -, c2, d0, d1⟩ := lineFour_contDiff_two_facts hψ.1
  obtain ⟨-, -, c2', d0', d1'⟩ := lineFour_contDiff_two_facts hφ.1
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := lineFour_admissible_parts hψ
  obtain ⟨a0', a1', a2', b0', b1', b2'⟩ := lineFour_admissible_parts hφ
  exact (lineFour_admissible_of_hasDerivAt (ψ₁ := fun ξ ↦ deriv ψ ξ + deriv φ ξ)
    (ψ₂ := fun ξ ↦ iteratedDeriv 2 ψ ξ + iteratedDeriv 2 φ ξ)
    (fun x ↦ (d0 x).add (d0' x)) (fun x ↦ (d1 x).add (d1' x)) (c2.add c2') (a0.add a0')
    (a1.add a1') (a2.add a2') (b0.add b0') (b1.add b1') (b2.add b2')).1

/-- Constant multiples of admissible profiles are admissible. -/
private theorem lineFour_admissible_const_mul (a : ℂ) {ψ : ℝ → ℂ} (hψ : LineFourAdmissible ψ) :
    LineFourAdmissible (fun ξ ↦ a * ψ ξ) := by
  obtain ⟨-, -, c2, d0, d1⟩ := lineFour_contDiff_two_facts hψ.1
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := lineFour_admissible_parts hψ
  exact (lineFour_admissible_of_hasDerivAt (ψ₁ := fun ξ ↦ a * deriv ψ ξ)
    (ψ₂ := fun ξ ↦ a * iteratedDeriv 2 ψ ξ)
    (fun x ↦ (d0 x).const_mul a) (fun x ↦ (d1 x).const_mul a) (continuous_const.mul c2)
    (a0.const_mul a) (a1.const_mul a) (a2.const_mul a) (b0.const_mul a) (b1.const_mul a)
    (b2.const_mul a)).1

private theorem lineFour_admissible_zero : LineFourAdmissible (fun _ : ℝ ↦ (0 : ℂ)) :=
  (lineFour_admissible_of_hasDerivAt (ψ₁ := fun _ ↦ 0) (ψ₂ := fun _ ↦ 0)
    (fun x ↦ hasDerivAt_const x 0) (fun x ↦ hasDerivAt_const x 0) continuous_const
    (integrable_zero _ _ _) (integrable_zero _ _ _) (integrable_zero _ _ _)
    (MemLp.zero) (MemLp.zero) (MemLp.zero)).1

private theorem lineFour_profile_zero (η : PontryaginDual C𝔽) :
    LineFourHasProfile η (0 : W₄) (fun _ ↦ 0) := by
  have hac := lineTwo_ac (F := F) 0 4
  filter_upwards [hac.ae_le (Lp.coeFn_zero ℂ 2
    (intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-0) 0 4 false))] with y hy
  simp only [lineFourLogProfile, angularInvFourier, zero_mul, MeasureTheory.integral_zero,
    mul_zero]
  rw [hy]
  rfl

/-- The profile of the Riesz vector at `t`: `c · k(· - t)`, with `k` the Bessel kernel of order
two. -/
private def lineFourRieszProfile (F : Type*) [Field F] [NumberField F] (t ξ : ℝ) : ℂ :=
  ((lineTwoScalar F : ℝ) : ℂ) * lineFourKer 0 (ξ - t)

private theorem lineFourRieszProfile_admissible (t : ℝ) :
    LineFourAdmissible (lineFourRieszProfile F t) := by
  set c : ℂ := ((lineTwoScalar F : ℝ) : ℂ)
  have h1 (ξ : ℝ) : HasDerivAt (lineFourRieszProfile F t) (c * lineFourKer 1 (ξ - t)) ξ :=
    ((lineFourKer_hasDerivAt 0 (by norm_num) (ξ - t)).comp_sub_const ξ t).const_mul c
  have h2 (ξ : ℝ) : HasDerivAt (fun ξ ↦ c * lineFourKer 1 (ξ - t)) (c * lineFourKer 2 (ξ - t)) ξ :=
    ((lineFourKer_hasDerivAt 1 le_rfl (ξ - t)).comp_sub_const ξ t).const_mul c
  have hc2 : Continuous fun ξ ↦ c * lineFourKer 2 (ξ - t) :=
    continuous_const.mul ((lineFourKer_continuous 2 le_rfl).comp (continuous_id.sub continuous_const))
  have hi (j : ℕ) (hj : j ≤ 2) : Integrable (fun ξ ↦ c * lineFourKer j (ξ - t)) :=
    ((lineFourKer_integrable j hj).comp_sub_right t).const_mul c
  have hm (j : ℕ) (hj : j ≤ 2) : MemLp (fun ξ ↦ c * lineFourKer j (ξ - t)) 2 :=
    memLp_two_of_integrable_of_bound (hi j hj) (C := ‖c‖ * ∫ τ : ℝ, (1 + τ ^ 2)⁻¹)
      fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (lineFourKer_norm_le j hj _) (norm_nonneg _)
  exact (lineFour_admissible_of_hasDerivAt h1 h2 hc2 (hi 0 (by norm_num)) (hi 1 (by norm_num))
    (hi 2 le_rfl) (hm 0 (by norm_num)) (hm 1 (by norm_num)) (hm 2 le_rfl)).1

/-- The Riesz vector of the jet of order zero at `t`, at order four, has profile
`c · k(· - t)`. -/
private theorem lineFour_riesz_hasProfile (η : PontryaginDual C𝔽) (t : ℝ) :
    LineFourHasProfile η (lineSobRiesz (by norm_num : (1 : ℝ) < 4) η t) (lineFourRieszProfile F t) := by
  have hc : (lineTwoScalar F : ℝ) ≠ 0 := lineTwoScalar_pos.ne'
  have hGi : Integrable lineFourWeight := by
    simpa using lineFourWeight_integrable 0 (by norm_num)
  have hGc : Continuous lineFourWeight := by
    unfold lineFourWeight
    exact Complex.continuous_ofReal.comp (((continuous_const.add (continuous_pow 2)).pow 2).inv₀
      fun τ ↦ (pow_pos (by positivity : (0 : ℝ) < 1 + τ ^ 2) 2).ne')
  have hK : ∀ ξ, ∫ σ, lineFourWeight σ * Complex.exp (↑(ξ * σ) * Complex.I) = lineFourKer 0 ξ := by
    intro ξ
    unfold lineFourKer
    simp only [pow_zero, one_mul]
  have hKi : Integrable (fun ξ ↦ ∫ σ, lineFourWeight σ * Complex.exp (↑(ξ * σ) * Complex.I)) := by
    simp_rw [hK]
    exact lineFourKer_integrable 0 (by norm_num)
  have hprof (τ : ℝ) : lineFourLogProfile F (lineFourRieszProfile F t) τ =
      Complex.exp (↑(-t * τ) * Complex.I) * ((((1 + τ ^ 2) ^ ((4 : ℝ) / 2))⁻¹ : ℝ) : ℂ) := by
    have hinv := fourierInv_angular hGi hGc hKi τ
    simp_rw [hK] at hinv
    have hshift : ∫ ξ, lineFourKer 0 (ξ - t) * Complex.exp (↑(-(ξ * τ)) * Complex.I) =
        Complex.exp (↑(-t * τ) * Complex.I) *
          ∫ x, lineFourKer 0 x * Complex.exp (↑(-(x * τ)) * Complex.I) := by
      rw [← integral_const_mul]
      have := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun x ↦ Complex.exp (↑(-t * τ) * Complex.I) *
          (lineFourKer 0 x * Complex.exp (↑(-(x * τ)) * Complex.I))) t
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp only
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have h42 : (1 + τ ^ 2) ^ ((4 : ℝ) / 2) = (1 + τ ^ 2) ^ 2 := by
      rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    unfold lineFourLogProfile angularInvFourier lineFourRieszProfile
    simp_rw [mul_assoc ((lineTwoScalar F : ℝ) : ℂ)]
    rw [integral_const_mul, hshift, hinv, h42]
    unfold lineFourWeight
    have h2π : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hcC : ((lineTwoScalar F : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
    have hp : (1 + (τ : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne'
    push_cast
    field_simp
  filter_upwards [lineSobRiesz_ae_profile (by norm_num : (1 : ℝ) < 4) η t] with y hy
  rw [hy, hprof]

/-- A finite combination `∑_{s ∈ S} a_s R_s` of Riesz vectors has the admissible profile
`∑_s a_s c k(· - s)`. -/
private theorem lineFour_rieszSum_hasProfile (η : PontryaginDual C𝔽) (S : Finset ℝ) (a : ℝ → ℂ) :
    LineFourAdmissible (fun ξ ↦ ∑ s ∈ S, a s * lineFourRieszProfile F s ξ) ∧
    LineFourHasProfile η (∑ s ∈ S, a s • lineSobRiesz (by norm_num : (1 : ℝ) < 4) η s)
      (fun ξ ↦ ∑ s ∈ S, a s * lineFourRieszProfile F s ξ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨lineFour_admissible_zero, lineFour_profile_zero η⟩
  | insert b S hb ih =>
    obtain ⟨hadm, hprof⟩ := ih
    have hb1 := lineFour_admissible_const_mul (a b) (lineFourRieszProfile_admissible (F := F) b)
    have hb2 := lineFour_profile_smul (lineFour_riesz_hasProfile (F := F) η b) (a b)
    simp only [Finset.sum_insert hb]
    exact ⟨lineFour_admissible_add hb1 hadm,
      lineFour_profile_add (lineFour_admissible_parts hb1).1 (lineFour_admissible_parts hadm).1
        hb2 hprof⟩

end RieszProfile

/-! ## B2: the lift lies in the closed span of the Riesz vectors of its type -/

section Projection

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

/-- A vector orthogonal to every Riesz vector of order zero of `η` pairs to zero with the jets of
order zero and one of `η`, at every ordinate: its transform vanishes identically, hence so does
the derivative of the transform. -/
private theorem lineFour_jets_vanish_of_orthogonal (η : PontryaginDual C𝔽) {w : W₄}
    (hw : ∀ s : ℝ, ⟪lineSobRiesz (by norm_num : (1 : ℝ) < 4) η s, w⟫_ℂ = 0) (t : ℝ) (m : ℕ)
    (hm : m ≤ 1) : ∫ y, w y * spectralZeroJet η 0 t m y ∂μ𝔽 = 0 := by
  have h0 (s : ℝ) : ∫ y, w y * ((η y : ℂ) * Complex.exp (↑s * Complex.I * ↑(L y))) ∂μ𝔽 = 0 := by
    have := hw s
    rw [lineSobRiesz_inner] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [lineTwo_jet_eq]
    congr 3
    push_cast
    ring
  interval_cases m
  · have := h0 t
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [lineTwo_jet_eq]
    congr 3
    push_cast
    ring
  · obtain ⟨-, hd⟩ := stripSpacing_line_hasDerivAt (by norm_num : (3 : ℝ) < 4) η w t
    have hfun : (fun s : ℝ ↦ ∫ y, w y * ((η y : ℂ) * Complex.exp (↑s * Complex.I * ↑(L y))) ∂μ𝔽) =
        fun _ ↦ 0 := funext h0
    rw [hfun] at hd
    have hD := hd.unique (hasDerivAt_const t (0 : ℂ))
    have e : ∫ y, w y * ((η y : ℂ) * (Complex.I * ↑(L y) * Complex.exp (↑t * Complex.I * ↑(L y))))
        ∂μ𝔽 = Complex.I * ∫ y, w y * spectralZeroJet η 0 t 1 y ∂μ𝔽 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [lineFour_spectralZeroJet_eq, pow_one]
      have : Complex.exp (↑t * Complex.I * ↑(L y)) = Complex.exp (↑(t * L y) * Complex.I) := by
        congr 1; push_cast; ring
      rw [this]
      ring
    rw [e] at hD
    exact (mul_eq_zero.mp hD).resolve_left Complex.I_ne_zero

/-- The isometric lift of a basis vector of type `ω` lies in the closed span of the Riesz vectors
of order zero of `χ ω` at all real ordinates. Its projection onto that subspace has the same
coordinates (the jets of type `ω` vanish on the orthogonal complement, those of the other types
on the subspace), so it differs from the lift by a vector of the theta subspace, orthogonal to
the lift. -/
private theorem lineFour_lift_mem_closure (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ 4) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 4 → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 4) :
    ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val ∈
      (Submodule.span ℂ (Set.range (lineSobRiesz (by norm_num : (1 : ℝ) < 4) (χ j.val.1)))
        ).topologicalClosure := by
  classical
  set R := lineSobRiesz (F := F) (by norm_num : (1 : ℝ) < 4) (χ j.val.1) with hR
  set K := (Submodule.span ℂ (Set.range R)).topologicalClosure with hK
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set N := globalThetaSobolev F a hI hs with hN
  obtain ⟨u, hu⟩ : ∃ u, u = (N.quotientEquivOrthogonal (x j)).val := ⟨_, rfl⟩
  rw [← hu]
  have huN : u ∈ Nᗮ := hu ▸ (N.quotientEquivOrthogonal (x j)).property
  have hmk : N.mkQ u = x j := by
    rw [hu, Submodule.mkQ_apply, ← N.quotientEquivOrthogonal_symm_eq_mk _
      (N.quotientEquivOrthogonal (x j)).property]
    exact N.quotientEquivOrthogonal.symm_apply_apply (x j)
  have hRK (s : ℝ) : R s ∈ K :=
    (Submodule.span ℂ (Set.range R)).le_topologicalClosure (Submodule.subset_span ⟨s, rfl⟩)
  -- The jets of type `ω` vanish on `Kᗮ`.
  have hω (l : SpectralStripJetIndex χ a 0 4) (hl : l.val.1 = j.val.1) (w : W₄) (hw : w ∈ Kᗮ) :
      f l (N.mkQ w) = 0 := by
    obtain ⟨hl0, hl1⟩ := lineFour_jetIndex_data χ l
    rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hb.2 l) w, hl0, hl]
    exact lineFour_jets_vanish_of_orthogonal (χ j.val.1)
      (fun s ↦ Submodule.inner_right_of_mem_orthogonal (hRK s) hw) _ _ hl1
  -- The jets of the other types vanish on `K`.
  have hother (l : SpectralStripJetIndex χ a 0 4) (hl : l.val.1 ≠ j.val.1) (v : W₄) (hv : v ∈ K) :
      f l (N.mkQ v) = 0 := by
    let Λ : W₄ →L[ℂ] ℂ := (f l).comp N.mkQL
    have hker : K ≤ LinearMap.ker (Λ : W₄ →ₗ[ℂ] ℂ) := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Λ.isClosed_ker)
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      change f l (N.mkQ (R s)) = 0
      rw [lineFour_coord a hα hI hs χ hχ f hb.2 l (lineFourRieszProfile_admissible s)
        (lineFour_riesz_hasProfile (χ j.val.1) s), ite_eq_right hl]
    exact hker hv
  -- The projection has the coordinates of the lift.
  set P := K.starProjection u with hP
  have hPK : P ∈ K := K.starProjection_apply_mem u
  have huP : u - P ∈ Kᗮ := K.sub_starProjection_mem_orthogonal u
  have hcoord (l : SpectralStripJetIndex χ a 0 4) : f l (N.mkQ P) = f l (N.mkQ u) := by
    by_cases hl : l.val.1 = j.val.1
    · have := hω l hl (u - P) huP
      rw [map_sub, map_sub, sub_eq_zero] at this
      exact this.symm
    · rw [hother l hl P hPK, hmk, hb.1.2.1 j l (fun h ↦ hl (by rw [h]))]
  have hq : N.mkQ P = N.mkQ u := lineMid_eq_of_coords x f hb.1 hcoord
  have hPu : P - u ∈ N := by
    rw [← Submodule.Quotient.eq N]
    exact hq
  -- `‖u - P‖² = ⟪u, u - P⟫ - ⟪P, u - P⟫ = 0`.
  have h1 : ⟪u, u - P⟫_ℂ = 0 := by
    have := Submodule.inner_left_of_mem_orthogonal hPu huN
    rw [show u - P = -(P - u) by abel, inner_neg_right, this, neg_zero]
  have h2 : ⟪P, u - P⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hPK huP
  have h3 : ⟪u - P, u - P⟫_ℂ = 0 := by rw [inner_sub_left, h1, h2, sub_zero]
  have hEq : u = P := sub_eq_zero.mp (inner_self_eq_zero.mp h3)
  rw [hEq]
  exact hPK

end Projection

/-! ## B2: localization of the lifts -/

section Localization

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

private theorem lineFour_profile_congr {η : PontryaginDual C𝔽} {v : W₄} {ψ φ : ℝ → ℂ}
    (h : ∀ ξ, ψ ξ = φ ξ) (hv : LineFourHasProfile η v ψ) : LineFourHasProfile η v φ := by
  have : ψ = φ := funext h
  rwa [← this]

private theorem lineFour_admissible_sub {ψ φ : ℝ → ℂ} (hψ : LineFourAdmissible ψ)
    (hφ : LineFourAdmissible φ) : LineFourAdmissible (fun ξ ↦ ψ ξ - φ ξ) := by
  have h := lineFour_admissible_add hψ (lineFour_admissible_const_mul (-1) hφ)
  have e : (fun ξ ↦ ψ ξ + -1 * φ ξ) = fun ξ ↦ ψ ξ - φ ξ := funext fun ξ ↦ by ring
  rwa [e] at h

/-- The energy of `m ψ` is at most `24 B²` times that of `ψ`, for `m` bounded by `B` with its
first two derivatives. -/
private theorem lineFour_energy_mul_le' {m ψ : ℝ → ℂ} (hm : ContDiff ℝ 2 m) {B : ℝ}
    (hB : ∀ x, ‖m x‖ ≤ B ∧ ‖deriv m x‖ ≤ B ∧ ‖iteratedDeriv 2 m x‖ ≤ B)
    (hψ : LineFourAdmissible ψ) :
    lineFourEnergy (fun x ↦ m x * ψ x) ≤ 24 * B ^ 2 * lineFourEnergy ψ := by
  refine (lineFour_energy_mul_le hm hB hψ).trans ?_
  have hi := (lineFourDensity_integrable hψ).1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  obtain ⟨mc0, mc1, mc2, -, -⟩ := lineFour_contDiff_two_facts hm
  have hint : Integrable (fun ξ ↦ (‖m ξ‖ ^ 2 + ‖deriv m ξ‖ ^ 2 + ‖iteratedDeriv 2 m ξ‖ ^ 2) *
      lineFourDensity ψ ξ) :=
    hi.bdd_mul (c := 3 * B ^ 2) (by fun_prop) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      obtain ⟨h0, h1, h2⟩ := hB ξ
      nlinarith [norm_nonneg (m ξ), norm_nonneg (deriv m ξ), norm_nonneg (iteratedDeriv 2 m ξ)])
  have h3 : ∫ ξ, (‖m ξ‖ ^ 2 + ‖deriv m ξ‖ ^ 2 + ‖iteratedDeriv 2 m ξ‖ ^ 2) * lineFourDensity ψ ξ ≤
      3 * B ^ 2 * lineFourEnergy ψ := by
    rw [lineFourEnergy, ← integral_const_mul]
    refine integral_mono hint (hi.const_mul _) fun ξ ↦ ?_
    obtain ⟨h0, h1, h2⟩ := hB ξ
    have hle : ‖m ξ‖ ^ 2 + ‖deriv m ξ‖ ^ 2 + ‖iteratedDeriv 2 m ξ‖ ^ 2 ≤ 3 * B ^ 2 := by
      nlinarith [norm_nonneg (m ξ), norm_nonneg (deriv m ξ), norm_nonneg (iteratedDeriv 2 m ξ)]
    exact mul_le_mul_of_nonneg_right hle (lineFourDensity_nonneg ψ ξ)
  calc 8 * ∫ ξ, (‖m ξ‖ ^ 2 + ‖deriv m ξ‖ ^ 2 + ‖iteratedDeriv 2 m ξ‖ ^ 2) * lineFourDensity ψ ξ
      ≤ 8 * (3 * B ^ 2 * lineFourEnergy ψ) := by linarith
    _ = 24 * B ^ 2 * lineFourEnergy ψ := by ring

/-- The cut-off defect `Q(ηψ) - Q(ψ) - Q((1 - η)ψ)` is `-4π c Re ⟪v, w⟫` when `v` has profile `ψ`
and `w` has profile `(1 - η) ψ`. -/
private theorem lineFour_defect_eq {η : PontryaginDual C𝔽} {v w : W₄} {ψ e : ℝ → ℂ}
    (hψ : LineFourAdmissible ψ) (h1 : LineFourAdmissible (fun ξ ↦ (1 - e ξ) * ψ ξ))
    (h2 : LineFourAdmissible (fun ξ ↦ e ξ * ψ ξ))
    (hv : LineFourHasProfile η v ψ) (hw : LineFourHasProfile η w (fun ξ ↦ (1 - e ξ) * ψ ξ)) :
    lineFourEnergy (fun ξ ↦ e ξ * ψ ξ) - lineFourEnergy ψ -
        lineFourEnergy (fun ξ ↦ (1 - e ξ) * ψ ξ) =
      -(2 * (2 * Real.pi * (lineTwoScalar F : ℝ))) * RCLike.re ⟪v, w⟫_ℂ := by
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  have hd := lineFour_profile_congr (fun ξ ↦ by ring : ∀ ξ, ψ ξ - (1 - e ξ) * ψ ξ = e ξ * ψ ξ)
    (lineFour_profile_sub hψ h1 hv hw)
  have n1 := lineFour_profile_norm_sq hψ hv
  have n2 := lineFour_profile_norm_sq h1 hw
  have n3 := lineFour_profile_norm_sq h2 hd
  have hsq : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, w⟫_ℂ + ‖w‖ ^ 2 := norm_sub_sq v w
  rw [n1, n2, n3] at hsq
  have hκ : (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ ≠ 0 := by positivity
  field_simp at hsq
  linarith

/-- Along approximants `v_n → u = S_a x_j` with admissible profiles `ψ_n`, the vectors `w_n`
with profiles `m ψ_n`, for a `C²` multiplier `m` with bounded derivatives that vanishes near the
ordinate of `j`, satisfy `⟪v_n, w_n⟫ → 0`: they converge to a vector of the theta subspace, since
`m ψ_n` keeps the vanishing of the coordinates of `u`. -/
private theorem lineFour_inner_tendsto (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ 4) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 4 → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 4) {v : ℕ → W₄} {ψ : ℕ → ℝ → ℂ}
    (hv : Tendsto v atTop (𝓝 ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val))
    (hψ : ∀ n, LineFourAdmissible (ψ n)) (hprof : ∀ n, LineFourHasProfile (χ j.val.1) (v n) (ψ n))
    {m : ℝ → ℂ} (hmC : ContDiff ℝ 2 m) {B : ℝ}
    (hmB : ∀ ξ, ‖m ξ‖ ≤ B ∧ ‖deriv m ξ‖ ≤ B ∧ ‖iteratedDeriv 2 m ξ‖ ≤ B)
    (hm0 : m =ᶠ[𝓝 j.val.2.2.1] fun _ ↦ 0) {w : ℕ → W₄}
    (hw : ∀ n, LineFourHasProfile (χ j.val.1) (w n) (fun ξ ↦ m ξ * ψ n ξ)) :
    Tendsto (fun n ↦ ⟪v n, w n⟫_ℂ) atTop (𝓝 0) := by
  classical
  set N := globalThetaSobolev F a hI hs with hN
  obtain ⟨u, hu⟩ : ∃ u, u = (N.quotientEquivOrthogonal (x j)).val := ⟨_, rfl⟩
  rw [← hu] at hv
  have huN : u ∈ Nᗮ := hu ▸ (N.quotientEquivOrthogonal (x j)).property
  have hmk : N.mkQ u = x j := by
    rw [hu, Submodule.mkQ_apply, ← N.quotientEquivOrthogonal_symm_eq_mk _
      (N.quotientEquivOrthogonal (x j)).property]
    exact N.quotientEquivOrthogonal.symm_apply_apply (x j)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hmB 0).1
  have hadm (n : ℕ) := (lineFour_admissible_mul hmC hmB (hψ n)).1
  -- The `w n` are Cauchy.
  have hlip (n k : ℕ) : ‖w n - w k‖ ≤ 5 * B * ‖v n - v k‖ := by
    have hdv := lineFour_profile_sub (hψ n) (hψ k) (hprof n) (hprof k)
    have hdw := lineFour_profile_congr
      (fun ξ ↦ by ring : ∀ ξ, m ξ * ψ n ξ - m ξ * ψ k ξ = m ξ * (ψ n ξ - ψ k ξ))
      (lineFour_profile_sub (hadm n) (hadm k) (hw n) (hw k))
    have hd := lineFour_admissible_sub (hψ n) (hψ k)
    have hmd := (lineFour_admissible_mul hmC hmB hd).1
    have e1 := lineFour_profile_norm_sq hd hdv
    have e2 := lineFour_profile_norm_sq hmd hdw
    have hE := lineFour_energy_mul_le' hmC hmB hd
    have hκ : 0 ≤ (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ := by
      have := lineTwoScalar_pos (F := F); positivity
    have h2 : ‖w n - w k‖ ^ 2 ≤ (5 * B * ‖v n - v k‖) ^ 2 := by
      rw [e2, mul_pow, mul_pow, e1]
      calc (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
            lineFourEnergy (fun ξ ↦ m ξ * (ψ n ξ - ψ k ξ)) ≤
            (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
              (24 * B ^ 2 * lineFourEnergy (fun ξ ↦ ψ n ξ - ψ k ξ)) :=
            mul_le_mul_of_nonneg_left hE hκ
        _ ≤ _ := by
            have := lineFourEnergy_nonneg (fun ξ ↦ ψ n ξ - ψ k ξ)
            nlinarith [mul_nonneg hκ this]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hwc : CauchySeq w := by
    have hvc := hv.cauchySeq
    rw [Metric.cauchySeq_iff] at hvc ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hvc (ε / (5 * B + 1)) (by positivity)
    refine ⟨N₀, fun n hn k hk ↦ ?_⟩
    have h1 := hN₀ n hn k hk
    rw [dist_eq_norm] at h1 ⊢
    calc ‖w n - w k‖ ≤ 5 * B * ‖v n - v k‖ := hlip n k
      _ ≤ (5 * B + 1) * ‖v n - v k‖ := by nlinarith [norm_nonneg (v n - v k)]
      _ < (5 * B + 1) * (ε / (5 * B + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨wl, hwl⟩ := cauchySeq_tendsto_of_complete hwc
  -- The limit lies in the theta subspace.
  have hm0' : m j.val.2.2.1 = 0 := hm0.eq_of_nhds
  have hm1' : deriv m j.val.2.2.1 = 0 := by rw [hm0.deriv_eq]; simp
  have hvl (l : SpectralStripJetIndex χ a 0 4) :
      Tendsto (fun n ↦ f l (N.mkQ (v n))) atTop (𝓝 (f l (x j))) := by
    rw [← hmk]
    exact ((((f l).comp N.mkQL).continuous.tendsto u).comp hv)
  have hfx (l : SpectralStripJetIndex χ a 0 4) (c : ℂ) (hc : l = j → c = 0) :
      c * f l (x j) = 0 := by
    by_cases hlj : l = j
    · rw [hc hlj, zero_mul]
    · rw [hb.1.2.1 j l (Ne.symm hlj), mul_zero]
  have hzero (l : SpectralStripJetIndex χ a 0 4) :
      Tendsto (fun n ↦ f l (N.mkQ (w n))) atTop (𝓝 0) := by
    obtain ⟨hl0, hl1⟩ := lineFour_jetIndex_data χ l
    have hcw (n : ℕ) := lineFour_coord a hα hI hs χ hχ f hb.2 l (hadm n) (hw n)
    have hcv (n : ℕ) := lineFour_coord a hα hI hs χ hχ f hb.2 l (hψ n) (hprof n)
    by_cases hl : l.val.1 = j.val.1
    · by_cases hm : l.val.2.2.2 = 0
      · have heq (n : ℕ) : f l (N.mkQ (w n)) = m l.val.2.2.1 * f l (N.mkQ (v n)) := by
          rw [hcw n, hcv n, ite_eq_left hl, ite_eq_left hm, ite_eq_left hl, ite_eq_left hm]
        simp_rw [heq]
        have := (hvl l).const_mul (m l.val.2.2.1)
        rwa [hfx l _ (fun h ↦ by rw [h]; exact hm0')] at this
      · have hl₀ : 0 < spectralStripMultiplicity 0 4 l.val.2.1
            (meromorphicOrderAt (continuedCompletedHeckeL (χ l.val.1))
              (((a + l.val.2.1 : ℝ) : ℂ) + (l.val.2.2.1 : ℂ) * Complex.I)).untop₀.toNat :=
          lt_of_le_of_lt (Nat.zero_le _) l.property
        obtain ⟨l₀, hl₀v⟩ : ∃ l₀ : SpectralStripJetIndex χ a 0 4,
            l₀.val = (l.val.1, l.val.2.1, l.val.2.2.1, 0) := ⟨⟨_, hl₀⟩, rfl⟩
        have hl₀1 : l₀.val.1 = l.val.1 := by rw [hl₀v]
        have hl₀3 : l₀.val.2.2.1 = l.val.2.2.1 := by rw [hl₀v]
        have hl₀4 : l₀.val.2.2.2 = 0 := by rw [hl₀v]
        have hcv₀ (n : ℕ) := lineFour_coord a hα hI hs χ hχ f hb.2 l₀ (hψ n) (hprof n)
        have hv₀ (n : ℕ) : f l₀ (N.mkQ (v n)) = ψ n l.val.2.2.1 := by
          rw [hcv₀ n, ite_eq_left (hl₀1.trans hl), ite_eq_left hl₀4, hl₀3]
        obtain ⟨-, -, -, d0, -⟩ := lineFour_contDiff_two_facts hmC
        have heq (n : ℕ) : f l (N.mkQ (w n)) = (-Complex.I * deriv m l.val.2.2.1) *
            f l₀ (N.mkQ (v n)) + m l.val.2.2.1 * f l (N.mkQ (v n)) := by
          obtain ⟨-, -, -, e0, -⟩ := lineFour_contDiff_two_facts (hψ n).1
          have hD : deriv (fun x ↦ m x * ψ n x) l.val.2.2.1 = deriv m l.val.2.2.1 *
              ψ n l.val.2.2.1 + m l.val.2.2.1 * deriv (ψ n) l.val.2.2.1 :=
            ((d0 l.val.2.2.1).mul (e0 l.val.2.2.1)).deriv
          rw [hcw n, hcv n, hv₀, ite_eq_left hl, ite_eq_right hm, ite_eq_left hl, ite_eq_right hm, hD]
          ring
        simp_rw [heq]
        have := ((hvl l₀).const_mul (-Complex.I * deriv m l.val.2.2.1)).add
          ((hvl l).const_mul (m l.val.2.2.1))
        rwa [hfx l₀ _ (fun h ↦ by
            have : l.val.2.2.1 = j.val.2.2.1 := by rw [← hl₀3, h]
            rw [this, hm1', mul_zero]),
          hfx l _ (fun h ↦ by rw [h]; exact hm0'), add_zero] at this
    · have heq (n : ℕ) : f l (N.mkQ (w n)) = 0 := by rw [hcw n, ite_eq_right hl]
      simp_rw [heq]
      exact tendsto_const_nhds
  have hcoordlim (l : SpectralStripJetIndex χ a 0 4) : f l (N.mkQ wl) = 0 :=
    tendsto_nhds_unique ((((f l).comp N.mkQL).continuous.tendsto wl).comp hwl) (hzero l)
  have hwlN : wl ∈ N := by
    have : N.mkQ wl = 0 := lineMid_eq_of_coords x f hb.1 (w := 0)
      fun l ↦ by rw [hcoordlim l, map_zero]
    exact (Submodule.Quotient.mk_eq_zero N).mp this
  have hlim := Filter.Tendsto.inner (𝕜 := ℂ) hv hwl
  rwa [Submodule.inner_left_of_mem_orthogonal hwlN huN] at hlim

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B2 of the backward direction of #7406,
localization). At width zero and order four there is one rate `θ ∈ (0, 1)` such that the
isometric lift `S_a x_j` of every basis vector is localized at the ordinate of `j` with rate
`θ`. The lift lies in the closed span of the Riesz vectors of order zero of its type
(`lineFour_lift_mem_closure`), so it is a limit of vectors with admissible profiles `ψ_n`. Cutting
`ψ_n` off at distance `R` from the ordinate keeps the vanishing of the coordinates of the lift,
so the cut-off defects tend to zero (`lineFour_inner_tendsto`), and hole filling
(`lineFour_hole_step`) gives `T(R + 1) ≤ θ T(R)` up to them, with `θ = C / (2 + C)` and `C`
depending on the cut-offs only.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
hole-filling argument of the scope note for #7406 (chunk B2). The norm at order four is local on
the frequency line (`weighted_plancherel_two`), which is what makes it work. -/
theorem lineFour_localized (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 4 → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ j : SpectralStripJetIndex χ a 0 4,
      LineFourLocalized (χ j.val.1)
        ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val j.val.2.2.1 θ := by
  classical
  obtain ⟨B, hB1, hcut⟩ := lineFour_cutoff
  have hC : 0 < 48 * B ^ 2 + 1 := by positivity
  refine ⟨(48 * B ^ 2 + 1) / (2 + (48 * B ^ 2 + 1)), by positivity,
    by rw [div_lt_one (by positivity)]; linarith, fun j K ε hε ↦ ?_⟩
  -- Approximants from the closed span of the Riesz vectors.
  have hmem := lineFour_lift_mem_closure a hα hI hs χ hχ x f hb j
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  obtain ⟨v, hvmem, hvlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have hrep (n : ℕ) : ∃ ψ, LineFourAdmissible ψ ∧ LineFourHasProfile (χ j.val.1) (v n) ψ := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hvmem n)
    obtain ⟨hadm, hprof⟩ := lineFour_rieszSum_hasProfile (F := F) (χ j.val.1) c.support c
    refine ⟨_, hadm, ?_⟩
    rw [← hc]
    exact hprof
  choose ψ hψ hprof using hrep
  -- The cut-offs at every integer radius.
  have hcutR (R : ℕ) := hcut j.val.2.2.1 R (Nat.cast_nonneg R)
  choose η hηC h1ηC hηB h1ηB hin hout using hcutR
  have hwex (R n : ℕ) : ∃ w : W₄,
      LineFourHasProfile (χ j.val.1) w (fun ξ ↦ (1 - η R ξ) * ψ n ξ) :=
    lineFour_exists_profile _ (lineFour_admissible_mul (h1ηC R) (h1ηB R) (hψ n)).1
  choose w hw using hwex
  -- The defects tend to zero.
  have hd_tend (R : ℕ) : Tendsto (fun n ↦ lineFourEnergy (fun ξ ↦ η R ξ * ψ n ξ) -
      lineFourEnergy (ψ n) - lineFourEnergy (fun ξ ↦ (1 - η R ξ) * ψ n ξ)) atTop (𝓝 0) := by
    have hm0 : (fun ξ ↦ 1 - η R ξ) =ᶠ[𝓝 j.val.2.2.1] fun _ ↦ 0 := by
      filter_upwards [hin R j.val.2.2.1 (by rw [sub_self, abs_zero]; positivity)] with ζ hζ
      rw [hζ, sub_self]
    have hlim := lineFour_inner_tendsto a hα hI hs χ hχ x f hb j hvlim hψ hprof (h1ηC R)
      (h1ηB R) hm0 (hw R)
    have hre := (Complex.continuous_re.tendsto 0).comp hlim
    have h2 := hre.const_mul (-(2 * (2 * Real.pi * (lineTwoScalar F : ℝ))))
    simp only [Function.comp_def, Complex.zero_re, mul_zero] at h2
    refine h2.congr fun n ↦ ?_
    exact (lineFour_defect_eq (hψ n) (lineFour_admissible_mul (h1ηC R) (h1ηB R) (hψ n)).1
      (lineFour_admissible_mul (hηC R) (hηB R) (hψ n)).1 (hprof n) (hw R n)).symm
  -- Choose an approximant with small defects.
  have hsum : Tendsto (fun n ↦ ∑ R ∈ Finset.range K, |lineFourEnergy (fun ξ ↦ η R ξ * ψ n ξ) -
      lineFourEnergy (ψ n) - lineFourEnergy (fun ξ ↦ (1 - η R ξ) * ψ n ξ)|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range K) fun R _ ↦ (hd_tend R).abs
    simpa using this
  have hdist : Tendsto (fun n ↦ ‖v n - ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal
      (x j)).val‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hvlim
  obtain ⟨n, hn1, hn2⟩ := ((hsum.eventually (Iic_mem_nhds hε)).and
    (hdist.eventually (Iic_mem_nhds hε))).exists
  refine ⟨ψ n, v n, hψ n, hprof n, hn2, fun k hk ↦ ?_⟩
  -- Hole filling.
  have hstep (R : ℕ) : (2 + (48 * B ^ 2 + 1)) * lineFourTail (ψ n) j.val.2.2.1 ((R + 1 : ℕ) : ℝ) ≤
      (48 * B ^ 2 + 1) * lineFourTail (ψ n) j.val.2.2.1 (R : ℝ) +
        |lineFourEnergy (fun ξ ↦ η R ξ * ψ n ξ) - lineFourEnergy (ψ n) -
          lineFourEnergy (fun ξ ↦ (1 - η R ξ) * ψ n ξ)| := by
    rw [Nat.cast_succ]
    exact lineFour_hole_step (hψ n) (hηC R) (h1ηC R) (hηB R) (h1ηB R) (hin R) (hout R)
  have hit := lineFour_tail_iterate (T := fun R : ℕ ↦ lineFourTail (ψ n) j.val.2.2.1 R)
    (δ := fun R ↦ |lineFourEnergy (fun ξ ↦ η R ξ * ψ n ξ) - lineFourEnergy (ψ n) -
      lineFourEnergy (fun ξ ↦ (1 - η R ξ) * ψ n ξ)|) hC (fun R ↦ abs_nonneg _)
    (lineFourTail_le_energy (hψ n) _ _) hstep k
  refine hit.trans (add_le_add le_rfl (le_trans ?_ hn1))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun R _ _ ↦ abs_nonneg _

end Localization

/-! ## Trace-norm bounds from rank-one rows -/

section RankOneRows

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the trace-norm bounds of the geometric
kernel). The trace norm is subadditive on finite sums of nuclear endomorphisms of a Hilbert space.
Reconstruction: The paper does not state this; it is the triangle inequality of the trace norm
(`traceNorm_normedSpaceCore`), summed. -/
theorem spectralStripGeometricKernel_traceNorm_sum_le {W ι : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (S : Finset ι) (A : ι → nuclearEndomorphisms W) :
    traceNorm (∑ i ∈ S, A i) ≤ ∑ i ∈ S, traceNorm (A i) := by
  let : Norm (nuclearEndomorphisms W) := ⟨traceNorm⟩
  have hc := traceNorm_normedSpaceCore (H := W)
  have hzero : traceNorm (0 : nuclearEndomorphisms W) = 0 := (hc.norm_eq_zero_iff 0).mpr rfl
  exact S.le_sum_of_subadditive traceNorm hzero.le hc.toCore.norm_triangle A

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the trace-norm bounds of the geometric
kernel). If the rows `∑ₘ ‖u z m‖ ‖v z m‖` of a family of finite sums of rank-one operators
`v ↦ ∑ₘ u z m v • v z m` are summable over `z`, then the finite sums of the family over arbitrary
finite sets of indices `z` are bounded in trace norm.
Reconstruction: The paper does not state this; the trace norm of a rank-one operator is the
product of the norms (`traceNorm_smulRight`), and the trace norm is subadditive. -/
theorem spectralStripGeometricKernel_bddAbove_of_rankOne_rows
    {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (N : Z → ℕ) (u : (z : Z) → Fin (N z) → StrongDual ℂ W)
    (v : (z : Z) → Fin (N z) → W)
    (hrows : Summable (fun z ↦ ∑ m : Fin (N z), ‖u z m‖ * ‖v z m‖)) :
    BddAbove (range fun K : Finset Z ↦ traceNorm (∑ z ∈ K, ∑ m : Fin (N z),
      (⟨(u z m).smulRight (v z m), smulRight_mem_nuclearEndomorphisms _ _⟩ :
        nuclearEndomorphisms W))) := by
  classical
  let T (z : Z) (m : Fin (N z)) : nuclearEndomorphisms W :=
    ⟨(u z m).smulRight (v z m), smulRight_mem_nuclearEndomorphisms _ _⟩
  let c (z : Z) : ℝ := ∑ m : Fin (N z), ‖u z m‖ * ‖v z m‖
  let R (z : Z) : nuclearEndomorphisms W := ∑ m : Fin (N z), T z m
  have hc₀ (z : Z) : 0 ≤ c z := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hR (z : Z) : traceNorm (R z) ≤ c z :=
    (spectralStripGeometricKernel_traceNorm_sum_le Finset.univ (T z)).trans_eq
      (Finset.sum_congr rfl fun m _ ↦ traceNorm_smulRight (u z m) (v z m))
  refine ⟨∑' z, c z, ?_⟩
  rintro _ ⟨K, rfl⟩
  change traceNorm (∑ z ∈ K, R z) ≤ ∑' z, c z
  calc
    traceNorm (∑ z ∈ K, R z) ≤ ∑ z ∈ K, traceNorm (R z) := spectralStripGeometricKernel_traceNorm_sum_le K R
    _ ≤ ∑ z ∈ K, c z := Finset.sum_le_sum fun z _ ↦ hR z
    _ ≤ ∑' z, c z := hrows.sum_le_tsum K fun z _ ↦ hc₀ z

end RankOneRows

/-! ## Assembly at width zero and order four, from localization -/

section AssemblyLocalized

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

variable (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hs : (1 : ℝ) < 4)

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev F a hI hs₀
local notation "H₄" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "Aφ(" φ ")" => hardySobolevTestAction (ideleClassTamagawaMeasure F)
  (continuousIdeleClassNorm F) (-0) 0 4 hI hs₀ φ
local notation "Gₐ" => geometricProjection (F := F) a hα hs₀
local notation "order(" χ ", " a ", " z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
    (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros₀(" χ ", " a ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-0) 0 ∧ 0 < order(χ, a, z)}
local notation "jetCount₀(" χ ", " z ")" =>
  spectralStripMultiplicity 0 4 (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jets₀(" χ ")" => SpectralStripJetIndex (F := F) χ a 0 4
local notation "jet₀(" χ ", " z ", " m ")" =>
  (⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩ : jets₀(χ))
local notation "Bases₀(" χ ", " x ", " f ")" => (IsSpectralMarkushevichBasis x f ∧ ∀ j,
  spectralSobolevDualEmbedding F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
local notation "geometricBlock₀(" φ ", " χ ", " x ", " f ", " z ")" =>
  (∑ m : Fin (jetCount₀(χ, z)),
    (⟨((f jet₀(χ, z, m)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))),
      smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _))

set_option maxHeartbeats 1000000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the backward direction of #7406 at width zero and order
four, from the localization of the lifts). Let `χ` be a basepoint choice trivial on the image of
a norm section `τ`, and suppose the zeros on the line `Re = a` are polynomially separated
(`LinePolySep a χ`). If the lifts `S_a x_j` of all the basis vectors are localized at their
ordinates with one rate `θ ∈ (0, 1)` (`LineFourLocalized`), then the finite sums of the blocks
of the geometric kernel are bounded in trace norm, for every test. The rows are at most
`O((1 + |γ| + κ)^{-N} h⁻²)` (`lineFour_row_le`, `lineFour_lift_norm_sq_le`), the separation makes
`h⁻¹` polynomial in `1 + |γ| + κ`, and `lineFour_summable_of_decay` sums them.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The
localization hypothesis is chunk B2 of the scope note for #7406, proved in
`lineFour_localized`. -/
theorem lineFour_blocks_bddAbove_of_localized (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : Function.RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (x : jets₀(χ) → H₄) (f : jets₀(χ) → StrongDual ℂ H₄)
    (hb : Bases₀(χ, x, f)) (hsep : LinePolySep a χ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hloc : ∀ j : jets₀(χ), LineFourLocalized (χ j.val.1) (Sₐ(x j)) j.val.2.2.1 θ) :
    BddAbove (range fun K : Finset zeros₀(χ, a) ↦
      traceNorm (∑ z ∈ K, geometricBlock₀(φ, χ, x, f, z))) := by
  classical
  refine spectralStripGeometricKernel_bddAbove_of_rankOne_rows (fun z : zeros₀(χ, a) ↦ jetCount₀(χ, z))
    (fun z m ↦ (f jet₀(χ, z, m)).comp (Θ₀).mkQL) (fun z m ↦ Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))) ?_
  -- The constants.
  obtain ⟨κ, hκ0, hκpar, ⟨Cc, d, hcount⟩, hκdecay⟩ := exists_spectralLevel τ hτ φ
  obtain ⟨csep, hcsep, N₁, hN₁⟩ := hsep φ
  obtain ⟨Cb, hCb0, hCb⟩ := lineFour_lift_norm_sq_le a hα hI hs₀ χ hχ x f hb
  obtain ⟨K₀, hK₀⟩ := hκdecay 2 (d + 4 + 2 * N₁)
  have hK₀0 : 0 ≤ K₀ := (mul_nonneg (pow_nonneg (by linarith [hκ0 (χ 1), norm_nonneg (0 : ℂ)]) _)
    (norm_nonneg _)).trans (hK₀ (χ 1) (hχτ 1) 0 (by simp))
  obtain ⟨Bp, hBp⟩ : ∃ Bp : ℝ, Bp = 2 * (Fintype.card (InfinitePlace F) : ℝ) + 1 := ⟨_, rfl⟩
  have hBp1 : 1 ≤ Bp := by
    rw [hBp]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (InfinitePlace F))]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = csep / Bp ^ N₁ := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := hc₀ ▸ div_pos hcsep (pow_pos (by linarith) _)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * (d + 4 + 2 * N₁)) * θ ^ k := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun k ↦ by positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = Real.sqrt ((lineTwoScalar F : ℝ) * Real.pi) *
    Real.sqrt (48 * S) * (4 ^ (d + 4 + 2 * N₁) * K₀) * Real.sqrt Cb * (1 + 1 / c₀) ^ 2 := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  -- The jets at a zero.
  have hjet (z : zeros₀(χ, a)) (m : Fin (jetCount₀(χ, z))) :
      (jet₀(χ, z, m)).val.1 = z.val.1 ∧ (jet₀(χ, z, m)).val.2.2.1 = z.val.2.2 := ⟨rfl, rfl⟩
  have hz0 (z : zeros₀(χ, a)) : z.val.2.1 = 0 := by
    have h := z.property.1
    rw [mem_Icc] at h
    linarith [h.1, h.2]
  have hcount2 (z : zeros₀(χ, a)) : jetCount₀(χ, z) ≤ 2 := by
    rw [spectralStripMultiplicity_boundary (le_refl (0 : ℝ)) (Or.inr (hz0 z)),
      spectralBoundaryMultiplicity]
    have hc : Nat.ceil (((4 : ℝ) - 1) / 2) = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hc]
    exact Nat.min_le_right _ _
  -- The bound on one row.
  have hrow (z : zeros₀(χ, a)) (m : Fin (jetCount₀(χ, z))) :
      ‖(f jet₀(χ, z, m)).comp (Θ₀).mkQL‖ * ‖Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))‖ ≤
        (if ∃ w : ℂ, (∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽) ≠ 0
          then Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4) else 0) := by
    have hY : 1 ≤ 1 + κ (χ z.val.1) + |z.val.2.2| := by
      linarith [hκ0 (χ z.val.1), abs_nonneg z.val.2.2]
    have hY0 : 0 < 1 + κ (χ z.val.1) + |z.val.2.2| := by linarith
    have hY' : 1 + |z.val.2.2| + κ (χ z.val.1) = 1 + κ (χ z.val.1) + |z.val.2.2| := by ring
    have hG : Gₐ = (Θ₀).starProjection := rfl
    split_ifs with hseen
    · -- A type the test sees.
      have hr := lineFour_row_le a hα hI hs₀ φ χ x f hb.2 hθ0 hθ1 jet₀(χ, z, m) (hloc jet₀(χ, z, m))
        (hκ0 (χ z.val.1)) (hK₀ (χ z.val.1) (hχτ z.val.1))
      rw [← hS] at hr
      rw [hG]
      refine hr.trans ?_
      change Real.sqrt ((lineTwoScalar F : ℝ) * Real.pi) *
          (Real.sqrt (48 * S) * (4 ^ (d + 4 + 2 * N₁) * K₀) / (1 + |z.val.2.2| + κ (χ z.val.1)) ^ (d + 4 + 2 * N₁)) *
          ‖Sₐ(x jet₀(χ, z, m))‖ ≤ _
      rw [hY']
      obtain ⟨Y, hYdef⟩ : ∃ Y, Y = 1 + κ (χ z.val.1) + |z.val.2.2| := ⟨_, rfl⟩
      rw [← hYdef]
      rw [← hYdef] at hY hY0
      -- The separation radius.
      obtain ⟨h, hh⟩ : ∃ h : ℝ, h = min 1 (c₀ / Y ^ N₁) := ⟨_, rfl⟩
      have hh0 : 0 < h := hh ▸ lt_min one_pos (div_pos hc₀0 (pow_pos hY0 _))
      have hh1 : h ≤ 1 := hh ▸ min_le_left _ _
      have hsepj : ∀ l : jets₀(χ), l.val.1 = z.val.1 → l.val.2.2.1 ≠ z.val.2.2 →
          h ≤ |l.val.2.2.1 - z.val.2.2| := by
        intro l hl hlγ
        obtain ⟨hl0, -⟩ := lineFour_jetIndex_data χ l
        have hlz : 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ l.val.1))
            (((a + l.val.2.1 : ℝ) : ℂ) + (l.val.2.2.1 : ℂ) * Complex.I) :=
          (l.mem_strip_order_pos (le_refl (0 : ℝ))).2
        rw [hl0, add_zero] at hlz
        have hzz : 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.val.1))
            (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I) := z.property.2
        rw [hz0 z, add_zero] at hzz
        have hne : (l.val.1, l.val.2.2.1) ≠ (z.val.1, z.val.2.2) := fun h ↦ hlγ (by
          have := congrArg Prod.snd h
          exact this)
        have key := hN₁ (z.val.1, z.val.2.2) (l.val.1, l.val.2.2.1) hl hne hzz hlz hseen
        have harch := heckeArchSize_le_spectralLevel (χ z.val.1) (hκpar (χ z.val.1) (hχτ z.val.1))
        have hQ : 1 + |z.val.2.2| + heckeArchSize (χ z.val.1) ≤ Bp * Y := by
          rw [hBp, hYdef]
          nlinarith [hκ0 (χ z.val.1), abs_nonneg z.val.2.2,
            (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (InfinitePlace F))]
        have hQ0 : 0 ≤ 1 + |z.val.2.2| + heckeArchSize (χ z.val.1) := by
          have : 0 ≤ heckeArchSize (χ z.val.1) := by
            unfold heckeArchSize
            refine Finset.sum_nonneg fun w _ ↦ ?_
            split_ifs <;> positivity
          positivity
        have hpow : (1 + |z.val.2.2| + heckeArchSize (χ z.val.1)) ^ N₁ ≤ Bp ^ N₁ * Y ^ N₁ := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hQ0 hQ _
        have hdist : c₀ / Y ^ N₁ ≤ |l.val.2.2.1 - z.val.2.2| := by
          rw [hc₀, div_div, div_le_iff₀ (by positivity)]
          calc csep ≤ |l.val.2.2.1 - z.val.2.2| * (1 + |z.val.2.2| + heckeArchSize (χ z.val.1)) ^ N₁ :=
                key
            _ ≤ |l.val.2.2.1 - z.val.2.2| * (Bp ^ N₁ * Y ^ N₁) :=
                mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        exact hh ▸ (min_le_right _ _).trans hdist
      -- The lift.
      have hlift := hCb jet₀(χ, z, m) h hh0 hh1 hsepj
      have hinvh : 1 / h ≤ (1 + 1 / c₀) * Y ^ N₁ := by
        have hYN : 1 ≤ Y ^ N₁ := one_le_pow₀ hY
        rcases le_total 1 (c₀ / Y ^ N₁) with hle | hle
        · rw [hh, min_eq_left hle, div_one]
          nlinarith [div_pos one_pos hc₀0]
        · rw [hh, min_eq_right hle, one_div_div, div_eq_mul_inv, mul_comm]
          calc (c₀)⁻¹ * Y ^ N₁ ≤ (1 + 1 / c₀) * Y ^ N₁ := by
                gcongr; rw [one_div]; linarith
            _ = _ := rfl
      have hnorm : ‖Sₐ(x jet₀(χ, z, m))‖ ≤ Real.sqrt Cb * ((1 + 1 / c₀) ^ 2 * Y ^ (2 * N₁)) := by
        have h4 : Cb / h ^ 3 ≤ Cb * (1 / h) ^ 4 := by
          rw [div_eq_mul_one_div, one_div_pow]
          refine mul_le_mul_of_nonneg_left ?_ hCb0
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_of_le_one hh0.le hh1 (by norm_num))
        have h5 : Cb * (1 / h) ^ 4 ≤ Cb * ((1 + 1 / c₀) * Y ^ N₁) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinvh 4) hCb0
        have h6 : ‖Sₐ(x jet₀(χ, z, m))‖ ^ 2 ≤ (Real.sqrt Cb * ((1 + 1 / c₀) ^ 2 * Y ^ (2 * N₁))) ^ 2 := by
          refine hlift.trans (h4.trans (h5.trans (le_of_eq ?_)))
          rw [show (Real.sqrt Cb * ((1 + 1 / c₀) ^ 2 * Y ^ (2 * N₁))) ^ 2 =
            Cb * ((1 + 1 / c₀) ^ 2 * Y ^ (2 * N₁)) ^ 2 by rw [mul_pow, Real.sq_sqrt hCb0]]
          ring
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h6
      have hYN : Y ^ (d + 4 + 2 * N₁) = Y ^ (d + 4) * Y ^ (2 * N₁) := by rw [pow_add]
      calc Real.sqrt ((lineTwoScalar F : ℝ) * Real.pi) *
            (Real.sqrt (48 * S) * (4 ^ (d + 4 + 2 * N₁) * K₀) / Y ^ (d + 4 + 2 * N₁)) * ‖Sₐ(x jet₀(χ, z, m))‖
          ≤ Real.sqrt ((lineTwoScalar F : ℝ) * Real.pi) *
            (Real.sqrt (48 * S) * (4 ^ (d + 4 + 2 * N₁) * K₀) / Y ^ (d + 4 + 2 * N₁)) *
              (Real.sqrt Cb * ((1 + 1 / c₀) ^ 2 * Y ^ (2 * N₁))) := by gcongr
        _ = Kc / Y ^ (d + 4) := by
            rw [hKc, hYN]
            field_simp
    · -- A type the test does not see: the Mellin transform vanishes.
      push Not at hseen
      have hr := lineFour_row_le a hα hI hs₀ φ χ x f hb.2 hθ0 hθ1 jet₀(χ, z, m) (hloc jet₀(χ, z, m)) (N := d + 4 + 2 * N₁)
        (hκ0 (χ z.val.1)) (K₀ := 0) (fun w _ ↦ by
          change (1 + ‖w‖ + κ (χ z.val.1)) ^ (d + 4 + 2 * N₁) *
            ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖ ≤ 0
          rw [hseen w, norm_zero, mul_zero])
      rw [hG]
      refine hr.trans (le_of_eq ?_)
      simp
  -- The sum over the jets at a zero.
  refine lineFour_summable_of_decay a 0 φ χ hχ τ hτ hχτ κ hκ0 hκpar Cc d hcount _ (2 * Kc)
    (by positivity) (fun z ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (fun z hz ↦ ?_)
    (fun z ↦ ?_)
  · refine le_antisymm (Finset.sum_nonpos fun m _ ↦ ?_)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have := hrow z m
    rwa [ite_eq_right (by push Not; exact hz)] at this
  · calc ∑ m : Fin (jetCount₀(χ, z)), ‖(f jet₀(χ, z, m)).comp (Θ₀).mkQL‖ *
          ‖Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))‖
        ≤ ∑ _m : Fin (jetCount₀(χ, z)), Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4) := by
          refine Finset.sum_le_sum fun m _ ↦ (hrow z m).trans ?_
          split_ifs
          · exact le_rfl
          · exact div_nonneg hKc0
              (pow_nonneg (by linarith [hκ0 (χ z.val.1), abs_nonneg z.val.2.2]) _)
      _ = (jetCount₀(χ, z) : ℝ) * (Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 2 * (Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcount2 z)
            (div_nonneg hKc0 (pow_nonneg (by linarith [hκ0 (χ z.val.1), abs_nonneg z.val.2.2]) _))
      _ = 2 * Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4) := by ring

end AssemblyLocalized

/-! ## The open statement at width zero and order four -/

section OpenStatement

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

local notation "lorder(" χ ", " a ", " p ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (p).1)) (((a : ℝ) : ℂ) + (((p).2 : ℝ) : ℂ) * Complex.I)
local notation "mellin(" φ ", " η ", " w ")" =>
  (∫ g : C𝔽, (φ).val g * ideleClassNormTwist (η) (w) g ∂μ𝔽)

section Blocks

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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the backward direction of #7406 at width zero and order
four). At `α = 0`, `s = 4`, polynomial separation of the zeros on the line (`LinePolySep`) proves
the open statement for every test and every Markushevich basis realizing the strip jets: the
finite sums of the blocks of the geometric kernel are bounded in trace norm. The lift of each
basis vector has norm `O(h^{-3/2})` (`lineFour_lift_norm_sq_le`, the bump competitor), it is
localized at its ordinate with a rate independent of the configuration (`lineFour_localized`,
hole filling, where the locality of the norm at order four enters), so its row is
`O((1 + |γ| + κ)^{-N} h^{-2})` (`lineFour_row_le`), and polynomial separation with the zero counts
makes the rows summable (`lineFour_summable_of_decay`, `lineFour_blocks_bddAbove_of_localized`).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The
hypotheses and the conclusion are those of `Isolated.spectralStripGeometricKernel_blocks_bddAbove`,
in the same notation, with `α = 0`, `s = 4`, a norm section `τ` on whose image `χ` is trivial,
and `LinePolySep a χ` (`Sec4b_LineSeparation`) added; this is chunk B of the scope note for
#7406. -/
theorem lineFour_blocks_bddAbove_of_linePolySep (ha : 0 < a) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hfour : s = 4)
    (hsep : LinePolySep a χ) :
    blocksBdd(φ, χ, x, f) := by
  -- The proof holds for every `a`; the hypothesis `0 < a` of the open statement is not used.
  have _ha : 0 < a := ha
  subst hline
  subst hfour
  obtain ⟨θ, hθ0, hθ1, hloc⟩ := lineFour_localized a hα ((neg_nonpos.mpr hα).trans hα)
    (zero_le_one.trans hs.le) χ hχ x f hb
  exact lineFour_blocks_bddAbove_of_localized a hα hs φ χ hχ τ hτ hχτ x f hb hsep hθ0 hθ1 hloc

end Blocks

end OpenStatement

end RiemannMasullo
