module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSeparation
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineFourSufficient
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxSynthPendingDepth 3

/-! # Pairs of multiple zeros at width zero and Sobolev order four

Theorem 10.4.3.5(2), p. 472 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove`), at width
`α = 0` and Sobolev order `s = 4` (chunks D and F of the scope note on #7406). #7893
(`Isolated.spectralStripGeometricKernel_blocks_bddAbove_line_four_holder_spacing`) shows that the
open statement for one test bounds `|M'(γ)|` by `C |γ' - γ|^{1/2}` when the zero at `γ` is simple,
where `M` is the Mellin transform of the test on the line. This file proves the case of a pair of
zeros that both have order at least two (`lineFour_multiplePair_spacing`, chunk D), and with it
the bound at every pair of zeros (`lineFour_lineMellinSpacing_of_blocks_bddAbove`, chunk F).

The argument for chunk D. Let `z` at `γ` and its nearest zero `z'` at `γ'` have order at least
two, so both keep the jets of orders zero and one. Let `u` be the lift of the order-zero basis
vector of `z` and `y = G(A(φ) u)` its output.
- The row (`traceNorm_rankOneSum_row_le`). The Riesz vector of the jet `(z, 0)` is not seen by
  the jet `(z, 1)`, because `k₁(0) = 0`; applying the block of `z` to it gives
  `‖y‖ (c π/2)^{1/2} ≤ B`.
- The Hermite identity (`pair_hermite`). At order four the Gram kernel of the Riesz vectors is
  `k₀(x) = (π/2)(1 + |x|) e^{-|x|}`, with `k₁ = k₀'` and `k₂ = k₀''` (`lineFourKer` of
  `Sec4b_LineFourSufficient`; `pairKer_zero_eq`, `pairKer_one_eq`, `pairKer_two_eq`). On an
  interval `[lo, hi]` with midpoint `m` and half-length `η`, the combination
  `k₀(· - m) - (A/2)(k₀(· - lo) + k₀(· - hi)) + (B/2)(k₁(· - hi) - k₁(· - lo))`, with
  `A = (sinh η + η cosh η)/D`, `B = -η sinh η/D`, `D = sinh η cosh η + η`, vanishes with its
  derivative outside `(lo, hi)` (`hG_eq_zero`). So the vector representing
  `v ↦ F_v(m) - (A/2)(F_v(lo) + F_v(hi)) - (B/2)(F_v'(hi) - F_v'(lo))` has no jet at any zero
  and lies in the theta subspace, and the identity holds for every `v` orthogonal to it.
- The midpoint (`pair_analytic`). Applied to `u` (jets `1, 0, 0, 0` at `γ, γ'`) and to
  `A(φ) u - y` (jets `M(γ), M'(γ), 0, 0`), it gives the transform of `y` at the midpoint as
  `±(M'(γ)/2)(η A + B) + (A/2) r`, with `η A + B = η² cosh η / D ≥ η/5` for `η ≤ 1` and
  `|r| ≤ B₂ η²`. The transform of `y` vanishes with its derivative at `γ`, and its derivative is
  Hölder of order `1/2` (`stripSpacing_line_four_holder`), so it is at most
  `‖y‖ (5 π c η)^{1/2} η` there (`pair_holder`). Hence `|M'(γ)| ≤ 10 ‖y‖ (5 π c η)^{1/2} + 5 B₂ η`.

Chunk F combines this with the bound of #7893 at simple zeros
(`lineMellinSpacing_half_of_simple_of_multiplePair`): at a zero of order at least two the nearest
zero is either simple, and the Lipschitz bound of `M'` transfers the bound, or of order at least
two, and chunk D applies. At a simple zero the bound is rederived here from
`stripSpacing_line_core` (`Sec4b_StripSpacing`), as #7893 derives it in `Sec4b_Isolated`.

The open statement stays open; every result here that concerns it takes its conclusion as a
hypothesis. This file does not import `Sec4b_Isolated`, which imports it and states the forward
theorems that follow, next to
`Isolated.spectralStripGeometricKernel_blocks_bddAbove_line_four_typeSep`: the bound
`LineMellinSpacing a χ ψ (1/2)` with the hypotheses of #7893
(`…_line_four_lineMellinSpacing`), polynomial separation of every pair of distinct zeros of one
type (`…_line_four_typeSep_all`), the clause of `LinePolySep` for tests that see finitely many
types (`…_line_four_polySep_of_finite`), and `LinePolySep` itself when every test does
(`…_line_four_linePolySep`). `norm_apply_le_traceNorm_mul_norm`, the trace-norm bound on a
nuclear operator applied to a vector, moved here from `Sec4b_Isolated`, which uses it from here.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set UniformSpace
open scoped NNReal ENNReal NumberField.AdeleRing TensorProduct Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## The explicit kernels `k₀`, `k₁`, `k₂` at order four -/

section Kernel

/-- The explicit kernel `k₀(y) = (π/2) (1 + |y|) e^{-|y|}`. -/
private def pk0 (y : ℝ) : ℝ := Real.pi / 2 * (1 + |y|) * Real.exp (-|y|)

/-- The explicit kernel `k₁(y) = -(π/2) y e^{-|y|}`. -/
private def pk1 (y : ℝ) : ℝ := -(Real.pi / 2 * y * Real.exp (-|y|))

/-- The explicit kernel `k₂(y) = -(π/2) (1 - |y|) e^{-|y|}`. -/
private def pk2 (y : ℝ) : ℝ := -(Real.pi / 2 * (1 - |y|) * Real.exp (-|y|))

private theorem pairKer_one_eq (y : ℝ) : lineFourKer 1 y = (pk1 y : ℂ) := by
  rw [lineFourKer_one, pk1]
  push_cast
  ring

private theorem pk2_continuous : Continuous pk2 := by
  unfold pk2
  fun_prop

/-- `k₂` explicitly: the derivative of `k₁` off the origin, and continuity at it. -/
private theorem pairKer_two_eq (y : ℝ) : lineFourKer 2 y = (pk2 y : ℂ) := by
  have hcont : Continuous (lineFourKer 2) := lineFourKer_continuous 2 le_rfl
  have hcont' : Continuous (fun y : ℝ ↦ (pk2 y : ℂ)) :=
    Complex.continuous_ofReal.comp pk2_continuous
  have hoff : EqOn (lineFourKer 2) (fun y : ℝ ↦ (pk2 y : ℂ)) {0}ᶜ := by
    intro t ht
    show lineFourKer 2 t = ((pk2 t : ℝ) : ℂ)
    have ht0 : t ≠ 0 := ht
    have hK := lineFourKer_hasDerivAt 1 le_rfl t
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · -- On `t < 0` the kernel `k₁` is `-(π/2) y e^{y}`.
      have hev : (lineFourKer 1) =ᶠ[𝓝 t]
          fun y : ℝ ↦ ((-(Real.pi / 2 * y * Real.exp y) : ℝ) : ℂ) := by
        filter_upwards [eventually_lt_nhds hneg] with y hy
        rw [pairKer_one_eq, pk1, abs_of_neg hy, neg_neg]
      have hf : HasDerivAt (fun y : ℝ ↦ -(Real.pi / 2 * y * Real.exp y))
          (-(Real.pi / 2 * 1 * Real.exp t + Real.pi / 2 * t * Real.exp t)) t :=
        (((hasDerivAt_id t).const_mul (Real.pi / 2)).mul (Real.hasDerivAt_exp t)).neg
      have h2 : lineFourKer 2 t = _ := (hK.congr_of_eventuallyEq hev.symm).unique hf.ofReal_comp
      rw [h2, pk2, abs_of_neg hneg]
      push_cast
      ring_nf
    · have hev : (lineFourKer 1) =ᶠ[𝓝 t]
          fun y : ℝ ↦ ((-(Real.pi / 2 * y * Real.exp (-y)) : ℝ) : ℂ) := by
        filter_upwards [eventually_gt_nhds hpos] with y hy
        rw [pairKer_one_eq, pk1, abs_of_pos hy]
      have hf : HasDerivAt (fun y : ℝ ↦ -(Real.pi / 2 * y * Real.exp (-y)))
          (-(Real.pi / 2 * 1 * Real.exp (-t) + Real.pi / 2 * t * (-Real.exp (-t)))) t := by
        have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-t) * (-1)) t :=
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        exact ((((hasDerivAt_id t).const_mul (Real.pi / 2)).mul h1).neg).congr_deriv
          (by simp only [id]; ring)
      have h2 : lineFourKer 2 t = _ := (hK.congr_of_eventuallyEq hev.symm).unique hf.ofReal_comp
      rw [h2, pk2, abs_of_pos hpos]
      push_cast
      ring_nf
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hcont hcont' hoff) y

/-- `k₀` explicitly, from `k₂ = k₀ - π e^{-|x|}`. -/
private theorem pairKer_zero_eq (y : ℝ) : lineFourKer 0 y = (pk0 y : ℂ) := by
  have h := lineFourKer_two y
  rw [pairKer_two_eq] at h
  rw [eq_sub_iff_add_eq] at h
  rw [← h, pk2, pk0]
  push_cast
  ring

end Kernel

/-! ## The Hermite identity on the kernels -/

section Hermite

/-- The denominator `sinh η cosh η + η` of the Hermite weights. -/
private def hDen (η : ℝ) : ℝ := Real.sinh η * Real.cosh η + η

/-- The weight of the values in the Hermite identity at the midpoint. -/
private def hA (η : ℝ) : ℝ := (Real.sinh η + η * Real.cosh η) / hDen η

/-- The weight of the slopes in the Hermite identity at the midpoint. -/
private def hB (η : ℝ) : ℝ := -(η * Real.sinh η) / hDen η

private theorem hDen_pos {η : ℝ} (hη : 0 < η) : 0 < hDen η := by
  unfold hDen
  have := Real.sinh_pos_iff.mpr hη
  have := Real.cosh_pos η
  positivity

/-- The order-zero Hermite combination of the kernels about the midpoint `0` of `[-η, η]`. -/
private def hG0 (η X : ℝ) : ℝ :=
  pk0 X - hA η / 2 * (pk0 (X + η) + pk0 (X - η)) + hB η / 2 * (pk1 (X - η) - pk1 (X + η))

/-- The order-one Hermite combination of the kernels about the midpoint `0` of `[-η, η]`. -/
private def hG1 (η X : ℝ) : ℝ :=
  pk1 X - hA η / 2 * (pk1 (X + η) + pk1 (X - η)) + hB η / 2 * (pk2 (X - η) - pk2 (X + η))

private theorem pk0_neg (y : ℝ) : pk0 (-y) = pk0 y := by simp [pk0]
private theorem pk1_neg (y : ℝ) : pk1 (-y) = -pk1 y := by simp [pk1]
private theorem pk2_neg (y : ℝ) : pk2 (-y) = pk2 y := by simp [pk2]

private theorem hG0_neg (η X : ℝ) : hG0 η (-X) = hG0 η X := by
  unfold hG0
  rw [show -X + η = -(X - η) by ring, show -X - η = -(X + η) by ring, pk0_neg, pk0_neg, pk0_neg,
    pk1_neg, pk1_neg]
  ring

private theorem hG1_neg (η X : ℝ) : hG1 η (-X) = -hG1 η X := by
  unfold hG1
  rw [show -X + η = -(X - η) by ring, show -X - η = -(X + η) by ring, pk1_neg, pk1_neg, pk1_neg,
    pk2_neg, pk2_neg]
  ring

private theorem hG_pos {η X : ℝ} (hη : 0 < η) (hX : η ≤ X) : hG0 η X = 0 ∧ hG1 η X = 0 := by
  have hD := hDen_pos hη
  have hcs : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  have h1 : |X| = X := abs_of_nonneg (by linarith)
  have h2 : |X + η| = X + η := abs_of_nonneg (by linarith)
  have h3 : |X - η| = X - η := abs_of_nonneg (by linarith)
  have e2 : Real.exp (-(X + η)) = Real.exp (-X) * (Real.cosh η - Real.sinh η) := by
    rw [Real.cosh_sub_sinh, ← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(X - η)) = Real.exp (-X) * (Real.cosh η + Real.sinh η) := by
    rw [Real.cosh_add_sinh, ← Real.exp_add]; ring_nf
  have hD' : Real.sinh η * Real.cosh η + η ≠ 0 := hD.ne'
  have k0 : hG0 η X * hDen η = Real.pi / 2 * Real.exp (-X) * (1 + X) * η *
      (1 - (Real.cosh η ^ 2 - Real.sinh η ^ 2)) := by
    unfold hG0 hA hB pk0 pk1 hDen
    rw [h1, h2, h3, e2, e3]
    field_simp
    ring
  have k1 : hG1 η X * hDen η = -(Real.pi / 2 * Real.exp (-X) * X * η *
      (1 - (Real.cosh η ^ 2 - Real.sinh η ^ 2))) := by
    unfold hG1 hA hB pk1 pk2 hDen
    rw [h1, h2, h3, e2, e3]
    field_simp
    ring
  rw [hcs, sub_self, mul_zero] at k0 k1
  rw [neg_zero] at k1
  exact ⟨(mul_eq_zero.mp k0).resolve_right hD.ne', (mul_eq_zero.mp k1).resolve_right hD.ne'⟩

/-- The Hermite combinations of the kernels vanish outside the open interval `(-η, η)`. -/
private theorem hG_eq_zero {η X : ℝ} (hη : 0 < η) (hX : η ≤ |X|) : hG0 η X = 0 ∧ hG1 η X = 0 := by
  rcases le_total 0 X with h0 | h0
  · rw [abs_of_nonneg h0] at hX
    exact hG_pos hη hX
  · rw [abs_of_nonpos h0] at hX
    obtain ⟨g0, g1⟩ := hG_pos hη hX
    rw [hG0_neg] at g0
    rw [hG1_neg, neg_eq_zero] at g1
    exact ⟨g0, g1⟩

/-- `η A + B = η² cosh η / (sinh η cosh η + η)`. -/
private theorem hA_mul_add_hB {η : ℝ} (hη : 0 < η) :
    η * hA η + hB η = η ^ 2 * Real.cosh η / hDen η := by
  have hD := hDen_pos hη
  unfold hA hB
  field_simp
  ring

/-- `sinh η ≤ η cosh η` for `η ≥ 0`. -/
private theorem sinh_le_mul_cosh {η : ℝ} (hη : 0 ≤ η) : Real.sinh η ≤ η * Real.cosh η := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hg (t : ℝ) : HasDerivAt g (t * Real.sinh t) t := by
    exact (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by simp only [id]; ring)
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg t).deriv]
    exact mul_nonneg (le_of_lt ht) (Real.sinh_nonneg_iff.mpr (le_of_lt ht))
  have := hmono self_mem_Ici hη hη
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

private theorem hA_nonneg {η : ℝ} (hη : 0 < η) : 0 ≤ hA η := by
  unfold hA
  have := Real.sinh_pos_iff.mpr hη
  have := Real.cosh_pos η
  exact div_nonneg (by positivity) (hDen_pos hη).le

private theorem hA_le_one {η : ℝ} (hη : 0 < η) : hA η ≤ 1 := by
  unfold hA
  rw [div_le_one (hDen_pos hη)]
  unfold hDen
  have h1 : η ≤ Real.sinh η := Real.self_le_sinh_iff.mpr hη.le
  have h2 : 1 ≤ Real.cosh η := Real.one_le_cosh η
  nlinarith

/-- On `(0, 1]`, `sinh η cosh η + η ≤ 5 η`. -/
private theorem hDen_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : hDen η ≤ 5 * η := by
  unfold hDen
  have h1 := sinh_le_mul_cosh hη.le
  have hc0 : 0 < Real.cosh η := Real.cosh_pos η
  have hc : Real.cosh η ≤ 2 := by
    have hmono : Real.cosh η ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by
      rw [abs_of_pos hη, abs_one]; exact hη1)
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he' : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [Real.cosh_eq 1] at hmono
    linarith
  have h3 : Real.sinh η * Real.cosh η ≤ η * Real.cosh η * Real.cosh η :=
    mul_le_mul_of_nonneg_right h1 hc0.le
  have h4 : Real.cosh η * Real.cosh η ≤ 4 := by nlinarith
  have h5 : η * (Real.cosh η * Real.cosh η) ≤ η * 4 := mul_le_mul_of_nonneg_left h4 hη.le
  nlinarith

/-- On `(0, 1]`, `η A + B ≥ η / 5`. -/
private theorem hA_mul_add_hB_ge {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    η / 5 ≤ η * hA η + hB η := by
  rw [hA_mul_add_hB hη, le_div_iff₀ (hDen_pos hη)]
  have := hDen_le hη hη1
  have h2 : 1 ≤ Real.cosh η := Real.one_le_cosh η
  nlinarith

end Hermite

/-! ## Moment vectors and the Hermite identity for vectors orthogonal to the theta subspace -/

section Adelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

/-- The profile `conj((iτ)^p e^{icτ}) (1 + τ²)⁻²` of the moment vector of order `p` at `c`. -/
private def pairU (c : ℝ) (p : ℕ) (τ : ℝ) : ℂ :=
  star ((Complex.I * (τ : ℂ)) ^ p * Complex.exp (((c : ℂ) * Complex.I) * (τ : ℂ))) *
    lineFourWeight τ

private theorem pairU_continuous (c : ℝ) (p : ℕ) : Continuous (pairU c p) := by
  unfold pairU lineFourWeight
  exact (continuous_star.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp
    (((continuous_const.add (continuous_pow 2)).pow 2).inv₀ fun τ ↦
      (pow_pos (by positivity : (0 : ℝ) < 1 + τ ^ 2) 2).ne'))

/-- The phase `e^{itu}` in the form `exp ((t i) u)` of the transforms on the line. -/
private theorem pair_exp_eq (t u : ℝ) :
    Complex.exp (↑(t * u) * Complex.I) = Complex.exp (((t : ℂ) * Complex.I) * (u : ℂ)) := by
  congr 1
  push_cast
  ring

/-- The moment vector of order `p ≤ 1` at `c` for the character `η`: its inner product with `v`
is `∫ v η (iL)^p e^{icL}`, and it is `conj η · pairU c p (L)`. -/
private theorem pair_moment_vec (η : PontryaginDual C𝔽) (c : ℝ) (p : ℕ) (hp : p ≤ 1) :
    ∃ r : W₄, (∀ v : W₄, ⟪r, v⟫_ℂ = ∫ y, v y * ((η y : ℂ) * ((Complex.I * (L y : ℂ)) ^ p *
        Complex.exp (((c : ℂ) * Complex.I) * (L y : ℂ)))) ∂μ𝔽) ∧
      (r : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * pairU c p (L y) := by
  have hU : Measurable (pairU c p) := (pairU_continuous c p).measurable
  have hpt (τ : ℝ) : ‖pairU c p τ‖ ^ 2 * intervalSobolevDensity (-0) 0 4 τ =
      ‖(Complex.I * (τ : ℂ)) ^ (2 * p) * lineFourWeight τ‖ := by
    have hp0 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    rw [stripSpacing_line_density_four]
    simp only [pairU, lineFourWeight, norm_mul, norm_star, norm_pow, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ((1 + τ ^ 2) ^ 2)⁻¹)]
    rw [show ((c : ℂ) * Complex.I) * (τ : ℂ) = ((c * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    field_simp
    ring
  have hUi : Integrable (fun τ ↦ ‖pairU c p τ‖ ^ 2 * intervalSobolevDensity (-0) 0 4 τ) := by
    simp_rw [hpt]
    exact (lineFourWeight_integrable (2 * p) (by omega)).norm
  refine ⟨stripVec (α := 0) (s := 4) η (pairU c p) hU hUi, fun v ↦ ?_,
    stripVec_ae η (pairU c p) hU hUi⟩
  rw [(stripVec_inner η (pairU c p) hU hUi v).2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hd : (1 + (L y : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + L y ^ 2).ne'
  simp only [pairU, lineFourWeight, star_mul', star_star, stripSpacing_line_density_four]
  rw [Complex.star_def, Complex.conj_ofReal]
  push_cast
  field_simp

/-- The kernel integral of a moment profile: `∫ pairU c p τ e^{ixτ} τ^n = (-1)^p (-i)^n k_{p+n}(x - c)`. -/
private theorem pairU_integral (c : ℝ) (p n : ℕ) (x : ℝ) :
    ∫ τ : ℝ, pairU c p τ * Complex.exp (((x : ℂ) * Complex.I) * (τ : ℂ)) * (τ : ℂ) ^ n =
      (-1) ^ p * (-Complex.I) ^ n * lineFourKer (p + n) (x - c) := by
  unfold lineFourKer
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  have hII : (-Complex.I) ^ n * Complex.I ^ n = 1 := by
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  have hstar : star ((Complex.I * (τ : ℂ)) ^ p * Complex.exp (((c : ℂ) * Complex.I) * (τ : ℂ))) =
      (-1) ^ p * (Complex.I * (τ : ℂ)) ^ p * Complex.exp (((-c : ℝ) : ℂ) * Complex.I * (τ : ℂ)) := by
    simp only [star_mul', star_pow, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    rw [show -Complex.I * (τ : ℂ) = (-1) * (Complex.I * (τ : ℂ)) by ring, mul_pow]
    congr 2
    push_cast
    ring
  have hexp : Complex.exp (((-c : ℝ) : ℂ) * Complex.I * (τ : ℂ)) *
      Complex.exp (((x : ℂ) * Complex.I) * (τ : ℂ)) = Complex.exp (↑((x - c) * τ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  beta_reduce
  unfold pairU
  rw [hstar]
  calc (-1) ^ p * (Complex.I * ↑τ) ^ p * Complex.exp (↑(-c) * Complex.I * ↑τ) * lineFourWeight τ *
        Complex.exp (↑x * Complex.I * ↑τ) * ↑τ ^ n
      = (-1) ^ p * ((-Complex.I) ^ n * Complex.I ^ n) * (Complex.I * ↑τ) ^ p * (τ : ℂ) ^ n *
          lineFourWeight τ * (Complex.exp (↑(-c) * Complex.I * ↑τ) *
            Complex.exp (↑x * Complex.I * ↑τ)) := by rw [hII]; ring
    _ = _ := by rw [hexp]; ring

open Classical in
/-- The jets of a moment vector: of its own type, `c (-1)^p (-i)^n k_{p+n}(x - c)`; of another
type, zero. -/
private theorem pair_moment_jet (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (ω ω' : PontryaginDual (ideleClassNorm F).ker) (c : ℝ)
    (p : ℕ) {r : W₄} (hr : (r : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star ((χ ω) y : ℂ) * pairU c p (L y))
    (x : ℝ) (n : ℕ) :
    ∫ y, r y * spectralZeroJet (χ ω') 0 x n y ∂μ𝔽 =
      if ω' = ω then
        (lineTwoScalar F : ℂ) * ((-1) ^ p * (-Complex.I) ^ n * lineFourKer (p + n) (x - c))
      else 0 := by
  split_ifs with h
  · subst h
    have hone (y : C𝔽) : star ((χ ω') y : ℂ) * ((χ ω') y : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    calc ∫ y, r y * spectralZeroJet (χ ω') 0 x n y ∂μ𝔽
        = ∫ y, (fun τ : ℝ ↦ pairU c p τ * Complex.exp (((x : ℂ) * Complex.I) * (τ : ℂ)) *
            (τ : ℂ) ^ n) (L y) ∂μ𝔽 := by
          refine integral_congr_ae (hr.mono fun y hy ↦ ?_)
          dsimp only at hy ⊢
          rw [hy, lineFour_spectralZeroJet_eq, pair_exp_eq]
          linear_combination (pairU c p (L y) * Complex.exp (((x : ℂ) * Complex.I) * (L y : ℂ)) *
            (L y : ℂ) ^ n) * hone y
      _ = (lineTwoScalar F : ℂ) * ((-1) ^ p * (-Complex.I) ^ n * lineFourKer (p + n) (x - c)) := by
          rw [lineTwo_integral_comp_log (fun τ : ℝ ↦ pairU c p τ *
            Complex.exp (((x : ℂ) * Complex.I) * (τ : ℂ)) * (τ : ℂ) ^ n) (by
            exact (((pairU_continuous c p).mul (by fun_prop : Continuous fun τ : ℝ ↦
              Complex.exp (((x : ℂ) * Complex.I) * (τ : ℂ)))).mul
                (by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) ^ n)).aestronglyMeasurable),
            pairU_integral, Complex.real_smul]
  · obtain ⟨k, hk⟩ : ∃ k : (ideleClassNorm F).ker, ω k ≠ ω' k := by
      by_contra! hall
      exact h (ContinuousMonoidHom.ext fun k ↦ (hall k).symm)
    have hk' : ((χ ω) k.val : ℂ) ≠ ((χ ω') k.val : ℂ) := by
      rw [show (χ ω) k.val = ω k from DFunLike.congr_fun (hχ ω) k,
        show (χ ω') k.val = ω' k from DFunLike.congr_fun (hχ ω') k]
      exact fun h' ↦ hk (Circle.ext h')
    calc ∫ y, r y * spectralZeroJet (χ ω') 0 x n y ∂μ𝔽
        = ∫ y, star ((χ ω) y : ℂ) * (fun τ : ℝ ↦ pairU c p τ *
            Complex.exp (((x : ℂ) * Complex.I) * (τ : ℂ)) * (τ : ℂ) ^ n) (L y) *
              ((χ ω') y : ℂ) ∂μ𝔽 := by
          refine integral_congr_ae (hr.mono fun y hy ↦ ?_)
          dsimp only at hy ⊢
          rw [hy, lineFour_spectralZeroJet_eq, pair_exp_eq]
          ring
      _ = 0 := lineTwo_integral_orthogonal k hk' (fun τ : ℝ ↦ pairU c p τ *
            Complex.exp (((x : ℂ) * Complex.I) * (τ : ℂ)) * (τ : ℂ) ^ n)

/-- The Hermite identity on the line at order four. Let `lo < hi` be such that no retained jet of
type `ω` has its ordinate in `(lo, hi)`. Then every vector `v` orthogonal to the theta subspace
satisfies, with `m` the midpoint and `η = (hi - lo)/2`,
`F(m) = (A/2) (F(lo) + F(hi)) + (B/2) (F'(hi) - F'(lo))`, where `F(t) = ∫ v χ_ω e^{itL}`,
`F'(t) = ∫ v χ_ω (iL) e^{itL}`, `A = (sinh η + η cosh η) / D`, `B = -η sinh η / D` and
`D = sinh η cosh η + η`. The vector representing the difference of the two sides has, at every
jet of type `ω`, the jet of `c (k(· - m) - (A/2)(k(· - lo) + k(· - hi)) + (B/2)(k'(· - hi) -
k'(· - lo)))`, which vanishes outside `(lo, hi)` (`hG_eq_zero`); so it lies in the theta subspace. -/
private theorem pair_hermite (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 4 → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (ω : PontryaginDual (ideleClassNorm F).ker) {lo hi : ℝ} (hlt : lo < hi)
    (hgap : ∀ l : SpectralStripJetIndex χ a 0 4, l.val.1 = ω →
      l.val.2.2.1 ≤ lo ∨ hi ≤ l.val.2.2.1)
    (v : W₄) (hv : v ∈ (globalThetaSobolev F a hI hs)ᗮ) :
    (∫ y, v y * (((χ ω) y : ℂ) * Complex.exp ((((lo + hi) / 2 : ℝ) : ℂ) * Complex.I *
        (L y : ℂ))) ∂μ𝔽) =
      ((hA ((hi - lo) / 2) / 2 : ℝ) : ℂ) *
          ((∫ y, v y * (((χ ω) y : ℂ) * Complex.exp (((lo : ℂ) * Complex.I) * (L y : ℂ))) ∂μ𝔽) +
            ∫ y, v y * (((χ ω) y : ℂ) * Complex.exp (((hi : ℂ) * Complex.I) * (L y : ℂ))) ∂μ𝔽) +
        ((hB ((hi - lo) / 2) / 2 : ℝ) : ℂ) *
          ((∫ y, v y * (((χ ω) y : ℂ) * ((Complex.I * (L y : ℂ)) *
              Complex.exp (((hi : ℂ) * Complex.I) * (L y : ℂ)))) ∂μ𝔽) -
            ∫ y, v y * (((χ ω) y : ℂ) * ((Complex.I * (L y : ℂ)) *
              Complex.exp (((lo : ℂ) * Complex.I) * (L y : ℂ)))) ∂μ𝔽) := by
  set η := (hi - lo) / 2 with hηdef
  set m := (lo + hi) / 2 with hmdef
  have hη : 0 < η := by rw [hηdef]; linarith
  obtain ⟨ρm, hρm, hρm'⟩ := pair_moment_vec (χ ω) m 0 (by norm_num)
  obtain ⟨ρl, hρl, hρl'⟩ := pair_moment_vec (χ ω) lo 0 (by norm_num)
  obtain ⟨ρh, hρh, hρh'⟩ := pair_moment_vec (χ ω) hi 0 (by norm_num)
  obtain ⟨σl, hσl, hσl'⟩ := pair_moment_vec (χ ω) lo 1 le_rfl
  obtain ⟨σh, hσh, hσh'⟩ := pair_moment_vec (χ ω) hi 1 le_rfl
  set cA : ℂ := ((hA η / 2 : ℝ) : ℂ) with hcA
  set cB : ℂ := ((hB η / 2 : ℝ) : ℂ) with hcB
  set N := globalThetaSobolev F a hI hs with hN
  set r : W₄ := ρm - cA • (ρl + ρh) - cB • (σh - σl) with hr
  have happ (l : SpectralStripJetIndex χ a 0 4) (w : W₄) : f l (N.mkQ w) =
      ∫ g, w g * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 l.val.2.2.2 g ∂μ𝔽 := by
    rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hb.2 l) w,
      (lineFour_jetIndex_data χ l).1]
  have hmem : r ∈ N := by
    have hq : N.mkQ r = 0 := by
      apply lineMid_eq_of_coords x f hb.1
      intro l
      rw [map_zero]
      have hlin : f l (N.mkQ r) = f l (N.mkQ ρm) - cA * (f l (N.mkQ ρl) + f l (N.mkQ ρh)) -
          cB * (f l (N.mkQ σh) - f l (N.mkQ σl)) := by
        simp only [hr, map_sub, map_add, map_smul, smul_eq_mul]
      rw [hlin, happ, happ, happ, happ, happ, pair_moment_jet χ hχ ω _ m 0 hρm',
        pair_moment_jet χ hχ ω _ lo 0 hρl', pair_moment_jet χ hχ ω _ hi 0 hρh',
        pair_moment_jet χ hχ ω _ lo 1 hσl', pair_moment_jet χ hχ ω _ hi 1 hσh']
      split_ifs with hl
      · set X := l.val.2.2.1 - m with hX
        have hXl : l.val.2.2.1 - lo = X + η := by rw [hX, hmdef, hηdef]; ring
        have hXh : l.val.2.2.1 - hi = X - η := by rw [hX, hmdef, hηdef]; ring
        have hXη : η ≤ |X| := by
          rcases hgap l hl with h | h
          · rw [abs_of_nonpos (by rw [hX, hmdef]; linarith)]
            rw [hX, hmdef, hηdef]; linarith
          · rw [abs_of_nonneg (by rw [hX, hmdef]; linarith)]
            rw [hX, hmdef, hηdef]; linarith
        obtain ⟨g0, g1⟩ := hG_eq_zero hη hXη
        have hn := (lineFour_jetIndex_data χ l).2
        rw [hXl, hXh]
        interval_cases h : l.val.2.2.2
        · have e0 : ((hG0 η X : ℝ) : ℂ) = 0 := by rw [g0]; simp
          unfold hG0 at e0
          push_cast at e0
          simp only [Nat.add_zero, zero_add, pow_zero, pow_one, one_mul, mul_one,
            pairKer_zero_eq, pairKer_one_eq, hcA, hcB]
          push_cast
          linear_combination (lineTwoScalar F : ℂ) * e0
        · have e1 : ((hG1 η X : ℝ) : ℂ) = 0 := by rw [g1]; simp
          unfold hG1 at e1
          push_cast at e1
          simp only [Nat.reduceAdd, zero_add, pow_zero, pow_one, one_mul,
            pairKer_one_eq, pairKer_two_eq, hcA, hcB]
          push_cast
          linear_combination (lineTwoScalar F : ℂ) * (-Complex.I) * e1
      · simp
    exact (Submodule.Quotient.mk_eq_zero N).mp hq
  have h0 : ⟪r, v⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hv
  rw [hr, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_add_left,
    inner_sub_left, hρm, hρl, hρh, hσl, hσh, hcA, hcB, Complex.conj_ofReal,
    Complex.conj_ofReal] at h0
  simp only [pow_zero, one_mul, pow_one] at h0
  rw [hcA, hcB]
  linear_combination h0

local notation "tr(" v ", " ψ ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ))) ∂μ𝔽
local notation "tr'(" v ", " ψ ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * ((Complex.I * (L g : ℂ)) *
    Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))) ∂μ𝔽

/-- The transforms on the line are additive in the vector. -/
private theorem pair_tr_sub (ψ : PontryaginDual C𝔽) (t : ℝ) (v w : W₄) :
    tr(v - w, ψ, t) = tr(v, ψ, t) - tr(w, ψ, t) ∧ tr'(v - w, ψ, t) = tr'(v, ψ, t) - tr'(w, ψ, t) := by
  obtain ⟨r, hr, -⟩ := pair_moment_vec ψ t 0 (by norm_num)
  obtain ⟨r', hr', -⟩ := pair_moment_vec ψ t 1 le_rfl
  have h0 := hr (v - w)
  have h1 := hr' (v - w)
  rw [inner_sub_right, hr v, hr w] at h0
  rw [inner_sub_right, hr' v, hr' w] at h1
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  exact ⟨h0.symm, h1.symm⟩

/-- Convolution by the test multiplies the transform on the line by the Mellin transform of the
test, and, by the product rule, its derivative by `M' F + M F'`. -/
private theorem pair_conv (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4) (φ : BruhatCompactSupport C𝔽)
    (ψ : PontryaginDual C𝔽) (hMd : Differentiable ℝ (lineMellin ψ φ)) (v : W₄) (t : ℝ) :
    tr(hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v, ψ, t) =
        lineMellin ψ φ t * tr(v, ψ, t) ∧
      tr'(hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v, ψ, t) =
        deriv (lineMellin ψ φ) t * tr(v, ψ, t) + lineMellin ψ φ t * tr'(v, ψ, t) := by
  have hconv (t : ℝ) :
      tr(hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v, ψ, t) =
        lineMellin ψ φ t * tr(v, ψ, t) := by
    have hw : Integrable (fun τ : ℝ ↦
        Real.exp (2 * ((t : ℂ) * Complex.I).re * τ) * (intervalSobolevDensity (-0) 0 4 τ)⁻¹) := by
      simpa using stripSpacing_line_integrable (s := 4) (by norm_num)
    exact stripSpacing_conv_of_integrable hI hs φ ψ hw v
  refine ⟨hconv t, ?_⟩
  have hA := (stripSpacing_line_hasDerivAt (by norm_num : (3 : ℝ) < 4) ψ
    (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v) t).2
  have hv := (stripSpacing_line_hasDerivAt (by norm_num : (3 : ℝ) < 4) ψ v t).2
  have hprod := (hMd t).hasDerivAt.mul hv
  rw [show (fun t : ℝ ↦ tr(hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs
    φ v, ψ, t)) = fun t ↦ lineMellin ψ φ t * tr(v, ψ, t) from funext hconv] at hA
  exact hA.unique hprod

/-- If the transform of `y` and its derivative vanish at `γ`, then at `t` the transform is at most
`‖y‖ (5 π c |t - γ|)^{1/2} |t - γ|`: the derivative is Hölder of order `1/2`
(`stripSpacing_line_four_holder`). -/
private theorem pair_holder (ψ : PontryaginDual C𝔽) (y : W₄) {γ : ℝ} (h0 : tr(y, ψ, γ) = 0)
    (h1 : tr'(y, ψ, γ) = 0) (t : ℝ) :
    ‖tr(y, ψ, t)‖ ≤
      ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * (5 * Real.pi * |t - γ|)) * |t - γ| := by
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hd (s : ℝ) := (stripSpacing_line_hasDerivAt (by norm_num : (3 : ℝ) < 4) ψ y s).2
  have hbound : ∀ s ∈ uIcc γ t, ‖tr'(y, ψ, s)‖ ≤
      ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * (5 * Real.pi * |t - γ|)) := by
    intro s hs
    have h := stripSpacing_line_deriv_sub_le (by norm_num : (3 : ℝ) < 4) ψ y s γ
    rw [h1, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine (stripSpacing_line_four_holder (s - γ)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have h := (convex_uIcc γ t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hd s).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, Real.norm_eq_abs] at h
  exact h

/-- The final arithmetic of the multiple-pair bound: from
`H = σ (M'/2) (η A + B) + (A/2) r` with `|σ| = 1`, `‖H‖ ≤ K η`, `‖r‖ ≤ B₂ η²`, `0 ≤ A ≤ 1` and
`η A + B ≥ η/5`, it follows that `‖M'‖ ≤ 10 K + 5 B₂ η`. -/
private theorem pair_final {η A Bc K B₂ : ℝ} {Hm r M' σ : ℂ} (hσ : ‖σ‖ = 1) (hη : 0 < η)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hAB : η / 5 ≤ η * A + Bc) (hHm : ‖Hm‖ ≤ K * η)
    (hr : ‖r‖ ≤ B₂ * η ^ 2)
    (heq : Hm = σ * (M' / 2) * ((η * A + Bc : ℝ) : ℂ) + ((A / 2 : ℝ) : ℂ) * r) :
    ‖M'‖ ≤ 10 * K + 5 * B₂ * η := by
  have hpos : 0 < η * A + Bc := lt_of_lt_of_le (by positivity) hAB
  have h1 : ‖σ * (M' / 2) * ((η * A + Bc : ℝ) : ℂ)‖ = ‖M'‖ * (η * A + Bc) / 2 := by
    rw [norm_mul, norm_mul, hσ, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    norm_num
    ring
  have h2 : ‖σ * (M' / 2) * ((η * A + Bc : ℝ) : ℂ)‖ ≤ K * η + A / 2 * (B₂ * η ^ 2) := by
    rw [show σ * (M' / 2) * ((η * A + Bc : ℝ) : ℂ) = Hm - ((A / 2 : ℝ) : ℂ) * r by
      rw [heq]; ring]
    refine (norm_sub_le _ _).trans (add_le_add hHm ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  rw [h1] at h2
  have hB2 : 0 ≤ B₂ := by
    by_contra hneg
    push Not at hneg
    have : B₂ * η ^ 2 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith [norm_nonneg r]
  have h3 : ‖M'‖ * (η / 5) ≤ ‖M'‖ * (η * A + Bc) := mul_le_mul_of_nonneg_left hAB (norm_nonneg _)
  have h4 : A / 2 * (B₂ * η ^ 2) ≤ 1 / 2 * (B₂ * η ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : ‖M'‖ * η ≤ (10 * K + 5 * B₂ * η) * η := by nlinarith
  exact le_of_mul_le_mul_right h5 hη

open Classical in
/-- The coordinate of a moment vector at a retained jet (`pair_moment_jet` through the jet
functional). -/
private theorem pair_moment_coord (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ 4) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (ω : PontryaginDual (ideleClassNorm F).ker) (c : ℝ) (p : ℕ) {r : W₄}
    (hr : (r : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star ((χ ω) y : ℂ) * pairU c p (L y))
    (l : SpectralStripJetIndex χ a 0 4) :
    f l ((globalThetaSobolev F a hI hs).mkQ r) =
      if l.val.1 = ω then (lineTwoScalar F : ℂ) *
        ((-1) ^ p * (-Complex.I) ^ l.val.2.2.2 * lineFourKer (p + l.val.2.2.2) (l.val.2.2.1 - c))
      else 0 := by
  rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hf l) r, (lineFour_jetIndex_data χ l).1]
  exact pair_moment_jet χ hχ ω l.val.1 c p hr l.val.2.2.1 l.val.2.2.2

/-- A retained jet of order zero is the transform on the line. -/
private theorem pair_jet_tr (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (l : SpectralStripJetIndex χ a 0 4) {ω : PontryaginDual (ideleClassNorm F).ker} {t : ℝ}
    (hl : l.val.1 = ω ∧ l.val.2.2.1 = t ∧ l.val.2.2.2 = 0) (v : W₄) :
    f l ((globalThetaSobolev F a hI hs).mkQ v) = tr(v, χ ω, t) := by
  rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hf l) v, (lineFour_jetIndex_data χ l).1,
    hl.1, hl.2.1, hl.2.2]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  simp only [lineFour_spectralZeroJet_eq, pair_exp_eq, pow_zero, mul_one]

/-- A retained jet of order one is `-i` times the derivative of the transform on the line. -/
private theorem pair_jet_tr1 (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (l : SpectralStripJetIndex χ a 0 4) {ω : PontryaginDual (ideleClassNorm F).ker} {t : ℝ}
    (hl : l.val.1 = ω ∧ l.val.2.2.1 = t ∧ l.val.2.2.2 = 1) (v : W₄) :
    tr'(v, χ ω, t) = Complex.I * f l ((globalThetaSobolev F a hI hs).mkQ v) := by
  rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hf l) v, (lineFour_jetIndex_data χ l).1,
    hl.1, hl.2.1, hl.2.2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  simp only [lineFour_spectralZeroJet_eq, pair_exp_eq, pow_one]
  ring

/-- The data of the lifts at a pair of zeros that both keep two jets. Let `u₀` be the lift of the
basis vector at the jet `j₀` of order zero at `γ`, and `y = G(A(φ) u₀)` its output. The jets of
`u₀` at `γ` and `γ'` (orders zero and one) are `1, 0, 0, 0`, those of `y` vanish, and `u₀` and
`A(φ) u₀ - y` are orthogonal to the theta subspace. -/
private theorem pair_data (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (x : SpectralStripJetIndex χ a 0 4 → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (φ : BruhatCompactSupport C𝔽) (ω : PontryaginDual (ideleClassNorm F).ker) {γ γ' : ℝ}
    (hne : γ' ≠ γ) (j₀ j₁ j₀' j₁' : SpectralStripJetIndex χ a 0 4)
    (h₀ : j₀.val.1 = ω ∧ j₀.val.2.2.1 = γ ∧ j₀.val.2.2.2 = 0)
    (h₁ : j₁.val.1 = ω ∧ j₁.val.2.2.1 = γ ∧ j₁.val.2.2.2 = 1)
    (h₀' : j₀'.val.1 = ω ∧ j₀'.val.2.2.1 = γ' ∧ j₀'.val.2.2.2 = 0)
    (h₁' : j₁'.val.1 = ω ∧ j₁'.val.2.2.1 = γ' ∧ j₁'.val.2.2.2 = 1)
    (u₀ y : W₄) (hu₀ : u₀ = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j₀)).val)
    (hy : y = geometricProjection (F := F) a hα hs
      (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ u₀)) :
    u₀ ∈ (globalThetaSobolev F a hI hs)ᗮ ∧
    hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ u₀ - y ∈
      (globalThetaSobolev F a hI hs)ᗮ ∧
    tr(u₀, χ ω, γ) = 1 ∧ tr'(u₀, χ ω, γ) = 0 ∧ tr(u₀, χ ω, γ') = 0 ∧ tr'(u₀, χ ω, γ') = 0 ∧
    tr(y, χ ω, γ) = 0 ∧ tr'(y, χ ω, γ) = 0 ∧ tr(y, χ ω, γ') = 0 ∧ tr'(y, χ ω, γ') = 0 := by
  set N := globalThetaSobolev F a hI hs with hN
  have htr0 (l : SpectralStripJetIndex χ a 0 4) {t : ℝ}
      (hl : l.val.1 = ω ∧ l.val.2.2.1 = t ∧ l.val.2.2.2 = 0) (v : W₄) :
      f l (N.mkQ v) = tr(v, χ ω, t) := pair_jet_tr a hα hI hs χ f hb.2 l hl v
  have htr1 (l : SpectralStripJetIndex χ a 0 4) {t : ℝ}
      (hl : l.val.1 = ω ∧ l.val.2.2.1 = t ∧ l.val.2.2.2 = 1) (v : W₄) :
      tr'(v, χ ω, t) = Complex.I * f l (N.mkQ v) := pair_jet_tr1 a hα hI hs χ f hb.2 l hl v
  have hne01 : j₀ ≠ j₁ := fun h ↦ by
    have := congrArg (fun l : SpectralStripJetIndex χ a 0 4 ↦ l.val.2.2.2) h
    simp only [h₀.2.2, h₁.2.2] at this
    exact absurd this (by norm_num)
  have hne0' (l : SpectralStripJetIndex χ a 0 4) (hl : l.val.2.2.1 = γ') : j₀ ≠ l := fun h ↦ by
    have := congrArg (fun l : SpectralStripJetIndex χ a 0 4 ↦ l.val.2.2.1) h
    simp only [h₀.2.1, hl] at this
    exact hne this.symm
  have hsec : N.mkQ u₀ = x j₀ := by
    rw [hu₀]
    exact (N.quotientEquivOrthogonal_symm_eq_mk _ (N.quotientEquivOrthogonal _).property).symm.trans
      (N.quotientEquivOrthogonal.symm_apply_apply _)
  have hymem : y ∈ N := by rw [hy]; exact N.starProjection_apply_mem _
  have hq : N.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hymem
  have hfy (l : SpectralStripJetIndex χ a 0 4) : f l (N.mkQ y) = 0 := by
    rw [hq]; exact (f l).map_zero
  refine ⟨by rw [hu₀]; exact (N.quotientEquivOrthogonal _).property,
    by rw [hy]; exact N.sub_starProjection_mem_orthogonal _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← htr0 j₀ h₀, hsec]; exact hb.1.1 _
  · rw [htr1 j₁ h₁, hsec, hb.1.2.1 _ _ hne01, mul_zero]
  · rw [← htr0 j₀' h₀', hsec]; exact hb.1.2.1 _ _ (hne0' _ h₀'.2.1)
  · rw [htr1 j₁' h₁', hsec, hb.1.2.1 _ _ (hne0' _ h₁'.2.1), mul_zero]
  · rw [← htr0 j₀ h₀]; exact hfy _
  · rw [htr1 j₁ h₁, hfy, mul_zero]
  · rw [← htr0 j₀' h₀']; exact hfy _
  · rw [htr1 j₁' h₁', hfy, mul_zero]

/-- The analytic core of the multiple-pair bound. Let `γ ≠ γ'` with `|γ' - γ| ≤ 2`, let no
retained jet of type `ω` lie strictly closer to `γ` than `γ'`, and let `u` and `w - y` be
orthogonal to the theta subspace, where the transforms of `w` are `M F_u` and `(M F_u)'`, with
jets `1, 0, 0, 0` for `u` and `0, 0, 0, 0` for `y` at `γ, γ'`. Then
`|M'(γ)| ≤ 10 ‖y‖ (5 π c η)^{1/2} + 5 B₂ η`, with `η = |γ' - γ|/2`. -/
private theorem pair_analytic (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 4 → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 4 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (ω : PontryaginDual (ideleClassNorm F).ker) {γ γ' B₂ : ℝ}
    (hne : γ' ≠ γ) (hh2 : |γ' - γ| ≤ 2)
    (hgap : ∀ l : SpectralStripJetIndex χ a 0 4, l.val.1 = ω →
      l.val.2.2.1 = γ ∨ |γ' - γ| ≤ |l.val.2.2.1 - γ|)
    (M : ℝ → ℂ) (hMd : Differentiable ℝ M)
    (hM2 : ∀ s t, ‖deriv M s - deriv M t‖ ≤ B₂ * |s - t|)
    (u w y : W₄) (hu : u ∈ (globalThetaSobolev F a hI hs)ᗮ)
    (hw : w - y ∈ (globalThetaSobolev F a hI hs)ᗮ)
    (hc : ∀ t : ℝ, tr(w, χ ω, t) = M t * tr(u, χ ω, t) ∧
      tr'(w, χ ω, t) = deriv M t * tr(u, χ ω, t) + M t * tr'(u, χ ω, t))
    (hF0 : tr(u, χ ω, γ) = 1) (hF1 : tr'(u, χ ω, γ) = 0)
    (hF0' : tr(u, χ ω, γ') = 0) (hF1' : tr'(u, χ ω, γ') = 0)
    (hY0 : tr(y, χ ω, γ) = 0) (hY1 : tr'(y, χ ω, γ) = 0)
    (hY0' : tr(y, χ ω, γ') = 0) (hY1' : tr'(y, χ ω, γ') = 0) :
    ‖deriv M γ‖ ≤
      10 * (‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * (5 * Real.pi * (|γ' - γ| / 2)))) +
        5 * B₂ * (|γ' - γ| / 2) := by
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = |γ' - γ| / 2 := ⟨_, rfl⟩
  rw [← hηdef]
  have hη : 0 < η := by rw [hηdef]; have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
  have hη1 : η ≤ 1 := by rw [hηdef]; linarith
  have hsub (t : ℝ) := pair_tr_sub (χ ω) t w y
  have hmid : |(γ + γ') / 2 - γ| = η := by
    rw [hηdef, show (γ + γ') / 2 - γ = (γ' - γ) / 2 by ring, abs_div, abs_two]
  have hHm : ‖tr(y, χ ω, ((γ + γ') / 2 : ℝ))‖ ≤
      ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * (5 * Real.pi * η)) * η := by
    have h := pair_holder (χ ω) y hY0 hY1 ((γ + γ') / 2)
    rwa [hmid] at h
  have hdata (t : ℝ) : tr(w - y, χ ω, t) = M t * tr(u, χ ω, t) - tr(y, χ ω, t) ∧
      tr'(w - y, χ ω, t) = deriv M t * tr(u, χ ω, t) + M t * tr'(u, χ ω, t) - tr'(y, χ ω, t) := by
    rw [(hsub t).1, (hsub t).2, (hc t).1, (hc t).2]
    exact ⟨rfl, rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `γ' < γ`: the interval is `[γ', γ]` and the midpoint is `γ - η`.
    have hηeq : (γ - γ') / 2 = η := by rw [hηdef, abs_of_neg (by linarith)]; ring
    have hgap' : ∀ l : SpectralStripJetIndex χ a 0 4, l.val.1 = ω →
        l.val.2.2.1 ≤ γ' ∨ γ ≤ l.val.2.2.1 := by
      intro l hl
      rcases hgap l hl with h | h
      · exact Or.inr h.ge
      · rw [abs_of_neg (by linarith : γ' - γ < 0)] at h
        rcases le_total γ l.val.2.2.1 with h' | h'
        · exact Or.inr h'
        · rw [abs_of_nonpos (by linarith)] at h
          exact Or.inl (by linarith)
    have HU := pair_hermite a hα hI hs χ hχ x f hb ω hlt hgap' u hu
    have HW := pair_hermite a hα hI hs χ hχ x f hb ω hlt hgap' (w - y) hw
    rw [hηeq] at HU HW
    rw [(hdata γ).1, (hdata γ').1, (hdata γ).2, (hdata γ').2,
      hF0, hF1, hF0', hF1', hY0, hY1, hY0', hY1'] at HW
    rw [hF0, hF1, hF0', hF1'] at HU
    have hT := lineMid_taylor hMd hM2 γ (-η)
    rw [neg_sq] at hT
    have hm : (γ' + γ) / 2 = γ + -η := by rw [← hηeq]; ring
    have hy : tr(y, χ ω, ((γ + γ') / 2 : ℝ)) = M ((γ' + γ) / 2) * tr(u, χ ω, ((γ' + γ) / 2 : ℝ)) -
        tr(w - y, χ ω, ((γ' + γ) / 2 : ℝ)) := by
      rw [add_comm γ γ', (hdata _).1]; ring
    refine pair_final (σ := -1) (r := M (γ + -η) - M γ - ((-η : ℝ) : ℂ) * deriv M γ) (by simp) hη
      (hA_nonneg hη) (hA_le_one hη) (hA_mul_add_hB_ge hη hη1) hHm hT ?_
    rw [hy, HU, HW, hm]
    push_cast
    ring
  · -- `γ < γ'`: the interval is `[γ, γ']` and the midpoint is `γ + η`.
    have hηeq : (γ' - γ) / 2 = η := by rw [hηdef, abs_of_pos (by linarith)]
    have hgap' : ∀ l : SpectralStripJetIndex χ a 0 4, l.val.1 = ω →
        l.val.2.2.1 ≤ γ ∨ γ' ≤ l.val.2.2.1 := by
      intro l hl
      rcases hgap l hl with h | h
      · exact Or.inl h.le
      · rw [abs_of_pos (by linarith : 0 < γ' - γ)] at h
        rcases le_total l.val.2.2.1 γ with h' | h'
        · exact Or.inl h'
        · rw [abs_of_nonneg (by linarith)] at h
          exact Or.inr (by linarith)
    have HU := pair_hermite a hα hI hs χ hχ x f hb ω hgt hgap' u hu
    have HW := pair_hermite a hα hI hs χ hχ x f hb ω hgt hgap' (w - y) hw
    rw [hηeq] at HU HW
    rw [(hdata γ).1, (hdata γ').1, (hdata γ).2, (hdata γ').2,
      hF0, hF1, hF0', hF1', hY0, hY1, hY0', hY1'] at HW
    rw [hF0, hF1, hF0', hF1'] at HU
    have hT := lineMid_taylor hMd hM2 γ η
    have hm : (γ + γ') / 2 = γ + η := by rw [← hηeq]; ring
    have hy : tr(y, χ ω, ((γ + γ') / 2 : ℝ)) = M ((γ + γ') / 2) * tr(u, χ ω, ((γ + γ') / 2 : ℝ)) -
        tr(w - y, χ ω, ((γ + γ') / 2 : ℝ)) := by
      rw [(hdata _).1]; ring
    refine pair_final (σ := 1) (r := M (γ + η) - M γ - (η : ℂ) * deriv M γ) (by simp) hη
      (hA_nonneg hη) (hA_le_one hη) (hA_mul_add_hB_ge hη hη1) hHm hT ?_
    rw [hy, HU, HW, hm]
    push_cast
    ring

/-- The row bound from a block of rank-one operators: if a vector `ρ` is seen by the functional
of index `m₀` only, with value `κ = ‖ρ‖² > 0`, then `‖w m₀‖ κ^{1/2} ≤ B`. -/
private theorem pair_row_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (Λ : Fin n → StrongDual ℂ E) (w : Fin n → E) {B κ : ℝ} (ρ : E) (m₀ : Fin n)
    (hbd : ‖∑ m, Λ m ρ • w m‖ ≤ B * ‖ρ‖) (h0 : ∀ m, m ≠ m₀ → Λ m ρ = 0) (hκ : 0 < κ)
    (hΛ : Λ m₀ ρ = (κ : ℂ)) (hρ : ‖ρ‖ ^ 2 = κ) :
    ‖w m₀‖ * Real.sqrt κ ≤ B := by
  rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by rw [h0 m hm, zero_smul]) (by simp), hΛ,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hκ.le] at hbd
  have hρ' : ‖ρ‖ = Real.sqrt κ := by rw [← hρ, Real.sqrt_sq (norm_nonneg ρ)]
  rw [hρ'] at hbd
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hss : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  have h3 : ‖w m₀‖ * Real.sqrt κ * Real.sqrt κ = κ * ‖w m₀‖ := by rw [mul_assoc, hss, mul_comm]
  have : (‖w m₀‖ * Real.sqrt κ) * Real.sqrt κ ≤ B * Real.sqrt κ := by linarith
  exact le_of_mul_le_mul_right this hs

end Adelic

/-! ## Every pair of zeros at order four -/

section AllPairs

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "lorder(" χ ", " a ", " p ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (p).1))
    (((a : ℝ) : ℂ) + (((p).2 : ℝ) : ℂ) * Complex.I)
local notation "mellin(" φ ", " η ", " w ")" =>
  (∫ g : C𝔽, (φ).val g * ideleClassNormTwist (η) (w) g ∂μ𝔽)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the spacing bounds at pairs of zeros, #7406).
A zero `a + iγ` on the line `Re = a` that has another zero `a + iγ'` of its angular type has a
nearest one: a zero `a + iγ_q` of the type, other than itself, with `|γ_q - γ| ≤ |γ' - γ|` and
`|γ_q - γ| ≤ |γ_r - γ|` for every zero `a + iγ_r` of the type other than `a + iγ`.
Reconstruction: The paper does not state this; the zeros of one type at bounded height are
finitely many (`lineSep_zeros_finite`), and the nearest is a minimum over a finite set. It was
the private `pair_nearest` of this file. -/
theorem lineSep_exists_nearestZero (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (p p' : PontryaginDual C₁ × ℝ) (hsame : p'.1 = p.1) (hne : p' ≠ p)
    (hz' : 0 < lorder(χ, a, p')) :
    ∃ q : PontryaginDual C₁ × ℝ, q.1 = p.1 ∧ q ≠ p ∧ 0 < lorder(χ, a, q) ∧
      |q.2 - p.2| ≤ |p'.2 - p.2| ∧
      ∀ r : PontryaginDual C₁ × ℝ, r.1 = p.1 → r ≠ p → 0 < lorder(χ, a, r) →
        |q.2 - p.2| ≤ |r.2 - p.2| := by
  have hne2 (r : PontryaginDual C₁ × ℝ) (hr : r.1 = p.1) (hrp : r ≠ p) : r.2 ≠ p.2 :=
    fun h ↦ hrp (Prod.ext hr h)
  have htri (t : ℝ) : |t| ≤ |p.2| + |t - p.2| := by
    have := abs_add_le p.2 (t - p.2)
    rwa [add_sub_cancel] at this
  let S : Set ℝ := {t : ℝ | |t| ≤ |p.2| + |p'.2 - p.2| ∧ 0 < meromorphicOrderAt
    (continuedCompletedHeckeL (χ p.1)) (((a : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)} ∩
      {t : ℝ | t ≠ p.2 ∧ |t - p.2| ≤ |p'.2 - p.2|}
  have hS : S.Finite := (lineSep_zeros_finite a _ (χ p.1)).subset inter_subset_left
  have hz'' : 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ p.1))
      (((a : ℝ) : ℂ) + ((p'.2 : ℝ) : ℂ) * Complex.I) := by rw [← hsame]; exact hz'
  have hSne : S.Nonempty := ⟨p'.2, ⟨htri _, hz''⟩, hne2 p' hsame hne, le_rfl⟩
  obtain ⟨t, ht, hmin⟩ := Set.exists_min_image S (fun t ↦ |t - p.2|) hS hSne
  refine ⟨(p.1, t), rfl, fun h ↦ ht.2.1 (congrArg Prod.snd h), ht.1.2, ht.2.2, ?_⟩
  intro r hr hrp hr0
  by_cases hrd : |r.2 - p.2| ≤ |p'.2 - p.2|
  · have hr0' : 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ p.1))
        (((a : ℝ) : ℂ) + ((r.2 : ℝ) : ℂ) * Complex.I) := by rw [← hr]; exact hr0
    exact hmin r.2 ⟨⟨(htri _).trans (by linarith), hr0'⟩, hne2 r hr hrp, hrd⟩
  · push Not at hrd
    exact ht.2.2.trans hrd.le

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the spacing bounds at pairs of zeros, #7406).
A finite positive order other than one is at least two.
Reconstruction: The paper does not state this; it is arithmetic in `WithTop ℤ`. It was the
private `pair_order_cases` of this file. -/
theorem lineSep_two_le_order_of_ne_one {o : WithTop ℤ} (ho : o ≠ ⊤) (h0 : 0 < o) (h1 : o ≠ 1) :
    (2 : WithTop ℤ) ≤ o := by
  obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp ho
  have h0' : (0 : ℤ) < n := WithTop.coe_lt_coe.mp h0
  have h1' : n ≠ 1 := fun h ↦ h1 (by rw [h]; rfl)
  have h2 : (2 : ℤ) ≤ n := by omega
  exact WithTop.coe_le_coe.mpr h2

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the combination step of chunk F of the scope note on
#7406). At every pair of distinct zeros of one angular type on the line `Re = a`, a spacing bound
with exponent `1/2` for the derivative of the Mellin transform `M` of `φ` on the line follows
from two bounds: one at simple zeros, towards any other zero (`hS`), and one at pairs of zeros of
order at least two that are nearest neighbours (`hD`). That is, `LineMellinSpacing a χ φ (1/2)`
holds. If the zero `p` is simple, `hS` applies. Otherwise let `q` be its nearest zero: if `q` is
simple, `hS` at `q` and the Lipschitz bound `|M'(γ_p) - M'(γ_q)| ≤ B₂ |γ_p - γ_q|` give the
bound at `p` (and for gaps above `1`, the bound `|M'| ≤ B₁`); if not, `hD` applies to `(p, q)`.
Since `|γ_q - γ_p| ≤ |γ' - γ_p|`, the bound holds towards every other zero `p'`.
Reconstruction: The paper does not state this; it is the step that assembles the bound at simple
zeros of #7893 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove_line_four_holder_spacing`
of `Sec4b_Isolated`) and `lineFour_multiplePair_spacing` into the form `LineMellinSpacing` of
`Sec4b_LineSeparation`. -/
theorem lineMellinSpacing_half_of_simple_of_multiplePair (a : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽)
    (hS : ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      lorder(χ, a, p) = 1 → 0 < lorder(χ, a, p') →
      ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖ ≤
        C * |p'.2 - p.2| ^ ((1 : ℝ) / 2))
    (hD : ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      (2 : WithTop ℤ) ≤ lorder(χ, a, p) → (2 : WithTop ℤ) ≤ lorder(χ, a, p') →
      (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → 0 < lorder(χ, a, q) →
        |p'.2 - p.2| ≤ |q.2 - p.2|) →
      ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖ ≤
        C * |p'.2 - p.2| ^ ((1 : ℝ) / 2)) :
    LineMellinSpacing a χ φ (1 / 2) := by
  obtain ⟨CS, hCS⟩ := hS
  obtain ⟨CD, hCD⟩ := hD
  obtain ⟨B₁, B₂, hB₁, hB₂, hM⟩ := lineMid_mellin_bounds φ
  have hCS0 : 0 ≤ max CS 0 := le_max_right _ _
  have hCD0 : 0 ≤ max CD 0 := le_max_right _ _
  refine ⟨max CS 0 + max CD 0 + B₂ + B₁, fun p p' hsame hne hp hp' ↦ ?_⟩
  have hsqrt (t : ℝ) : t ^ ((1 : ℝ) / 2) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
  obtain ⟨hMd, hM1, hM2⟩ := hM (χ p.1)
  change ‖deriv (lineMellin (χ p.1) φ) p.2‖ ≤ _
  rw [show ((1 / 2 : ℝ)) = (1 : ℝ) / 2 by norm_num, hsqrt]
  have hd : 0 < |p'.2 - p.2| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (Prod.ext hsame h))
  have hsd := Real.sqrt_nonneg |p'.2 - p.2|
  have hmono {C X : ℝ} (hX : 0 ≤ X) (h : ‖deriv (lineMellin (χ p.1) φ) p.2‖ ≤ C * X)
      (hCX : C * X ≤ (max CS 0 + max CD 0 + B₂ + B₁) * Real.sqrt |p'.2 - p.2|) :
      ‖deriv (lineMellin (χ p.1) φ) p.2‖ ≤
        (max CS 0 + max CD 0 + B₂ + B₁) * Real.sqrt |p'.2 - p.2| := h.trans hCX
  by_cases h1 : lorder(χ, a, p) = 1
  · have h := hCS p p' hsame hne h1 hp'
    rw [hsqrt] at h
    refine h.trans ?_
    calc CS * Real.sqrt |p'.2 - p.2| ≤ max CS 0 * Real.sqrt |p'.2 - p.2| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsd
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd
  have h2 := lineSep_two_le_order_of_ne_one (lineTwo_order_ne_top _ _) hp h1
  obtain ⟨q, hq1, hqne, hq0, hqd, hqmin⟩ := lineSep_exists_nearestZero a χ p p' hsame hne hp'
  have hδ : 0 < |q.2 - p.2| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hqne (Prod.ext hq1 h))
  have hsδ : Real.sqrt |q.2 - p.2| ≤ Real.sqrt |p'.2 - p.2| := Real.sqrt_le_sqrt hqd
  by_cases hq1' : lorder(χ, a, q) = 1
  · -- The nearest zero is simple: the bound at `q`, then the Lipschitz bound of `M'`.
    by_cases hδ1 : |q.2 - p.2| ≤ 1
    · have h := hCS q p hq1.symm (Ne.symm hqne) hq1' hp
      rw [hsqrt, hq1, abs_sub_comm] at h
      change ‖deriv (lineMellin (χ p.1) φ) q.2‖ ≤ _ at h
      have hL := hM2 p.2 q.2
      have hδs : |q.2 - p.2| ≤ Real.sqrt |q.2 - p.2| := by
        refine Real.le_sqrt_of_sq_le ?_
        have := mul_le_mul_of_nonneg_left hδ1 (abs_nonneg (q.2 - p.2))
        nlinarith
      have hsum : ‖deriv (lineMellin (χ p.1) φ) p.2‖ ≤
          ‖deriv (lineMellin (χ p.1) φ) q.2‖ + B₂ * |q.2 - p.2| := by
        have := norm_le_insert' (deriv (lineMellin (χ p.1) φ) p.2)
          (deriv (lineMellin (χ p.1) φ) q.2)
        rw [abs_sub_comm] at hL
        linarith
      calc ‖deriv (lineMellin (χ p.1) φ) p.2‖
          ≤ CS * Real.sqrt |q.2 - p.2| + B₂ * Real.sqrt |q.2 - p.2| := by
            have := mul_le_mul_of_nonneg_left hδs hB₂
            linarith
        _ ≤ (max CS 0 + B₂) * Real.sqrt |p'.2 - p.2| := by
            rw [← add_mul]
            exact mul_le_mul (by linarith [le_max_left CS 0]) hsδ (Real.sqrt_nonneg _)
              (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd
    · push Not at hδ1
      have h1d : 1 ≤ Real.sqrt |p'.2 - p.2| := Real.one_le_sqrt.mpr (by linarith)
      calc ‖deriv (lineMellin (χ p.1) φ) p.2‖ ≤ B₁ := hM1 _
        _ ≤ B₁ * Real.sqrt |p'.2 - p.2| := le_mul_of_one_le_right hB₁ h1d
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd
  · -- Both zeros have order at least two: chunk D at the nearest pair.
    have h2q := lineSep_two_le_order_of_ne_one (lineTwo_order_ne_top _ _) hq0 hq1'
    have h := hCD p q hq1 hqne h2 h2q hqmin
    rw [hsqrt] at h
    refine h.trans ?_
    calc CD * Real.sqrt |q.2 - p.2| ≤ max CD 0 * Real.sqrt |q.2 - p.2| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max CD 0 * Real.sqrt |p'.2 - p.2| := mul_le_mul_of_nonneg_left hsδ hCD0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd

end AllPairs

/-! ## A nuclear operator applied to a vector -/

section TraceNorm

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the trace-norm bounds on the geometric
blocks). A nuclear operator moves a vector by at most its trace norm times the norm of the
vector: `‖T x‖ ≤ ‖T‖₁ ‖x‖`.
Reconstruction: The paper does not state this; it compares the trace norms of `T` and of `T`
composed with the rank-one operator `y ↦ ⟪x, y⟫ x` (`traceNorm_mul_right_le`,
`traceNorm_smulRight`). It was the private `traceClass_blockSums_tails_of_bddAbove_apply_le` of
`Sec4b_Isolated`, which uses it from here. -/
theorem norm_apply_le_traceNorm_mul_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : nuclearEndomorphisms H) (x : H) :
    ‖T.val x‖ ≤ traceNorm T * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  let φ : StrongDual ℂ H := InnerProductSpace.toDual ℂ H x
  have hφ : ‖φ‖ = ‖x‖ := (InnerProductSpace.toDual ℂ H).norm_map x
  let P : H →L[ℂ] H := φ.smulRight x
  have hP : ‖P‖ = ‖x‖ * ‖x‖ := by rw [ContinuousLinearMap.norm_smulRight_apply, hφ]
  have hTP : T.val * P = φ.smulRight (T.val x) := by
    ext y
    simp [P, map_smul]
  have h := traceNorm_mul_right_le P T
  have heq : (⟨T.val * P, mul_mem_nuclearEndomorphisms_right P T⟩ : nuclearEndomorphisms H) =
      ⟨φ.smulRight (T.val x), smulRight_mem_nuclearEndomorphisms φ _⟩ := Subtype.ext hTP
  rw [heq, traceNorm_smulRight, hφ, hP] at h
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine le_of_mul_le_mul_left ?_ hx0
  calc ‖x‖ * ‖T.val x‖ ≤ ‖x‖ * ‖x‖ * traceNorm T := h
    _ = ‖x‖ * (traceNorm T * ‖x‖) := by ring

end TraceNorm

/-! ## Pairs of multiple zeros at order four -/

section Blocks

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
  meromorphicOrderAt (continuedCompletedHeckeL (χ (p).1)) (((a : ℝ) : ℂ) + (((p).2 : ℝ) : ℂ) * Complex.I)
local notation "mellin(" φ ", " η ", " w ")" =>
  (∫ g : C𝔽, (φ).val g * ideleClassNormTwist (η) (w) g ∂μ𝔽)
local notation "tr(" v ", " ψ ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ))) ∂μ𝔽
local notation "tr'(" v ", " ψ ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * ((Complex.I * (L g : ℂ)) *
    Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))) ∂μ𝔽

/-- A finite sum of rank-one nuclear operators applied to a vector. -/
private theorem pair_block_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (S : Finset ι) (u : ι → StrongDual ℂ H) (w : ι → H) (v : H) :
    (∑ i ∈ S, (⟨(u i).smulRight (w i), smulRight_mem_nuclearEndomorphisms _ _⟩ :
      nuclearEndomorphisms H)).val v = ∑ i ∈ S, u i v • w i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Submodule.coe_add,
      add_apply, ih]
    rfl

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the rows of the geometric blocks, #7406).
The row bound from a block `∑ₘ Λₘ(·) wₘ` of rank-one operators with trace norm at most `B`: if a
vector `ρ` is seen by the functional of index `m₀` only, with value `κ = ‖ρ‖² > 0`, then
`‖w m₀‖ κ^{1/2} ≤ B`.
Reconstruction: The paper does not state this; the block applied to `ρ` is `κ w m₀`, and a
nuclear operator moves `ρ` by at most its trace norm times `‖ρ‖`
(`norm_apply_le_traceNorm_mul_norm`). It was the private `pair_row_bound'` of this file. -/
theorem traceNorm_rankOneSum_row_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (Λ : Fin n → StrongDual ℂ H) (w : Fin n → H) {B κ : ℝ}
    (hT : traceNorm (∑ m, (⟨(Λ m).smulRight (w m), smulRight_mem_nuclearEndomorphisms _ _⟩ :
      nuclearEndomorphisms H)) ≤ B) (ρ : H) (m₀ : Fin n) (h0 : ∀ m, m ≠ m₀ → Λ m ρ = 0)
    (hκ : 0 < κ) (hΛ : Λ m₀ ρ = (κ : ℂ)) (hρ : ‖ρ‖ ^ 2 = κ) :
    ‖w m₀‖ * Real.sqrt κ ≤ B := by
  have h1 := norm_apply_le_traceNorm_mul_norm
    (∑ m, (⟨(Λ m).smulRight (w m), smulRight_mem_nuclearEndomorphisms _ _⟩ :
      nuclearEndomorphisms H)) ρ
  rw [pair_block_apply] at h1
  exact pair_row_bound Λ w ρ m₀ (h1.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg ρ))) h0 hκ
    hΛ hρ

/-- The trace norm of a block with a single rank-one term. -/
private theorem pair_single_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (Λ : Fin n → StrongDual ℂ H) (w : Fin n → H) (m₀ : Fin n)
    (hn : ∀ m, m = m₀) :
    traceNorm (∑ m, (⟨(Λ m).smulRight (w m), smulRight_mem_nuclearEndomorphisms _ _⟩ :
      nuclearEndomorphisms H)) = ‖Λ m₀‖ * ‖w m₀‖ := by
  rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ absurd (hn m) hm) (by simp)]
  exact traceNorm_smulRight _ _

/-- `2 ≤ o` for a finite order gives `2 ≤ o.untop₀.toNat`. -/
private theorem pair_two_le_toNat {o : WithTop ℤ} (ho : o ≠ ⊤) (h : (2 : WithTop ℤ) ≤ o) :
    2 ≤ o.untop₀.toNat := by
  obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp ho
  rw [WithTop.untop₀_coe]
  have : (2 : ℤ) ≤ n := WithTop.coe_le_coe.mp h
  omega

section Core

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
local notation "order(" χ ", " a ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
  (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros(" χ ", " a ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-0) 0 ∧ 0 < order(χ, a, z)}
local notation "jetCount(" χ ", " z ")" =>
  spectralStripMultiplicity 0 4 (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jets(" χ ")" => SpectralStripJetIndex (F := F) χ a 0 4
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
  BddAbove (range fun K : Finset zeros(χ, a) ↦
    traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)))
local notation "lineDeriv(" φ ", " χ ", " z ")" =>
  ‖deriv (fun u : ℝ ↦ mellin(φ, χ (z).val.1, (u : ℂ) * Complex.I)) (z).val.2.2‖

/-- The core of `lineFour_multiplePair_spacing`, at the literal width zero and order four. -/
private theorem lineFour_multiplePair_spacing_core (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H₄) (f : jets(χ) → StrongDual ℂ H₄)
    (hb : Bases(χ, x, f)) (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ C : ℝ, ∀ z z' : zeros(χ, a), z'.val.1 = z.val.1 → z' ≠ z →
      (2 : WithTop ℤ) ≤ order(χ, a, z.val) → (2 : WithTop ℤ) ≤ order(χ, a, z'.val) →
      (∀ w : zeros(χ, a), w.val.1 = z.val.1 → w ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ |w.val.2.2 - z.val.2.2|) →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ ((1 : ℝ) / 2) := by
  obtain ⟨B₀, hB₀⟩ := hbdd
  obtain ⟨B₁, B₂, hB₁, hB₂, hM⟩ := lineMid_mellin_bounds φ
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hB0 : 0 ≤ max B₀ 0 := le_max_right _ _
  refine ⟨10 * (max B₀ 0 * Real.sqrt 10) + 5 * B₂ + B₁, ?_⟩
  intro z z' hsame hne h2 h2' hnear
  have hT : traceNorm (geometricBlock(φ, χ, x, f, z)) ≤ max B₀ 0 := by
    have h := hB₀ ⟨{z}, rfl⟩
    simp only [Finset.sum_singleton] at h
    exact h.trans (le_max_left _ _)
  clear hB₀
  have hzb (w : zeros(χ, a)) : w.val.2.1 = 0 := by
    have h := mem_Icc.mp w.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hγne : z'.val.2.2 ≠ z.val.2.2 := fun h ↦
    hne (Subtype.ext (Prod.ext hsame (Prod.ext ((hzb z').trans (hzb z).symm) h)))
  obtain ⟨hMd, hM1, hM2⟩ := hM (χ z.val.1)
  show ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤ _
  rw [← Real.sqrt_eq_rpow]
  have hC0 : 0 ≤ 10 * (max B₀ 0 * Real.sqrt 10) + 5 * B₂ := by positivity
  by_cases hh2 : 2 < |z'.val.2.2 - z.val.2.2|
  · have h1 : 1 ≤ Real.sqrt |z'.val.2.2 - z.val.2.2| := Real.one_le_sqrt.mpr (by linarith)
    calc ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤ B₁ := hM1 _
      _ ≤ B₁ * Real.sqrt |z'.val.2.2 - z.val.2.2| := le_mul_of_one_le_right hB₁ h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  push Not at hh2
  have hcount (w : zeros(χ, a)) (hw : (2 : WithTop ℤ) ≤ order(χ, a, w.val)) :
      1 < jetCount(χ, w) := by
    rw [spectralStripMultiplicity_boundary le_rfl (Or.inr (hzb w))]
    refine (lt_spectralBoundaryMultiplicity _ _ _).mpr ⟨?_, by norm_num⟩
    have := pair_two_le_toNat (lineTwo_order_ne_top _ _) hw
    omega
  obtain ⟨m₀, hm₀⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 0 :=
    ⟨⟨0, zero_lt_one.trans (hcount z h2)⟩, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 1 := ⟨⟨1, hcount z h2⟩, rfl⟩
  obtain ⟨m₀', hm₀'⟩ : ∃ m : Fin (jetCount(χ, z')), m.val = 0 :=
    ⟨⟨0, zero_lt_one.trans (hcount z' h2')⟩, rfl⟩
  obtain ⟨m₁', hm₁'⟩ : ∃ m : Fin (jetCount(χ, z')), m.val = 1 := ⟨⟨1, hcount z' h2'⟩, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u, u = Sₐ(x jet(χ, z, m₀)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Gₐ (Aφ(φ) u₀) := ⟨_, rfl⟩
  obtain ⟨hu₀perp, hwperp, hF0, hF1, hF0', hF1', hY0, hY1, hY0', hY1'⟩ :=
    pair_data a hα _ _ χ x f hb φ z.val.1 hγne jet(χ, z, m₀) jet(χ, z, m₁) jet(χ, z', m₀')
      jet(χ, z', m₁') ⟨rfl, rfl, hm₀⟩ ⟨rfl, rfl, hm₁⟩ ⟨hsame, rfl, hm₀'⟩ ⟨hsame, rfl, hm₁'⟩
      u₀ y hu₀ hy
  have hgap : ∀ l : jets(χ), l.val.1 = z.val.1 →
      l.val.2.2.1 = z.val.2.2 ∨ |z'.val.2.2 - z.val.2.2| ≤ |l.val.2.2.1 - z.val.2.2| := by
    intro l hl
    by_cases hw : (⟨(l.val.1, l.val.2.1, l.val.2.2.1), l.mem_strip_order_pos hα⟩ : zeros(χ, a)) = z
    · exact Or.inl (congrArg (fun w : zeros(χ, a) ↦ w.val.2.2) hw)
    · exact Or.inr (hnear _ hl hw)
  have hkey := pair_analytic a hα _ _ χ hχ x f hb z.val.1 hγne hh2 hgap
    (lineMellin (χ z.val.1) φ) hMd hM2 u₀ (Aφ(φ) u₀) y hu₀perp hwperp
    (pair_conv _ _ φ (χ z.val.1) hMd u₀) hF0 hF1 hF0' hF1' hY0 hY1 hY0' hY1'
  -- The row of the jet `(z, 0)`: apply the block to the Riesz vector of that jet.
  obtain ⟨ρ, hρ, hρ'⟩ := pair_moment_vec (χ z.val.1) z.val.2.2 0 (by norm_num)
  have hcoord (m : Fin (jetCount(χ, z))) :
      ((f jet(χ, z, m)).comp (Θ₀).mkQL) ρ = (lineTwoScalar F : ℂ) *
        ((-1) ^ 0 * (-Complex.I) ^ m.val * lineFourKer (0 + m.val) (z.val.2.2 - z.val.2.2)) := by
    have h := pair_moment_coord a hα _ _ χ hχ f hb.2 z.val.1 z.val.2.2 0 hρ' jet(χ, z, m)
    simp only [ite_true] at h
    exact h
  have hκ : (0 : ℝ) < lineTwoScalar F * (Real.pi / 2) := by positivity
  have hΛ : ((f jet(χ, z, m₀)).comp (Θ₀).mkQL) ρ = ((lineTwoScalar F * (Real.pi / 2) : ℝ) : ℂ) := by
    rw [hcoord, hm₀, sub_self, pairKer_zero_eq, pk0]
    push_cast
    simp
  have h0 (m : Fin (jetCount(χ, z))) (hm : m ≠ m₀) : ((f jet(χ, z, m)).comp (Θ₀).mkQL) ρ = 0 := by
    have h1 : m.val ≤ 1 := (lineFour_jetIndex_data χ jet(χ, z, m)).2
    have h2 : m.val ≠ 0 := fun h ↦ hm (Fin.ext (h.trans hm₀.symm))
    have h3 : m.val = 1 := by omega
    rw [hcoord, h3, sub_self, pairKer_one_eq, pk1]
    simp
  have hρn : ‖ρ‖ ^ 2 = lineTwoScalar F * (Real.pi / 2) := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ρ
    have h2 : ⟪ρ, ρ⟫_ℂ = ((f jet(χ, z, m₀)).comp (Θ₀).mkQL) ρ := by
      rw [hρ ρ]
      have h3 := pair_jet_tr a hα _ _ χ f hb.2 jet(χ, z, m₀) ⟨rfl, rfl, hm₀⟩ ρ
      refine Eq.trans ?_ h3.symm
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      simp only [pow_zero, one_mul]
    rw [h2, hΛ] at h1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact h1.symm
  have hrow := traceNorm_rankOneSum_row_le _ _ hT ρ m₀ h0 hκ hΛ hρn
  have hyrow : ‖y‖ * Real.sqrt (lineTwoScalar F * (Real.pi / 2)) ≤ max B₀ 0 := by
    subst hy hu₀; exact hrow
  -- Final arithmetic.
  obtain ⟨h, hhdef⟩ : ∃ h, h = |z'.val.2.2 - z.val.2.2| := ⟨_, rfl⟩
  rw [← hhdef] at hkey hh2 ⊢
  have hh0 : 0 ≤ h := hhdef ▸ abs_nonneg _
  have hsq : Real.sqrt ((lineTwoScalar F : ℝ) * (5 * Real.pi * (h / 2))) =
      Real.sqrt (lineTwoScalar F * (Real.pi / 2)) * Real.sqrt (5 * h) := by
    rw [← Real.sqrt_mul hκ.le]
    congr 1
    ring
  have h5 : Real.sqrt (5 * h) ≤ Real.sqrt 10 * Real.sqrt h := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh' : h / 2 ≤ Real.sqrt h := by
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul_of_nonneg_right hh2 hh0
    linarith [show (h / 2) ^ 2 = h * h / 4 by ring]
  calc ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖
      ≤ 10 * (‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * (5 * Real.pi * (h / 2)))) +
          5 * B₂ * (h / 2) := hkey
    _ = 10 * ((‖y‖ * Real.sqrt (lineTwoScalar F * (Real.pi / 2))) * Real.sqrt (5 * h)) +
          5 * B₂ * (h / 2) := by rw [hsq]; ring
    _ ≤ 10 * (max B₀ 0 * (Real.sqrt 10 * Real.sqrt h)) + 5 * B₂ * Real.sqrt h := by
        gcongr
    _ = (10 * (max B₀ 0 * Real.sqrt 10) + 5 * B₂) * Real.sqrt h := by ring
    _ ≤ (10 * (max B₀ 0 * Real.sqrt 10) + 5 * B₂ + B₁) * Real.sqrt h :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg h)

/-- At a zero with a single retained jet, the output of the geometric kernel is
`A(φ) u - M(γ) u`, at width zero and order four.
Deviation: This copies the proof of the public
`Isolated.spectralStripGeometricKernel_output_eq_sub_of_one_jet` at `α = 0`, `s = 4`, whose
statement is left unchanged. This file does not import `Sec4b_Isolated`, and that theorem
includes the hypotheses `ha`, `hχ`, `he`, `horder` and the enumerations `eχ`, `e` of its section,
which its proof does not use and which `lineFour_lineMellinSpacing_of_blocks_bddAbove`, whose
statement is frozen, does not have. -/
private theorem pair_output_eq_of_one_jet (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → H₄) (f : jets(χ) → StrongDual ℂ H₄) (hb : Bases(χ, x, f))
    (z : zeros(χ, a)) (m : Fin (jetCount(χ, z))) (hcount : jetCount(χ, z) ≤ 1) :
    Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m)))) = Aφ(φ) (Sₐ(x jet(χ, z, m))) -
      (∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1)
        (((z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I) g ∂μ𝔽) • Sₐ(x jet(χ, z, m)) := by
  let T := spectralConvolution (F := F) a hI hs₀ φ
  let lift := (Θ₀).orthogonal.subtypeL.comp
    (Θ₀).quotientEquivOrthogonal.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoeff := spectralStripConvolution_jetCoefficients a hα hs χ x f hb.1 hb.2 φ
  have heigen : T (x jet(χ, z, m)) = (∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1)
      (((z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I) g ∂μ𝔽) • x jet(χ, z, m) := by
    apply lineMid_eq_of_coords x f hb.1
    intro j
    let w : zeros(χ, a) :=
      ⟨(j.val.1, j.val.2.1, j.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα j⟩
    let n : Fin (jetCount(χ, w)) := ⟨j.val.2.2.2, j.property⟩
    change f jet(χ, w, n) (T (x jet(χ, z, m))) = f jet(χ, w, n) (_ • x jet(χ, z, m))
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
  have hsec (v : H₄) : (Θ₀).mkQL (lift v) = v :=
    ((Θ₀).quotientEquivOrthogonal_symm_eq_mk _ ((Θ₀).quotientEquivOrthogonal v).property).symm.trans
      ((Θ₀).quotientEquivOrthogonal.symm_apply_apply v)
  have hp := DFunLike.congr_fun (spectralProjection_convolution_factor (F := F) a hα hs₀ φ)
    (lift (x jet(χ, z, m)))
  change spectralProjection (F := F) a hα hs₀ (Aφ(φ) (lift (x jet(χ, z, m)))) =
    lift (T ((Θ₀).mkQL (lift (x jet(χ, z, m))))) at hp
  rw [hsec, heigen, map_smul] at hp
  exact eq_sub_of_add_eq ((congrArg (Gₐ (Aφ(φ) (lift (x jet(χ, z, m)))) + ·) hp.symm).trans
    ((Θ₀).starProjection_add_starProjection_orthogonal _))

/-- The simple-zero bound of #7893 at the literal width zero and order four, by the argument of
`…_line_four_holder_spacing` in `Sec4b_Isolated` (which this file does not import): the rank-one
block of a simple zero and `stripSpacing_line_core`, without the hypotheses of that section that
the argument does not use. -/
private theorem lineFour_simple_spacing_core (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → H₄) (f : jets(χ) → StrongDual ℂ H₄)
    (hb : Bases(χ, x, f)) (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ C : ℝ, ∀ z z' : zeros(χ, a), z'.val.1 = z.val.1 → z' ≠ z → order(χ, a, z.val) = 1 →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ ((1 : ℝ) / 2) := by
  obtain ⟨B₀, hB₀⟩ := hbdd
  obtain ⟨C, hC⟩ := stripSpacing_line_core a hα hI hs₀ rfl (by norm_num : (3 : ℝ) < 4) φ χ x f hb
    (max B₀ 0) (5 * Real.pi) (1 / 2) (by positivity) (by norm_num)
    (stripSpacing_line_four_holder' rfl rfl)
  refine ⟨C, fun z z' hsame hne h1 ↦ ?_⟩
  have hT : traceNorm (geometricBlock(φ, χ, x, f, z)) ≤ max B₀ 0 := by
    have h := hB₀ ⟨{z}, rfl⟩
    simp only [Finset.sum_singleton] at h
    exact h.trans (le_max_left _ _)
  clear hB₀
  have hzb (w : zeros(χ, a)) : w.val.2.1 = 0 := by
    have h := mem_Icc.mp w.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hcount : jetCount(χ, z) = 1 := by
    have hN : (order(χ, a, z.val)).untop₀.toNat = 1 := by rw [h1]; rfl
    rw [spectralStripMultiplicity_boundary le_rfl (Or.inr (hzb z)), spectralBoundaryMultiplicity, hN]
    exact min_eq_left (Nat.one_le_iff_ne_zero.mpr (by norm_num))
  obtain ⟨m₀, hm₀⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨m₀', hm₀'⟩ : ∃ m : Fin (jetCount(χ, z')), m.val = 0 :=
    ⟨⟨0, stripSpacing_zero_lt_multiplicity_boundary (χ z'.val.1) le_rfl (Or.inr (hzb z')) hs
      z'.property.2⟩, rfl⟩
  have hrow0 := (pair_single_trace _ _ m₀ (fun m ↦ Fin.ext (by have := m.isLt; omega))).symm.trans_le hT
  have hout := pair_output_eq_of_one_jet a hα hs φ χ x f hb z m₀ hcount.le
  have hM : (∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1)
      (((z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I) g ∂μ𝔽) =
      ∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) ((z.val.2.2 : ℂ) * Complex.I) g ∂μ𝔽 := by
    rw [hzb z, Complex.ofReal_zero, zero_add]
  rw [hM] at hout
  have hrow : ‖(f jet(χ, z, m₀)).comp (Θ₀).mkQL‖ * ‖Aφ(φ) (Sₐ(x jet(χ, z, m₀))) -
      (∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) ((z.val.2.2 : ℂ) * Complex.I) g ∂μ𝔽) •
        Sₐ(x jet(χ, z, m₀))‖ ≤ max B₀ 0 := by
    rw [← hout]
    exact hrow0
  have hne' : z'.val.2.2 ≠ z.val.2.2 := fun h ↦
    hne (Subtype.ext (Prod.ext hsame (Prod.ext ((hzb z').trans (hzb z).symm) h)))
  exact hC jet(χ, z, m₀) jet(χ, z', m₀') hsame hm₀ hm₀' hne' hrow

/-- Chunk F at the literal width zero and order four. -/
private theorem lineFour_lineMellinSpacing_core (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H₄) (f : jets(χ) → StrongDual ℂ H₄)
    (hb : Bases(χ, x, f)) (hbdd : blocksBdd(φ, χ, x, f)) :
    LineMellinSpacing a χ φ (1 / 2) := by
  have hmem (q : PontryaginDual C₁ × ℝ) (hq : 0 < lorder(χ, a, q)) :
      (0 : ℝ) ∈ Icc (-0) 0 ∧ 0 < order(χ, a, ((q.1, 0, q.2) : _ × ℝ × ℝ)) :=
    ⟨by simp, by simpa using hq⟩
  refine lineMellinSpacing_half_of_simple_of_multiplePair a χ φ ?_ ?_
  · obtain ⟨C, hC⟩ := lineFour_simple_spacing_core a hα hs φ χ x f hb hbdd
    refine ⟨C, fun p p' hsame hne h1 hp' ↦ ?_⟩
    have hp : 0 < lorder(χ, a, p) := by rw [h1]; exact zero_lt_one
    let z : zeros(χ, a) := ⟨(p.1, 0, p.2), hmem p hp⟩
    let z' : zeros(χ, a) := ⟨(p'.1, 0, p'.2), hmem p' hp'⟩
    exact hC z z' hsame (fun h ↦ hne (Prod.ext hsame (congrArg (fun w ↦ w.val.2.2) h)))
      (by simpa [z] using h1)
  · obtain ⟨C, hC⟩ := lineFour_multiplePair_spacing_core a hα hs φ χ hχ x f hb hbdd
    refine ⟨C, fun p p' hsame hne h2 h2' hnear ↦ ?_⟩
    have hp : 0 < lorder(χ, a, p) := lt_of_lt_of_le (by norm_num) h2
    have hp' : 0 < lorder(χ, a, p') := lt_of_lt_of_le (by norm_num) h2'
    let z : zeros(χ, a) := ⟨(p.1, 0, p.2), hmem p hp⟩
    let z' : zeros(χ, a) := ⟨(p'.1, 0, p'.2), hmem p' hp'⟩
    refine hC z z' hsame (fun h ↦ hne (Prod.ext hsame (congrArg (fun w ↦ w.val.2.2) h)))
      (by simpa [z] using h2) (by simpa [z'] using h2') ?_
    intro w hw hwz
    have hw0 : w.val.2.1 = 0 := by
      have h := mem_Icc.mp w.property.1
      exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
    refine hnear (w.val.1, w.val.2.2) hw (fun h ↦ hwz (Subtype.ext ?_)) ?_
    · have h1 : w.val.1 = p.1 := congrArg Prod.fst h
      have h2 : w.val.2.2 = p.2 := congrArg Prod.snd h
      exact Prod.ext h1 (Prod.ext hw0 h2)
    · have := w.property.2
      rw [hw0] at this
      simpa using this

end Core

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

/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk D of the scope note on #7406: at width zero and
Sobolev order four, the open statement `spectralStripGeometricKernel_blocks_bddAbove` (its
conclusion `hbdd`, for one test and one Markushevich basis) bounds the derivative of the Mellin
transform `M` of the test on the line at a zero `z` of order at least two whose nearest zero `z'`
of the same angular type also has order at least two:
`|M'(γ)| ≤ C |γ' - γ|^{1/2}`, with `C` depending on the test only through the bound on the
blocks and the derivatives of `M`. This is the case that `…_line_four_holder_spacing` (#7893)
leaves out, since there the zero `z` must be simple.
Deviation: This is a consequence of the case `α = 0`, `s = 4` of the open statement of
Theorem 10.4.3.5(2), which stays open; the hypothesis `hbdd` is that statement's conclusion.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). Both zeros keep
two jets. Let `u` be the lift of the order-zero basis vector of `z` and `y = G(A(φ) u)` its
output, of norm at most `B (c π/2)^{-1/2}` (the block of `z` applied to the Riesz vector of the
jet `(z, 0)`, which the jet `(z, 1)` does not see). At order four the Sobolev norm is local, and a
vector orthogonal to the theta subspace satisfies a Hermite identity on `[γ, γ']`
(`pair_hermite`): its transform at the midpoint is a fixed combination of its values and slopes at
the ends, because the corresponding combination of the kernels `(1 + |x|) e^{-|x|}` vanishes
outside the interval. Applied to `u` (data `1, 0, 0, 0`) and to `A(φ) u - y` (data
`M(γ), M'(γ), 0, 0`), it gives the transform of `y` at the midpoint as
`±(M'(γ)/2)(η A + B) + O(η²)` with `η A + B ≥ η/5`, while the transform of `y` vanishes to first
order at `γ` and its derivative is Hölder of order `1/2` (`stripSpacing_line_four_holder`), so it
is `O(‖y‖ η^{3/2})` there. -/
theorem lineFour_multiplePair_spacing (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hfour : s = 4)
    (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ C : ℝ, ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      (2 : WithTop ℤ) ≤ order(χ, a, z.val) → (2 : WithTop ℤ) ≤ order(χ, a, z'.val) →
      (∀ w : zeros(χ, a, α), w.val.1 = z.val.1 → w ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ |w.val.2.2 - z.val.2.2|) →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ ((1 : ℝ) / 2) := by
  subst hline hfour
  exact lineFour_multiplePair_spacing_core a hα hs φ χ hχ x f hb hbdd


/-- Paper: Theorem 10.4.3.5(2), p. 472. Chunk F of the scope note on #7406, as frozen there: at
width zero and Sobolev order four, the open statement `spectralStripGeometricKernel_blocks_bddAbove`
for one test `φ` gives the test-relative spacing bound `LineMellinSpacing a χ φ (1/2)`: there is
`C` with `|M'(γ)| ≤ C |γ' - γ|^{1/2}` for every pair of distinct zeros `a + iγ`, `a + iγ'` of one
angular type on the line, where `M` is the Mellin transform of `φ` on the line. No such bound is
known.
Deviation: This is a consequence of the case `α = 0`, `s = 4` of the open statement of
Theorem 10.4.3.5(2), which stays open; the hypothesis `hbdd` is that statement's conclusion for
`φ`. The hypothesis `0 < a` of the frozen statement is not used (its binder is `_ha`).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). At a simple
zero the block is rank one and `stripSpacing_line_core` (#7893) applies, with the output
`A(φ) u - M(γ) u`; pairs of nearest zeros of order at least two are
`lineFour_multiplePair_spacing`; `lineMellinSpacing_half_of_simple_of_multiplePair` assembles
them. -/
theorem lineFour_lineMellinSpacing_of_blocks_bddAbove (_ha : 0 < a) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hfour : s = 4)
    (hbdd : blocksBdd(φ, χ, x, f)) :
    LineMellinSpacing a χ φ (1 / 2) := by
  subst hline hfour
  exact lineFour_lineMellinSpacing_core a hα hs φ χ hχ x f hb hbdd

end Blocks

end RiemannMasullo
