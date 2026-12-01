module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapPairs
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSobolev
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineFourSufficient
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSobSufficient
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing
public import RiemannMasullo.ForMathlib.Analysis.Fourier.AngularAffine

/-! # The Hermite-defect bound B1 from a bound on a one-dimensional model

Theorem 10.4.3.5(2), p. 472, at width `α = 0` and `3 < s ≤ 5` (#7406). `Sec4b_LineCapPairs`
proves the forward direction from the hypothesis `LineCapHermiteDefect` (B1 of the scope note on
#7406). This file reduces that hypothesis, for one `s`, to a proposition about explicit real
functions on the line, `LineCapDefectBound s`, that a certificate can check
(`lineCapHermiteDefect_of_defectBound`).

The model. Let `z` at `γ` and its nearest zero `z'` at `γ' = γ + 2εη` (`ε = ±1`, `η > 0`) of one
type keep the jets of orders zero and one, and let `v = (m - γ) u₀ + i u₁`, `m = (γ + γ')/2`,
where `u₀`, `u₁` are the lifts of the basis vectors of the jets `(z, 0)`, `(z, 1)`. Then the
transform `F` of `v` has `F(γ) = εη`, `F'(γ) = -1`, `F(γ') = F'(γ') = 0`, and the Hermite defect
is `F(m)`. Rescaled by `t = γ + εηy`:
- the midpoint identity (`lineCap_midpoint`, for `C²` functions on `[0, 2]`, read on the
  transform side through exponentials) gives `F(m) = εη(1/4 - μ/2) + ∫ v χ_ω Φ(L)` with
  `Φ(τ) = -π η² τ² e^{iγτ} Ψ̂(-εητ)`, `Ψ = |t - 1| - 1/2 + μ` on `(0, 2)`;
- a vector `X` with profile `x(ε(t - γ)/η)`, `x` vanishing with its derivative at `0` and outside
  `(-2, 2)`, has no jet at any zero, so it is orthogonal to `v`;
- the walls competitor `V_W` with profile `εη V(ε(t - γ)/η)`, `V(0) = 1`, `V'(0) = -1`, vanishing
  outside `(-2, 2)`, has the coordinates of `v`, so `‖v‖ ≤ ‖V_W‖`;
- Cauchy-Schwarz and the change of variables give
  `|F(m) - εη(1/4 - μ/2)| ≤ (η/2) √(D_η N_η)`, with `D_η`, `N_η` the rescaled integrals with the
  weight `(η² + σ²)^{s/2}`, bounded by the scale-free ones plus `E η²` times exact `L²` data
  (`lineCap_finiteGap_weight_le`).
The bound on `F₀(m)` is the same argument with the data `(1, 0)`.

The proposition `LineCapDefectBound s` collects the data `μ, x, V, V₀`, the scale-free bounds
`D, N, N₀`, the `L²` data, `η₀`, and the final arithmetic. It is discharged on `[4, 135/32]` in
`Sec4b_LineCapDefectExact`, and on `(3, 5]` by the certificate of the scope note on #7406.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set UniformSpace
open scoped NNReal ENNReal NumberField.AdeleRing TensorProduct Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## The one-dimensional model -/

section Model

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The function
`Ψ_μ = |t - 1| - 1/2 + μ` on `(0, 2)`, zero elsewhere: `Ψ₀/2 = ψ₂` is the kernel of the midpoint
identity at cap size two (`lineCap_midpoint`), and `μ` its constant shift.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
function `ψ_m + p` of the certificate of the scope note on #7406, §3.1, at `m = 2`. -/
def lineCapPsi (μ : ℝ) (t : ℝ) : ℝ := if 0 < t ∧ t < 2 then |t - 1| - 1 / 2 + μ else 0

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The transform side of a real
function: `angularInvFourier` of its complexification.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); notation of
the certificate of the scope note on #7406. -/
def lineCapHat (f : ℝ → ℝ) (τ : ℝ) : ℂ := angularInvFourier (fun t ↦ (f t : ℂ)) τ

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). A rescaled profile at order `s`:
of class `C^{sobM s}` and zero outside `(-2, 2)`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); the class of
the test functions and walls competitors of the certificate of the scope note on #7406. -/
def LineCapProfile (s : ℝ) (x : ℝ → ℝ) : Prop :=
  ContDiff ℝ (sobM s) x ∧ ∀ t, 2 ≤ |t| → x t = 0

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The finite-gap constant
`E(s) = (s/2) 2^{max(s/2 - 2, 0)}`: at half-gap `η ≤ 1` the weight `(η² + τ²)^{s/2}` exceeds
`|τ|^s` by at most `E(s) η² (2 + τ⁴)` (`lineCap_finiteGap_weight_le`).
Reconstruction: The paper gives no estimate for the geometric component (p. 472); §2.6 of the
Lean-form certificate of the scope note on #7406. -/
def lineCapEc (s : ℝ) : ℝ := s / 2 * 2 ^ max (s / 2 - 2) 0

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The one-dimensional bound that
gives B1 at the order `s` (`lineCapHermiteDefect_of_defectBound`). There are a shift `μ`, a test
profile `x` vanishing with its derivative at `0`, walls competitors `V` (data `(1, -1)` at `0`)
and `V₀` (data `(1, 0)`), all of class `C^{sobM s}` and zero outside `(-2, 2)`, and numbers with:
* `2π (∫ |τ|^{-2δ} |Ψ̂_μ|² + 2 ∫ τ² Re(Ψ̂_μ conj x̂) + ∫ |τ|^s |x̂|²) ≤ D` (`δ = s/2 - 2`), the
  scale-free `D²` of the certificate;
* `2π ∫ |τ|^s |V̂|² ≤ N`, `2π ∫ |τ|^s |V̂₀|² ≤ N₀`;
* `2π ∫ (2 + τ⁴) |f̂|² ≤ W_f` for `f = x, V, V₀`, that is `2 ‖f‖² + ‖f''‖² ≤ W_f`;
* `0 < η₀ ≤ 1`, `L > 0`, `F ≥ 0`, and, with `E = lineCapEc s`,
  `(D + E η₀² W_x)(N + E η₀² W_V) ≤ (1/2 - μ - 2L)²`, `1/2 - μ - 2L ≥ 0`,
  `(D + E η₀² W_x)(N₀ + E η₀² W_{V₀}) ≤ (2F)²`;
together with the integrability of the integrands.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
statement certified by the Lean-form certificate of the scope note on #7406 (Stage 0, README
§2 and §6). -/
def LineCapDefectBound (s : ℝ) : Prop :=
  ∃ (μ : ℝ) (x V V₀ : ℝ → ℝ) (D N N₀ Wx WV WV₀ η₀ L F : ℝ),
    LineCapProfile s x ∧ LineCapProfile s V ∧ LineCapProfile s V₀ ∧
    x 0 = 0 ∧ deriv x 0 = 0 ∧ V 0 = 1 ∧ deriv V 0 = -1 ∧ V₀ 0 = 1 ∧ deriv V₀ 0 = 0 ∧
    Integrable (fun τ : ℝ ↦ |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2) ∧
    (∀ f ∈ [x, V, V₀], Integrable (fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat f τ‖ ^ 2) ∧
      Integrable (fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat f τ‖ ^ 2)) ∧
    2 * Real.pi * ((∫ τ : ℝ, |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2) +
      2 * (∫ τ : ℝ, τ ^ 2 * (lineCapHat (lineCapPsi μ) τ * star (lineCapHat x τ)).re) +
      (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat x τ‖ ^ 2)) ≤ D ∧
    2 * Real.pi * (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat V τ‖ ^ 2) ≤ N ∧
    2 * Real.pi * (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat V₀ τ‖ ^ 2) ≤ N₀ ∧
    2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat x τ‖ ^ 2) ≤ Wx ∧
    2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat V τ‖ ^ 2) ≤ WV ∧
    2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat V₀ τ‖ ^ 2) ≤ WV₀ ∧
    0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < L ∧ 0 ≤ F ∧ 0 ≤ 1 / 2 - μ - 2 * L ∧
    (D + lineCapEc s * η₀ ^ 2 * Wx) * (N + lineCapEc s * η₀ ^ 2 * WV) ≤ (1 / 2 - μ - 2 * L) ^ 2 ∧
    (D + lineCapEc s * η₀ ^ 2 * Wx) * (N₀ + lineCapEc s * η₀ ^ 2 * WV₀) ≤ (2 * F) ^ 2

/-- The midpoint identity at cap size two: for `g` of class `C²`,
`g(1) = (g(0) + g(2))/2 - ((1 + 2μ)/4) (g'(2) - g'(0)) + ½ ∫₀² (|t - 1| - 1/2 + μ) g''(t) dt`
(integration by parts on `[0, 1]` and `[1, 2]`). -/
theorem lineCap_midpoint {g g' g'' : ℝ → ℂ} (μ : ℝ) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (hc : Continuous g'') :
    g 1 = (g 0 + g 2) / 2 - ((1 + 2 * μ) / 4 : ℂ) * (g' 2 - g' 0) +
      (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..2, (((|t - 1| : ℝ) : ℂ) - 1 / 2 + μ) * g'' t := by
  have hc' : Continuous g' := continuous_iff_continuousAt.mpr fun t ↦ (hg' t).continuousAt
  have hint : Continuous fun t : ℝ ↦ (((|t - 1| : ℝ) : ℂ) - 1 / 2 + μ) * g'' t := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 1) (c := 2)
    (hint.intervalIntegrable (μ := volume) _ _) (hint.intervalIntegrable (μ := volume) _ _)
  -- the two pieces of `Ψ` are affine
  have h1 : ∫ t in (0 : ℝ)..1, (((|t - 1| : ℝ) : ℂ) - 1 / 2 + μ) * g'' t =
      ∫ t in (0 : ℝ)..1, ((1 / 2 + μ : ℂ) - t) * g'' t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [abs_of_nonpos (by linarith [ht.2])]
    push_cast
    ring
  have h2 : ∫ t in (1 : ℝ)..2, (((|t - 1| : ℝ) : ℂ) - 1 / 2 + μ) * g'' t =
      ∫ t in (1 : ℝ)..2, ((t : ℂ) - (3 / 2 - μ)) * g'' t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    rw [abs_of_nonneg (by linarith [ht.1])]
    push_cast
    ring
  have hd1 (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 / 2 + μ : ℂ) - t) (-1) t := by
    have h := ((hasDerivAt_id t).ofReal_comp).const_sub (1 / 2 + (μ : ℂ))
    simp only [id, Complex.ofReal_one] at h
    exact h
  have hd2 (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (3 / 2 - μ)) 1 t := by
    have h := ((hasDerivAt_id t).ofReal_comp).sub_const (3 / 2 - (μ : ℂ))
    simp only [id, Complex.ofReal_one] at h
    exact h
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hd1 t) (fun t _ ↦ hg' t)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (-1 : ℂ)) volume 0 1)
    (hc.intervalIntegrable (μ := volume) _ _)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 : ℝ)) (b := 2)
    (fun t _ ↦ hd2 t) (fun t _ ↦ hg' t)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℂ)) volume 1 2)
    (hc.intervalIntegrable (μ := volume) _ _)
  have hftc1 : ∫ t in (0 : ℝ)..1, (-1 : ℂ) * g' t = -(g 1 - g 0) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t) (hc'.intervalIntegrable (μ := volume) _ _)]
    ring
  have hftc2 : ∫ t in (1 : ℝ)..2, (1 : ℂ) * g' t = g 2 - g 1 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t) (hc'.intervalIntegrable (μ := volume) _ _)]
    ring
  rw [← hsplit, h1, h2, hibp1, hibp2, hftc1, hftc2]
  push_cast
  ring

/-- The midpoint identity read on the transform side: for every `τ`, with `m = γ + εη` and
`γ' = γ + 2εη` (`ε = ±1`),
`e^{imτ} - (e^{iγτ} + e^{iγ'τ})/2 + ((1 + 2μ)/4) (iεητ)(e^{iγ'τ} - e^{iγτ})
  = -π η² τ² e^{iγτ} Ψ̂_μ(-εητ)`. -/
theorem lineCap_midpoint_exp (μ : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (γ η τ : ℝ) :
    Complex.exp (((γ + ε * η : ℝ) : ℂ) * Complex.I * τ) -
        (Complex.exp ((γ : ℂ) * Complex.I * τ) +
          Complex.exp (((γ + 2 * (ε * η) : ℝ) : ℂ) * Complex.I * τ)) / 2 +
      ((1 + 2 * μ) / 4 : ℂ) * (Complex.I * ((ε * η * τ : ℝ) : ℂ)) *
        (Complex.exp (((γ + 2 * (ε * η) : ℝ) : ℂ) * Complex.I * τ) -
          Complex.exp ((γ : ℂ) * Complex.I * τ)) =
      -((Real.pi * η ^ 2 * τ ^ 2 : ℝ) : ℂ) * Complex.exp ((γ : ℂ) * Complex.I * τ) *
        lineCapHat (lineCapPsi μ) (-(ε * η * τ)) := by
  have hεε : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  set a : ℂ := (γ : ℂ) * Complex.I * τ with ha
  set b : ℂ := Complex.I * ((ε * η * τ : ℝ) : ℂ) with hb
  have hg (y : ℝ) : HasDerivAt (fun y : ℝ ↦ Complex.exp (a + b * y)) (b * Complex.exp (a + b * y)) y := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul b).const_add a).cexp
    simp only [Complex.ofRealCLM_apply] at h
    convert h using 1
    push_cast
    ring
  have hg' (y : ℝ) : HasDerivAt (fun y : ℝ ↦ b * Complex.exp (a + b * y))
      (b * (b * Complex.exp (a + b * y))) y := (hg y).const_mul b
  have hmid := lineCap_midpoint (g := fun y : ℝ ↦ Complex.exp (a + b * y))
    (g' := fun y ↦ b * Complex.exp (a + b * y)) (g'' := fun y ↦ b * (b * Complex.exp (a + b * y)))
    μ hg hg' (by fun_prop)
  -- the integral against `Ψ` is the transform of `Ψ`
  have hhat : ∫ t in (0 : ℝ)..2, (((|t - 1| : ℝ) : ℂ) - 1 / 2 + μ) *
      (b * (b * Complex.exp (a + b * t))) =
      b * b * Complex.exp a * (2 * Real.pi * lineCapHat (lineCapPsi μ) (-(ε * η * τ))) := by
    have hfull : (2 * Real.pi : ℂ) * lineCapHat (lineCapPsi μ) (-(ε * η * τ)) =
        ∫ t in (0 : ℝ)..2, (((|t - 1| : ℝ) : ℂ) - 1 / 2 + μ) *
          Complex.exp (↑(-(t * -(ε * η * τ))) * Complex.I) := by
      unfold lineCapHat angularInvFourier
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'), one_mul]
      calc ∫ ξ, (lineCapPsi μ ξ : ℂ) * Complex.exp (↑(-(ξ * -(ε * η * τ))) * Complex.I)
          = ∫ ξ in Ioo (0 : ℝ) 2, (lineCapPsi μ ξ : ℂ) *
              Complex.exp (↑(-(ξ * -(ε * η * τ))) * Complex.I) := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
            simp only [lineCapPsi, show ¬(0 < t ∧ t < 2) from ht, ite_false, Complex.ofReal_zero,
              zero_mul]
        _ = ∫ ξ in Ioo (0 : ℝ) 2, (((|ξ - 1| : ℝ) : ℂ) - 1 / 2 + μ) *
              Complex.exp (↑(-(ξ * -(ε * η * τ))) * Complex.I) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            simp only [lineCapPsi, ht.1, ht.2, and_self, ite_true]
            push_cast
            ring
        _ = _ := by
            rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
              integral_Ioc_eq_integral_Ioo]
    rw [hfull, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show Complex.exp (a + b * t) = Complex.exp a * Complex.exp (b * t) from Complex.exp_add _ _]
    have : b * (t : ℂ) = ↑(-(t * -(ε * η * τ))) * Complex.I := by
      rw [hb]
      push_cast
      ring
    rw [this]
    ring
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero] at hmid
  rw [hhat] at hmid
  have he1 : Complex.exp (a + b) = Complex.exp (((γ + ε * η : ℝ) : ℂ) * Complex.I * τ) := by
    congr 1
    rw [ha, hb]
    push_cast
    ring
  have he2 : Complex.exp (a + b * ((2 : ℝ) : ℂ)) =
      Complex.exp (((γ + 2 * (ε * η) : ℝ) : ℂ) * Complex.I * τ) := by
    congr 1
    rw [ha, hb]
    push_cast
    ring
  have hbb : b * b = -((η ^ 2 * τ ^ 2 : ℝ) : ℂ) := by
    rw [hb]
    have : ((ε : ℂ)) ^ 2 = 1 := by exact_mod_cast hεε
    push_cast
    linear_combination (-(η : ℂ) ^ 2 * (τ : ℂ) ^ 2) * this +
      ((ε : ℂ) ^ 2 * (η : ℂ) ^ 2 * (τ : ℂ) ^ 2) * Complex.I_sq
  rw [he1, he2] at hmid
  rw [hmid, hbb]
  push_cast
  ring

/-! ## The finite-gap weight bounds

Copies of `finiteGap_weight_le` and `finiteGap_inv_weight_le` of
`ForMathlib/Analysis/Fourier/WeightComparison` (chunk (c) of Stage B of the certificate), which
is not yet on this branch. -/

/-- Weighted Bernoulli: the finite-gap weight bound
`(η² + τ²)^{2+δ} ≤ |τ|^{2(2+δ)} + (2 + δ) 2^{max δ 0} η² (2 + τ⁴)` for `0 < η ≤ 1`, `|δ| ≤ 1`. -/
private theorem lineCap_finiteGap_weight_le {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : -1 ≤ δ)
    (hδ1 : δ ≤ 1) (τ : ℝ) :
    (η ^ 2 + τ ^ 2) ^ (2 + δ) ≤
      |τ| ^ (2 * (2 + δ)) + (2 + δ) * 2 ^ max δ 0 * η ^ 2 * (2 + τ ^ 4) := by
  set σ := 2 + δ with hσ
  have hB : 0 < η ^ 2 + τ ^ 2 := by positivity
  have hA : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hAσ : |τ| ^ (2 * σ) = (τ ^ 2) ^ σ := by
    rw [Real.rpow_mul (abs_nonneg τ), Real.rpow_two, sq_abs]
  have hbern : (η ^ 2 + τ ^ 2) ^ σ - σ * η ^ 2 * (η ^ 2 + τ ^ 2) ^ (σ - 1) ≤ (τ ^ 2) ^ σ := by
    have hs : -1 ≤ -(η ^ 2) / (η ^ 2 + τ ^ 2) := by
      rw [neg_div, neg_le_neg_iff, div_le_one hB]; linarith
    have h := one_add_mul_self_le_rpow_one_add hs (p := σ) (by linarith)
    have h1 : 1 + -(η ^ 2) / (η ^ 2 + τ ^ 2) = τ ^ 2 / (η ^ 2 + τ ^ 2) := by
      field_simp; ring
    have hBσ : 0 < (η ^ 2 + τ ^ 2) ^ σ := Real.rpow_pos_of_pos hB σ
    rw [h1, Real.div_rpow hA hB.le, le_div_iff₀ hBσ] at h
    rw [Real.rpow_sub_one hB.ne']
    calc _ = (1 + σ * (-(η ^ 2) / (η ^ 2 + τ ^ 2))) * (η ^ 2 + τ ^ 2) ^ σ := by
            field_simp; ring
      _ ≤ _ := h
  have hp0 : 0 ≤ σ - 1 := by linarith
  have hsum : (η ^ 2) ^ (σ - 1) + (τ ^ 2) ^ (σ - 1) ≤ 2 + τ ^ 4 := by
    have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
    have h1 : (η ^ 2) ^ (σ - 1) ≤ 1 := Real.rpow_le_one (sq_nonneg η) hη2 hp0
    have h2 : (τ ^ 2) ^ (σ - 1) ≤ 1 + τ ^ 4 := by
      rcases le_total (τ ^ 2) 1 with h | h
      · have := Real.rpow_le_one hA h hp0
        have : 0 ≤ τ ^ 4 := by positivity
        linarith
      · have h' : (τ ^ 2) ^ (σ - 1) ≤ (τ ^ 2) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h (by linarith)
        rw [Real.rpow_two, ← pow_mul] at h'
        norm_num at h'
        linarith
    linarith
  have hpow : (η ^ 2 + τ ^ 2) ^ (σ - 1) ≤
      2 ^ max δ 0 * ((η ^ 2) ^ (σ - 1) + (τ ^ 2) ^ (σ - 1)) := by
    rcases le_total δ 0 with hd | hd
    · rw [max_eq_right hd, Real.rpow_zero, one_mul]
      exact Real.rpow_add_le_add_rpow (sq_nonneg η) hA hp0 (by linarith)
    · rw [max_eq_left hd]
      have hp1 : 1 ≤ σ - 1 := by linarith
      have hcv := (convexOn_rpow hp1).2 (mem_Ici.2 (sq_nonneg η)) (mem_Ici.2 hA)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hcv
      have h2 : (2 : ℝ) ^ (σ - 1) = 2 ^ δ * 2 := by
        rw [show σ - 1 = δ + 1 by rw [hσ]; ring, Real.rpow_add (by norm_num), Real.rpow_one]
      calc (η ^ 2 + τ ^ 2) ^ (σ - 1)
          = (2 * (1 / 2 * η ^ 2 + 1 / 2 * τ ^ 2)) ^ (σ - 1) := by ring_nf
        _ = 2 ^ (σ - 1) * (1 / 2 * η ^ 2 + 1 / 2 * τ ^ 2) ^ (σ - 1) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 ^ (σ - 1) * (1 / 2 * (η ^ 2) ^ (σ - 1) + 1 / 2 * (τ ^ 2) ^ (σ - 1)) :=
            mul_le_mul_of_nonneg_left hcv (by positivity)
        _ = _ := by rw [h2]; ring
  have hc : 0 ≤ σ * η ^ 2 := mul_nonneg (by linarith) (sq_nonneg η)
  calc (η ^ 2 + τ ^ 2) ^ σ ≤ (τ ^ 2) ^ σ + σ * η ^ 2 * (η ^ 2 + τ ^ 2) ^ (σ - 1) := by linarith
    _ ≤ (τ ^ 2) ^ σ + σ * η ^ 2 * (2 ^ max δ 0 * (2 + τ ^ 4)) := by
        gcongr
        exact hpow.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by rw [hAσ]; ring

/-- The dual weight bound `τ⁴ / (η² + τ²)^{2+δ} ≤ |τ|^{-2δ}` for `τ ≠ 0`, `δ ≥ -2`. -/
private theorem lineCap_finiteGap_inv_weight_le {η δ : ℝ} (_hη : 0 < η) (hδ : -2 ≤ δ) {τ : ℝ}
    (hτ : τ ≠ 0) : τ ^ 4 / (η ^ 2 + τ ^ 2) ^ (2 + δ) ≤ |τ| ^ (-2 * δ) := by
  have hx : 0 < |τ| := abs_pos.2 hτ
  have hσ : 0 ≤ 2 + δ := by linarith
  have h4 : τ ^ 4 = |τ| ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  have hlow : |τ| ^ (2 * (2 + δ)) ≤ (η ^ 2 + τ ^ 2) ^ (2 + δ) := by
    rw [Real.rpow_mul hx.le, Real.rpow_two, sq_abs]
    exact Real.rpow_le_rpow (sq_nonneg τ) (by nlinarith [sq_nonneg η]) hσ
  have hpos : 0 < |τ| ^ (2 * (2 + δ)) := Real.rpow_pos_of_pos hx _
  calc τ ^ 4 / (η ^ 2 + τ ^ 2) ^ (2 + δ) ≤ τ ^ 4 / |τ| ^ (2 * (2 + δ)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hlow
    _ = |τ| ^ (-2 * δ) := by
        rw [h4, ← Real.rpow_sub hx]; congr 1; ring

end Model

/-! ## Rescaled profiles -/

/-- A function of class `C¹` that vanishes for `|t| ≥ 2` has derivative zero there. -/
private theorem lineCap_deriv_eq_zero {x : ℝ → ℝ} (hd : Differentiable ℝ x)
    (hz : ∀ t, 2 ≤ |t| → x t = 0) {t : ℝ} (ht : 2 ≤ |t|) : deriv x t = 0 := by
  rcases le_abs'.mp ht with h | h
  · -- `t ≤ -2`: `x` vanishes on `(-∞, t]`
    have h1 : HasDerivWithinAt x (deriv x t) (Iic t) t := (hd t).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt x 0 (Iic t) t := by
      refine (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr (fun y hy ↦ ?_) (hz t ht)
      exact hz y (by rw [mem_Iic] at hy; rw [abs_of_neg (by linarith)]; linarith)
    exact (uniqueDiffWithinAt_Iic t).eq_deriv _ h1 h2
  · have h1 : HasDerivWithinAt x (deriv x t) (Ici t) t := (hd t).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt x 0 (Ici t) t := by
      refine (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr (fun y hy ↦ ?_) (hz t ht)
      exact hz y (by rw [mem_Ici] at hy; rw [abs_of_pos (by linarith)]; linarith)
    exact (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2

/-- The profile `t ↦ κ W(ε(t - γ)/η)` of a rescaled function. -/
private def lineCapProf (κ : ℂ) (W : ℝ → ℝ) (ε γ η : ℝ) (t : ℝ) : ℂ :=
  κ * (W (ε * (t - γ) / η) : ℂ)

private theorem lineCap_eps_sq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases hε with h | h <;> rw [h] <;> norm_num

private theorem lineCap_abs_eps {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : |ε| = 1 := by
  rcases hε with h | h <;> rw [h] <;> norm_num

/-- The profile vanishes at distance at least `2η` from `γ`. -/
private theorem lineCapProf_eq_zero {κ : ℂ} {W : ℝ → ℝ} {ε γ η : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hη : 0 < η) (hW : ∀ t, 2 ≤ |t| → W t = 0) {t : ℝ} (ht : 2 * η ≤ |t - γ|) :
    lineCapProf κ W ε γ η t = 0 := by
  have h : 2 ≤ |ε * (t - γ) / η| := by
    rw [abs_div, abs_mul, lineCap_abs_eps hε, one_mul, abs_of_pos hη, le_div_iff₀ hη]
    linarith
  simp [lineCapProf, hW _ h]

/-- The derivative of the profile. -/
private theorem lineCapProf_hasDerivAt {κ : ℂ} {W : ℝ → ℝ} {ε γ η : ℝ} (hd : Differentiable ℝ W)
    (t : ℝ) :
    HasDerivAt (lineCapProf κ W ε γ η) (κ * ((ε / η * deriv W (ε * (t - γ) / η) : ℝ) : ℂ)) t := by
  have hin : HasDerivAt (fun t : ℝ ↦ ε * (t - γ) / η) (ε / η) t := by
    have := (((hasDerivAt_id t).sub_const γ).const_mul ε).div_const η
    simpa only [id, mul_one] using this
  have h := ((hd _).hasDerivAt.comp t hin).ofReal_comp.const_mul κ
  have hf : lineCapProf κ W ε γ η =
      fun y ↦ κ * (((W ∘ fun t ↦ ε * (t - γ) / η) y : ℝ) : ℂ) := rfl
  rw [hf]
  convert h using 2
  push_cast
  ring

/-- The profile is of class `C^n` when `W` is. -/
private theorem lineCapProf_contDiff {n : ℕ} {κ : ℂ} {W : ℝ → ℝ} {ε γ η : ℝ}
    (hW : ContDiff ℝ n W) : ContDiff ℝ n (lineCapProf κ W ε γ η) := by
  unfold lineCapProf
  have h : ContDiff ℝ n fun t : ℝ ↦ ε * (t - γ) / η := by fun_prop
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hW.comp h))

/-- The profile has compact support. -/
private theorem lineCapProf_hasCompactSupport {κ : ℂ} {W : ℝ → ℝ} {ε γ η : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hη : 0 < η) (hW : ∀ t, 2 ≤ |t| → W t = 0) :
    HasCompactSupport (lineCapProf κ W ε γ η) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := γ - 2 * η) (b := γ + 2 * η)) fun t ht ↦ ?_
  refine lineCapProf_eq_zero hε hη hW ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- The transform of the profile: `U(τ) = κ η e^{-iγτ} Ŵ(ε η τ)`. -/
private theorem lineCapProf_hat (κ : ℂ) (W : ℝ → ℝ) {ε η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η)
    (γ τ : ℝ) :
    angularInvFourier (lineCapProf κ W ε γ η) τ =
      κ * (η : ℂ) * Complex.exp (↑(-(γ * τ)) * Complex.I) * lineCapHat W (ε * η * τ) := by
  have h := angularInvFourier_comp_affine (fun y ↦ (W y : ℂ)) hε hη γ τ
  unfold lineCapProf
  rw [show (fun t ↦ κ * (W (ε * (t - γ) / η) : ℂ)) =
      fun t ↦ κ * (fun y ↦ (W y : ℂ)) (ε * (t - γ) / η) from rfl, angularInvFourier_const_mul_apply,
    h, lineCapHat]
  ring

/-- `(1 + τ²)^{s/2} = η^{-s} (η² + (εητ)²)^{s/2}`. -/
private theorem lineCap_weight_scale {ε η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η) (s τ : ℝ) :
    (1 + τ ^ 2) ^ (s / 2) = (η ^ s)⁻¹ * (η ^ 2 + (ε * η * τ) ^ 2) ^ (s / 2) := by
  have hεε := lineCap_eps_sq hε
  have h : η ^ 2 + (ε * η * τ) ^ 2 = η ^ 2 * (1 + τ ^ 2) := by
    linear_combination (η ^ 2 * τ ^ 2) * hεε
  have hη2 : (η ^ 2) ^ (s / 2) = η ^ s := by
    rw [← Real.rpow_natCast η 2, ← Real.rpow_mul hη.le]
    congr 1
    push_cast
    ring
  rw [h, Real.mul_rpow (by positivity) (by positivity), hη2, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hη s).ne', one_mul]

/-- Rescaling an integral by `τ ↦ εητ`. -/
private theorem lineCap_integral_scale {ε η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η) (G : ℝ → ℝ) :
    ∫ τ, G (ε * η * τ) = η⁻¹ * ∫ σ, G σ := by
  rw [Measure.integral_comp_mul_left G (ε * η), smul_eq_mul, abs_inv, abs_mul, lineCap_abs_eps hε,
    one_mul, abs_of_pos hη]

/-- Integrability under the rescaling `τ ↦ εητ`. -/
private theorem lineCap_integrable_scale {ε η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η)
    {G : ℝ → ℝ} (hG : Integrable G) : Integrable fun τ ↦ G (ε * η * τ) := by
  have h0 : ε * η ≠ 0 := mul_ne_zero (by rcases hε with h | h <;> rw [h] <;> norm_num) hη.ne'
  exact (integrable_comp_mul_left_iff G h0).mpr hG

/-- The weighted rescaled integrand is integrable, from the scale-free data
(`lineCap_finiteGap_weight_le`). -/
private theorem lineCap_weighted_integrable {s η : ℝ} (hs3 : 3 < s) (hs5 : s ≤ 5) (hη : 0 < η)
    (hη1 : η ≤ 1) {W : ℝ → ℝ} (hWm : Measurable W)
    (h1 : Integrable fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat W τ‖ ^ 2)
    (h2 : Integrable fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat W τ‖ ^ 2) :
    Integrable (fun σ : ℝ ↦ ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2)) ∧
      ∫ σ, ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2) ≤
        (∫ σ, |σ| ^ s * ‖lineCapHat W σ‖ ^ 2) +
          lineCapEc s * η ^ 2 * ∫ σ, (2 + σ ^ 4) * ‖lineCapHat W σ‖ ^ 2 := by
  have hm : Measurable (lineCapHat W) := by
    unfold lineCapHat
    exact measurable_angularInvFourier (Complex.measurable_ofReal.comp hWm)
  have hpt (σ : ℝ) : ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2) ≤
      |σ| ^ s * ‖lineCapHat W σ‖ ^ 2 + lineCapEc s * η ^ 2 * ((2 + σ ^ 4) * ‖lineCapHat W σ‖ ^ 2) := by
    have h := lineCap_finiteGap_weight_le (δ := s / 2 - 2) hη hη1 (by linarith) (by linarith) σ
    rw [show 2 + (s / 2 - 2) = s / 2 by ring, show 2 * (s / 2) = s by ring] at h
    have hn : 0 ≤ ‖lineCapHat W σ‖ ^ 2 := by positivity
    unfold lineCapEc
    calc ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2)
        ≤ ‖lineCapHat W σ‖ ^ 2 * (|σ| ^ s + s / 2 * 2 ^ max (s / 2 - 2) 0 * η ^ 2 * (2 + σ ^ 4)) :=
          mul_le_mul_of_nonneg_left h hn
      _ = _ := by ring
  have hdom : Integrable fun σ : ℝ ↦
      |σ| ^ s * ‖lineCapHat W σ‖ ^ 2 + lineCapEc s * η ^ 2 * ((2 + σ ^ 4) * ‖lineCapHat W σ‖ ^ 2) :=
    h1.add (h2.const_mul _)
  have hint : Integrable fun σ : ℝ ↦ ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2) :=
    hdom.mono' (by fun_prop) (ae_of_all _ fun σ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt σ)
  refine ⟨hint, ?_⟩
  calc ∫ σ, ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2)
      ≤ ∫ σ, (|σ| ^ s * ‖lineCapHat W σ‖ ^ 2 +
          lineCapEc s * η ^ 2 * ((2 + σ ^ 4) * ‖lineCapHat W σ‖ ^ 2)) :=
        integral_mono hint hdom hpt
    _ = _ := by rw [integral_add h1 (h2.const_mul _), integral_const_mul]

end RiemannMasullo
