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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The midpoint identity at cap
size two: for `g` of class `C²`,
`g(1) = (g(0) + g(2))/2 - ((1 + 2μ)/4) (g'(2) - g'(0)) + ½ ∫₀² (|t - 1| - 1/2 + μ) g''(t) dt`
(integration by parts on `[0, 1]` and `[1, 2]`).
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
identity of §3.1 of the certificate of the scope note on #7406 (`ψ₂ = (|t - 1| - 1/2)/2`,
`p = μ/2`). -/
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
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t)
        (hc'.intervalIntegrable (μ := volume) _ _)]
    ring
  have hftc2 : ∫ t in (1 : ℝ)..2, (1 : ℂ) * g' t = g 2 - g 1 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t)
        (hc'.intervalIntegrable (μ := volume) _ _)]
    ring
  rw [← hsplit, h1, h2, hibp1, hibp2, hftc1, hftc2]
  push_cast
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The midpoint identity read on
the transform side: for every `τ`, with `m = γ + εη` and `γ' = γ + 2εη` (`ε = ±1`),
`e^{imτ} - (e^{iγτ} + e^{iγ'τ})/2 + ((1 + 2μ)/4) (iεητ)(e^{iγ'τ} - e^{iγτ})
  = -π η² τ² e^{iγτ} Ψ̂_μ(-εητ)`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is
`lineCap_midpoint` for `g(y) = e^{i(γ + εηy)τ}`. -/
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
  have hg (y : ℝ) :
      HasDerivAt (fun y : ℝ ↦ Complex.exp (a + b * y)) (b * Complex.exp (a + b * y)) y := by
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
      |σ| ^ s * ‖lineCapHat W σ‖ ^ 2 +
        lineCapEc s * η ^ 2 * ((2 + σ ^ 4) * ‖lineCapHat W σ‖ ^ 2) := by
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

/-- A rescaled profile is admissible at order `s` once its weighted transform is integrable. -/
private theorem lineCapProf_fracAdmissible {s : ℝ} (hs2 : 2 < s) {κ : ℂ} {W : ℝ → ℝ} {ε γ η : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hη : 0 < η) (hW : LineCapProfile s W)
    (hint : Integrable fun τ : ℝ ↦
      ‖angularInvFourier (lineCapProf κ W ε γ η) τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) :
    FracAdmissible (sobM s) (sobD s) (lineCapProf κ W ε γ η) := by
  have hc : ContDiff ℝ (sobM s) (lineCapProf κ W ε γ η) := lineCapProf_contDiff hW.1
  have hcs : HasCompactSupport (lineCapProf κ W ε γ η) := lineCapProf_hasCompactSupport hε hη hW.2
  have hcsk (k : ℕ) : HasCompactSupport (iteratedDeriv k (lineCapProf κ W ε γ η)) := by
    induction k with
    | zero => simpa using hcs
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hck (k : ℕ) (hk : k ≤ sobM s) : Continuous (iteratedDeriv k (lineCapProf κ W ε γ η)) :=
    hc.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hi : ∀ k ≤ sobM s, Integrable (iteratedDeriv k (lineCapProf κ W ε γ η)) :=
    fun k hk ↦ (hck k hk).integrable_of_hasCompactSupport (hcsk k)
  have h2 : ∀ k ≤ sobM s, MemLp (iteratedDeriv k (lineCapProf κ W ε γ η)) 2 :=
    fun k hk ↦ (hck k hk).memLp_of_hasCompactSupport (hcsk k)
  refine ⟨hc, hi, h2, ?_⟩
  have hG := lintegral_weight_eq_fracEnergy (sobD_nonneg (by linarith)) (sobD_lt_one s) hc hi h2
  rw [sobM_add_sobD] at hG
  have hlt : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ (s / 2)) *
      ‖angularInvFourier (lineCapProf κ W ε γ η) τ‖ₑ ^ 2 < ⊤ := by
    have h := hint.lintegral_lt_top
    refine lt_of_le_of_lt (le_of_eq ?_) h
    refine lintegral_congr fun τ ↦ ?_
    rw [mul_comm, ENNReal.ofReal_mul (by positivity), ofReal_norm_sq_eq_enorm_sq]
  rw [hG] at hlt
  intro htop
  rw [htop, ENNReal.mul_top (by simp [Real.pi_pos])] at hlt
  exact lt_irrefl _ hlt

/-- `Ψ` is real, so `conj Ψ̂(-σ) = Ψ̂(σ)`. -/
private theorem lineCapHat_star_neg (f : ℝ → ℝ) (σ : ℝ) :
    star (lineCapHat f (-σ)) = lineCapHat f σ := by
  unfold lineCapHat angularInvFourier
  rw [star_mul']
  simp only [Complex.star_def]
  rw [← integral_conj]
  congr 1
  · simp [map_inv₀, map_ofNat]
  · refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I]
    congr 2
    push_cast
    ring

/-! ## The reduction -/

section Reduction

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s
local notation "tr(" v ", " ψ ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ))) ∂μ𝔽
local notation "tr'(" v ", " ψ ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * ((Complex.I * (L g : ℂ)) *
    Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))) ∂μ𝔽

/-- The vector of `W(s)` representing `v ↦ ∫ v η Φ(L)`, for `∫ |Φ|² (1 + τ²)^{-s/2} < ∞`: it is
`conj η · (conj Φ (1 + τ²)^{-s/2}) ∘ L`. -/
private theorem lineCap_vec {s : ℝ} (η : PontryaginDual C𝔽) (Φ : ℝ → ℂ) (hΦ : Measurable Φ)
    (hi : Integrable fun τ : ℝ ↦ ‖Φ τ‖ ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹) :
    ∃ r : W(s), (∀ v : W(s), Integrable (fun g ↦ v g * ((η g : ℂ) * Φ (L g))) μ𝔽 ∧
        ⟪r, v⟫_ℂ = ∫ g, v g * ((η g : ℂ) * Φ (L g)) ∂μ𝔽) ∧
      (r : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) *
        (star (Φ (L y)) * ((((1 + L y ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)) := by
  set U : ℝ → ℂ := fun τ ↦ star (Φ τ) * ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) with hUdef
  have hU : Measurable U :=
    (continuous_star.measurable.comp hΦ).mul
      (by fun_prop : Measurable fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (s / 2))⁻¹).complex_ofReal
  have hpt (τ : ℝ) : ‖U τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ =
      ‖Φ τ‖ ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
    rw [lineSob_density]
    have hd : (0 : ℝ) < (1 + τ ^ 2) ^ (s / 2) := by positivity
    simp only [hUdef, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    field_simp
  have hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ) := by
    simp_rw [hpt]; exact hi
  refine ⟨stripVec (α := 0) (s := s) η U hU hUi, fun v ↦ ?_, stripVec_ae η U hU hUi⟩
  obtain ⟨hint, heq⟩ := stripVec_inner η U hU hUi v
  have hfun : (fun g ↦ v g * ((η g : ℂ) * (star (U (L g)) *
      ((intervalSobolevDensity (-0) 0 s (L g) : ℝ) : ℂ)))) =
      fun g ↦ v g * ((η g : ℂ) * Φ (L g)) := by
    funext g
    rw [lineSob_density]
    have hd : (0 : ℝ) < (1 + L g ^ 2) ^ (s / 2) := by positivity
    simp only [hUdef, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    rw [mul_assoc (Φ (L g)), ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one,
      mul_one]
  rw [hfun] at hint heq
  exact ⟨hint, heq⟩

/-- The transforms at `t` are integrals of integrable functions, for `s > 3`. -/
private theorem lineCap_tr_integrable {s : ℝ} (hs3 : 3 < s) (η : PontryaginDual C𝔽) (v : W(s))
    (t : ℝ) :
    Integrable (fun g ↦ v g * ((η g : ℂ) *
        Complex.exp (((t : ℝ) : ℂ) * Complex.I * (L g : ℂ)))) μ𝔽 ∧
      Integrable (fun g ↦ v g * ((η g : ℂ) * ((Complex.I * (L g : ℂ)) *
        Complex.exp (((t : ℝ) : ℂ) * Complex.I * (L g : ℂ))))) μ𝔽 := by
  have hn (τ : ℝ) : ‖Complex.exp (((t : ℝ) : ℂ) * Complex.I * (τ : ℂ))‖ = 1 := by
    rw [show ((t : ℝ) : ℂ) * Complex.I * (τ : ℂ) = ((t * τ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  obtain ⟨r0, hr0, -⟩ := lineCap_vec (s := s) η
    (fun τ : ℝ ↦ Complex.exp (((t : ℝ) : ℂ) * Complex.I * (τ : ℂ))) (by fun_prop) (by
      have h := integrable_inv_one_add_sq_rpow (σ := s / 2) (by linarith)
      refine h.congr (ae_of_all _ fun τ ↦ ?_)
      simp only [hn, one_pow, one_mul])
  obtain ⟨r1, hr1, -⟩ := lineCap_vec (s := s) η
    (fun τ : ℝ ↦ (Complex.I * (τ : ℂ)) * Complex.exp (((t : ℝ) : ℂ) * Complex.I * (τ : ℂ)))
    (by fun_prop) (by
      have h := lineSob_integrable_moment (s := s) (k := 1) (by push_cast; linarith)
      refine h.congr (ae_of_all _ fun τ ↦ ?_)
      simp only [norm_mul, hn, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
        mul_one, sq_abs])
  exact ⟨(hr0 v).1, (hr1 v).1⟩

variable (a : ℝ) (hα : (0 : ℝ) ≤ 0) {s : ℝ} (hs : 1 < s)

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev F a hI hs₀
local notation "Hs" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "jets(" χ ")" => SpectralStripJetIndex (F := F) χ a 0 s
local notation "Bases(" χ ", " x ", " f ")" => (IsSpectralMarkushevichBasis x f ∧ ∀ j,
  spectralSobolevDualEmbedding F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))

/-- A retained jet of order zero is the transform at its ordinate (`lineCap_jet_tr0` of
`Sec4b_LineCapPairs`). -/
private theorem lineCap_jet0 (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (l : jets(χ)) {ω : PontryaginDual C₁} {γ : ℝ}
    (hl : l.val.1 = ω ∧ l.val.2.2.1 = γ ∧ l.val.2.2.2 = 0) (v : W(s)) :
    f l ((Θ₀).mkQ v) = tr(v, χ ω, γ) := by
  rw [stripSpacing_functional_apply a hα hI hs₀ χ l (f l) (hb.2 l) v,
    (lineSob_jetIndex_data χ l).1, hl.1, hl.2.1, hl.2.2]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  simp only [lineFour_spectralZeroJet_eq, pow_zero, mul_one]
  congr 3
  push_cast
  ring

/-- A retained jet of order one is `-i` times the derivative of the transform at its ordinate
(`lineCap_jet_tr1` of `Sec4b_LineCapPairs`). -/
private theorem lineCap_jet1 (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (l : jets(χ)) {ω : PontryaginDual C₁} {γ : ℝ}
    (hl : l.val.1 = ω ∧ l.val.2.2.1 = γ ∧ l.val.2.2.2 = 1) (v : W(s)) :
    tr'(v, χ ω, γ) = Complex.I * f l ((Θ₀).mkQ v) := by
  rw [stripSpacing_functional_apply a hα hI hs₀ χ l (f l) (hb.2 l) v,
    (lineSob_jetIndex_data χ l).1, hl.1, hl.2.1, hl.2.2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  simp only [lineFour_spectralZeroJet_eq, pow_one]
  rw [show Complex.exp (↑(γ * L g) * Complex.I) = Complex.exp ((γ : ℂ) * Complex.I * (L g : ℂ)) by
    congr 1; push_cast; ring]
  ring

/-- The lift of `q` lies in the orthogonal complement of the theta subspace and maps to `q`. -/
private theorem lineCap_lift_facts (q : Hs) :
    Sₐ(q) ∈ (Θ₀)ᗮ ∧ (Θ₀).mkQ (Sₐ(q)) = q := by
  refine ⟨((Θ₀).quotientEquivOrthogonal q).property, ?_⟩
  rw [Submodule.mkQ_apply,
    ← Submodule.quotientEquivOrthogonal_symm_eq_mk _ _ ((Θ₀).quotientEquivOrthogonal q).property]
  simp

/-- The transform at `t` (`p = 0`) and its derivative (`p = 1`, `s > 3`) are inner products with
vectors of `W(s)`, with explicit profiles. -/
private theorem lineCap_trVec {s : ℝ} (hs3 : 3 < s) (θ : PontryaginDual C𝔽) (t : ℝ) (p : ℕ)
    (hp : p ≤ 1) :
    ∃ r : W(s), (∀ v : W(s), ⟪r, v⟫_ℂ = ∫ g, v g * ((θ g : ℂ) *
        ((Complex.I * (L g : ℂ)) ^ p * Complex.exp (((t : ℝ) : ℂ) * Complex.I * (L g : ℂ)))) ∂μ𝔽) ∧
      (r : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (θ y : ℂ) *
        (star ((Complex.I * (L y : ℂ)) ^ p * Complex.exp (((t : ℝ) : ℂ) * Complex.I * (L y : ℂ))) *
          ((((1 + L y ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)) := by
  have hn (τ : ℝ) : ‖Complex.exp (((t : ℝ) : ℂ) * Complex.I * (τ : ℂ))‖ = 1 := by
    rw [show ((t : ℝ) : ℂ) * Complex.I * (τ : ℂ) = ((t * τ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  obtain ⟨r, hr, hae⟩ := lineCap_vec (s := s) θ
    (fun τ : ℝ ↦ (Complex.I * (τ : ℂ)) ^ p * Complex.exp (((t : ℝ) : ℂ) * Complex.I * (τ : ℂ)))
    (by fun_prop) (by
      have h := lineSob_integrable_moment (s := s) (k := p) (by
        have : (p : ℝ) ≤ 1 := by exact_mod_cast hp
        linarith)
      refine h.congr (ae_of_all _ fun τ ↦ ?_)
      have hΦ :
          ‖(Complex.I * (τ : ℂ)) ^ p * Complex.exp (((t : ℝ) : ℂ) * Complex.I * (τ : ℂ))‖ ^ 2 =
          τ ^ (2 * p) := by
        rw [norm_mul, norm_pow, hn, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          one_mul, mul_one, ← abs_pow, sq_abs, ← pow_mul, mul_comm]
      simp only
      rw [hΦ])
  exact ⟨r, fun v ↦ (hr v).2, hae⟩

/-- The exponential side of the midpoint identity (the left side of `lineCap_midpoint_exp`). -/
private def lineCapPhi (μ ε γ η : ℝ) (τ : ℝ) : ℂ :=
  Complex.exp (((γ + ε * η : ℝ) : ℂ) * Complex.I * τ) -
      (Complex.exp ((γ : ℂ) * Complex.I * τ) +
        Complex.exp (((γ + 2 * (ε * η) : ℝ) : ℂ) * Complex.I * τ)) / 2 +
    ((1 + 2 * μ) / 4 : ℂ) * (Complex.I * ((ε * η * τ : ℝ) : ℂ)) *
      (Complex.exp (((γ + 2 * (ε * η) : ℝ) : ℂ) * Complex.I * τ) -
        Complex.exp ((γ : ℂ) * Complex.I * τ))

/-- The vector `Y` of the midpoint functional: `⟪Y, v⟫ = F(m) - (F(γ) + F(γ'))/2 +
((1 + 2μ)/4) εη (F'(γ') - F'(γ))`, and `Y = conj θ · (conj Φ (1 + τ²)^{-s/2}) ∘ L`. -/
private theorem lineCap_Yvec {s : ℝ} (hs3 : 3 < s) (θ : PontryaginDual C𝔽) (μ ε γ η : ℝ) :
    ∃ Y : W(s), (∀ v : W(s), ⟪Y, v⟫_ℂ = tr(v, θ, γ + ε * η) -
        (tr(v, θ, γ) + tr(v, θ, γ + 2 * (ε * η))) / 2 +
        ((1 + 2 * μ) / 4 : ℂ) * ((ε * η : ℝ) : ℂ) *
          (tr'(v, θ, γ + 2 * (ε * η)) - tr'(v, θ, γ))) ∧
      (Y : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (θ y : ℂ) *
        (star (lineCapPhi μ ε γ η (L y)) * ((((1 + L y ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)) := by
  obtain ⟨rm, hrm, hem⟩ := lineCap_trVec hs3 θ (γ + ε * η) 0 (by norm_num)
  obtain ⟨r0, hr0, he0⟩ := lineCap_trVec hs3 θ γ 0 (by norm_num)
  obtain ⟨r2, hr2, he2⟩ := lineCap_trVec hs3 θ (γ + 2 * (ε * η)) 0 (by norm_num)
  obtain ⟨d0, hd0, hf0⟩ := lineCap_trVec hs3 θ γ 1 le_rfl
  obtain ⟨d2, hd2, hf2⟩ := lineCap_trVec hs3 θ (γ + 2 * (ε * η)) 1 le_rfl
  set c : ℝ := (1 + 2 * μ) / 4 * (ε * η) with hc
  refine ⟨rm - ((1 / 2 : ℝ) : ℂ) • r0 - ((1 / 2 : ℝ) : ℂ) • r2 + (c : ℂ) • (d2 - d0),
    fun v ↦ ?_, ?_⟩
  · simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal, hrm, hr0, hr2,
      hd0, hd2, pow_zero, one_mul, pow_one]
    rw [hc]
    push_cast
    ring
  · have hac := (lineTwo_ac (F := F) 0 s).ae_le
    filter_upwards [hem, he0, he2, hf0, hf2,
      hac (Lp.coeFn_add (rm - ((1 / 2 : ℝ) : ℂ) • r0 - ((1 / 2 : ℝ) : ℂ) • r2)
        ((c : ℂ) • (d2 - d0))),
      hac (Lp.coeFn_sub (rm - ((1 / 2 : ℝ) : ℂ) • r0) (((1 / 2 : ℝ) : ℂ) • r2)),
      hac (Lp.coeFn_sub rm (((1 / 2 : ℝ) : ℂ) • r0)),
      hac (Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) r0), hac (Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) r2),
      hac (Lp.coeFn_smul (c : ℂ) (d2 - d0)), hac (Lp.coeFn_sub d2 d0)]
      with y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    simp only [h6, h7, h8, h9, h10, h11, h12, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [h1, h2, h3, h4, h5]
    simp only [lineCapPhi, pow_zero, one_mul, pow_one, star_sub, star_add, star_mul', star_div₀,
      hc]
    simp only [Complex.star_def, map_ofNat, map_one, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring

/-- The vector of `W(s)` with the rescaled profile `κ W(ε(t - γ)/η)`: it exists, its profile is
admissible, and its squared norm is `c⁻¹ |κ|² η^{1-s} ∫ |Ŵ|² (η² + σ²)^{s/2}`. -/
private theorem lineCap_profVec {s : ℝ} (hs3 : 3 < s) (hs5 : s ≤ 5) (θ : PontryaginDual C𝔽)
    (κ : ℂ) {W : ℝ → ℝ} (hW : LineCapProfile s W) {ε γ η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η)
    (hη1 : η ≤ 1) (h1 : Integrable fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat W τ‖ ^ 2)
    (h2 : Integrable fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat W τ‖ ^ 2) :
    ∃ X : W(s), LineSobHasProfile s θ X (lineCapProf κ W ε γ η) ∧
      FracAdmissible (sobM s) (sobD s) (lineCapProf κ W ε γ η) ∧
      ‖X‖ ^ 2 = ((lineTwoScalar F : ℝ))⁻¹ * ‖κ‖ ^ 2 * (η ^ (s - 1))⁻¹ *
        ∫ σ, ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2) := by
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hWm : Measurable W := hW.1.continuous.measurable
  obtain ⟨hGi, -⟩ := lineCap_weighted_integrable hs3 hs5 hη hη1 hWm h1 h2
  set G : ℝ → ℝ := fun σ ↦ ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2) with hG
  -- the weighted transform of the profile, pointwise
  have hpt (τ : ℝ) : ‖angularInvFourier (lineCapProf κ W ε γ η) τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) =
      ‖κ‖ ^ 2 * η ^ 2 * (η ^ s)⁻¹ * G (ε * η * τ) := by
    rw [lineCapProf_hat κ W hε hη, lineCap_weight_scale hε hη s τ]
    simp only [hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    rw [show ↑(-(γ * τ)) * Complex.I = ((-(γ * τ) : ℝ) : ℂ) * Complex.I from rfl,
      Complex.norm_exp_ofReal_mul_I]
    ring
  have hint : Integrable fun τ : ℝ ↦
      ‖angularInvFourier (lineCapProf κ W ε γ η) τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) := by
    simp_rw [hpt]
    exact (lineCap_integrable_scale hε hη hGi).const_mul _
  have hadm := lineCapProf_fracAdmissible (by linarith) hε hη hW hint
  obtain ⟨X, hX⟩ := lineSob_exists_profile (F := F) (by linarith) θ hadm
  refine ⟨X, hX, hadm, ?_⟩
  have hm : Measurable (lineFourLogProfile F (lineCapProf κ W ε γ η)) :=
    measurable_const.mul
      (measurable_angularInvFourier (lineCapProf_contDiff hW.1).continuous.measurable)
  rw [lineSob_norm_sq s X (fun y ↦ star (θ y : ℂ)) (fun y ↦ by simp) _ hm hX]
  have hpt' (τ : ℝ) : ‖lineFourLogProfile F (lineCapProf κ W ε γ η) τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) =
      ((lineTwoScalar F : ℝ)⁻¹) ^ 2 * (‖κ‖ ^ 2 * η ^ 2 * (η ^ s)⁻¹ * G (ε * η * τ)) := by
    rw [← hpt, lineFourLogProfile, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    ring
  simp_rw [hpt']
  rw [integral_const_mul, integral_const_mul, lineCap_integral_scale hε hη G]
  have hs1 : η ^ (s - 1) = η ^ s * η⁻¹ := by
    rw [Real.rpow_sub hη, Real.rpow_one, div_eq_mul_inv]
  rw [hs1]
  field_simp

open Classical in
/-- The coordinates of a vector with a rescaled profile: at the jets of type `ω` at `γ` they are
`κ W(0)` (order zero) and `-i κ (ε/η) W'(0)` (order one); at the other jets of type `ω`, which
are at distance at least `2η`, and at the jets of other types, zero. -/
private theorem lineCap_profVec_coord (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs)
    (hb : Bases(χ, x, f)) (hs3 : 3 < s) (hs5 : s ≤ 5) {ω : PontryaginDual C₁} {κ : ℂ}
    {W : ℝ → ℝ} (hW : LineCapProfile s W) {ε γ η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η)
    {X : W(s)} (hadm : FracAdmissible (sobM s) (sobD s) (lineCapProf κ W ε γ η))
    (hX : LineSobHasProfile s (χ ω) X (lineCapProf κ W ε γ η)) (l : jets(χ)) :
    f l ((Θ₀).mkQ X) = if l.val.1 = ω then
      (if l.val.2.2.1 = γ then
        (if l.val.2.2.2 = 0 then κ * W 0 else -Complex.I * (κ * ((ε / η * deriv W 0 : ℝ) : ℂ)))
      else if 2 * η ≤ |l.val.2.2.1 - γ| then 0 else f l ((Θ₀).mkQ X))
    else 0 := by
  have hd : Differentiable ℝ W := hW.1.differentiable (by
    have : 1 ≤ sobM s := le_sobM_of_two_mul_add_one_lt (k := 1) (by push_cast; linarith)
    exact_mod_cast (show sobM s ≠ 0 by omega))
  obtain ⟨-, hk⟩ := lineSob_jetIndex_data χ l
  have hk1 : l.val.2.2.2 ≤ 1 := by
    by_contra h
    have : (2 : ℝ) ≤ l.val.2.2.2 := by exact_mod_cast (show 2 ≤ l.val.2.2.2 by omega)
    linarith
  have hcoord := lineSob_coord a hα hI hs₀ (by linarith) χ hχ f hb.2 l hadm hX
  by_cases hω : l.val.1 = ω
  · rw [ite_eq_left hω, hcoord, ite_eq_left hω]
    have hder (t : ℝ) : deriv (lineCapProf κ W ε γ η) t =
        κ * ((ε / η * deriv W (ε * (t - γ) / η) : ℝ) : ℂ) :=
      (lineCapProf_hasDerivAt hd t).deriv
    by_cases hγ : l.val.2.2.1 = γ
    · rw [ite_eq_left hγ, hγ]
      interval_cases hkk : l.val.2.2.2
      · simp [lineCapProf]
      · simp only [one_ne_zero, ite_false, pow_one, iteratedDeriv_one, hder, sub_self, mul_zero,
          zero_div]
    · rw [ite_eq_right hγ]
      split_ifs with hfar
      · have hz (t : ℝ) (ht : 2 * η ≤ |t - γ|) : lineCapProf κ W ε γ η t = 0 :=
          lineCapProf_eq_zero hε hη hW.2 ht
        interval_cases hkk : l.val.2.2.2
        · simp [hz _ hfar]
        · rw [pow_one, iteratedDeriv_one, hder]
          have h2 : 2 ≤ |ε * (l.val.2.2.1 - γ) / η| := by
            rw [abs_div, abs_mul, lineCap_abs_eps hε, one_mul, abs_of_pos hη, le_div_iff₀ hη]
            linarith
          rw [lineCap_deriv_eq_zero hd hW.2 h2]
          simp
      · rfl
  · rw [ite_eq_right hω, hcoord, ite_eq_right hω]

/-- `‖z + w‖² = ‖z‖² + 2 Re(z conj w) + ‖w‖²`. -/
private theorem lineCap_norm_add_sq (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * star w).re + ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im]
  ring

/-- The rescaled `D²` integrand: `‖σ² Ψ̂ + w x̂‖² / w`, `w = (η² + σ²)^{s/2}`. -/
private def lineCapGD (s η μ : ℝ) (xx : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ‖((σ ^ 2 : ℝ) : ℂ) * lineCapHat (lineCapPsi μ) σ +
      (((η ^ 2 + σ ^ 2) ^ (s / 2) : ℝ) : ℂ) * lineCapHat xx σ‖ ^ 2 / (η ^ 2 + σ ^ 2) ^ (s / 2)

/-- AM-GM for the cross term: `σ² ‖a‖ ‖b‖ ≤ ½ (|σ|^{-2δ} ‖a‖² + |σ|^{4+2δ} ‖b‖²)`. -/
private theorem lineCap_cross_le {σ δ : ℝ} (hσ : σ ≠ 0) (a b : ℝ) :
    σ ^ 2 * (a * b) ≤ (|σ| ^ (-2 * δ) * a ^ 2 + |σ| ^ (4 + 2 * δ) * b ^ 2) / 2 := by
  have hx : 0 < |σ| := abs_pos.mpr hσ
  set p := |σ| ^ (-δ) with hp
  set q := |σ| ^ (2 + δ) with hq
  have hpq : p * q = σ ^ 2 := by
    rw [hp, hq, ← Real.rpow_add hx, show -δ + (2 + δ) = (2 : ℝ) by ring, Real.rpow_two, sq_abs]
  have hp2 : |σ| ^ (-2 * δ) = p ^ 2 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  have hq2 : |σ| ^ (4 + 2 * δ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  rw [hp2, hq2, ← hpq]
  nlinarith [sq_nonneg (p * a - q * b)]

/-- The pointwise bound on the rescaled `D²` integrand by the scale-free one plus the finite-gap
correction, for `σ ≠ 0`. -/
private theorem lineCapGD_le {s η μ : ℝ} (hs3 : 3 < s) (hs5 : s ≤ 5) (hη : 0 < η) (hη1 : η ≤ 1)
    (xx : ℝ → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    lineCapGD s η μ xx σ ≤
      |σ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) σ‖ ^ 2 +
        2 * (σ ^ 2 * (lineCapHat (lineCapPsi μ) σ * star (lineCapHat xx σ)).re) +
        |σ| ^ s * ‖lineCapHat xx σ‖ ^ 2 +
        lineCapEc s * η ^ 2 * ((2 + σ ^ 4) * ‖lineCapHat xx σ‖ ^ 2) := by
  set w := (η ^ 2 + σ ^ 2) ^ (s / 2) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  set A := lineCapHat (lineCapPsi μ) σ
  set B := lineCapHat xx σ
  have h1 : ‖((σ ^ 2 : ℝ) : ℂ) * A‖ ^ 2 / w ≤ |σ| ^ (-2 * (s / 2 - 2)) * ‖A‖ ^ 2 := by
    have h := lineCap_finiteGap_inv_weight_le (δ := s / 2 - 2) hη (by linarith) hσ
    rw [show 2 + (s / 2 - 2) = s / 2 by ring] at h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      show (σ ^ 2) ^ 2 = σ ^ 4 by ring, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have h2 : 2 * (((σ ^ 2 : ℝ) : ℂ) * A * star ((w : ℂ) * B)).re / w =
      2 * (σ ^ 2 * (A * star B).re) := by
    rw [star_mul', show star (w : ℂ) = (w : ℂ) from Complex.conj_ofReal w]
    rw [show ((σ ^ 2 : ℝ) : ℂ) * A * ((w : ℂ) * star B) = ((σ ^ 2 * w : ℝ) : ℂ) * (A * star B) by
      push_cast; ring, Complex.re_ofReal_mul]
    field_simp
  have h3 : ‖(w : ℂ) * B‖ ^ 2 / w ≤
      |σ| ^ s * ‖B‖ ^ 2 + lineCapEc s * η ^ 2 * ((2 + σ ^ 4) * ‖B‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0.le, mul_pow, sq, mul_assoc,
      mul_div_cancel_left₀ _ hw0.ne']
    have h := lineCap_finiteGap_weight_le (δ := s / 2 - 2) hη hη1 (by linarith) (by linarith) σ
    rw [show 2 + (s / 2 - 2) = s / 2 by ring, show 2 * (s / 2) = s by ring] at h
    unfold lineCapEc
    calc w * ‖B‖ ^ 2 ≤ (|σ| ^ s + s / 2 * 2 ^ max (s / 2 - 2) 0 * η ^ 2 * (2 + σ ^ 4)) * ‖B‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  unfold lineCapGD
  rw [lineCap_norm_add_sq, add_div, add_div]
  linarith

/-- The integrated bound on the rescaled `D²`: `∫ G_D ≤ P + 2C + R + E η² ∫ (2 + σ⁴) |x̂|²`, with
`G_D ≥ 0` and the cross term integrable. -/
private theorem lineCap_ID_le {s η μ : ℝ} (hs3 : 3 < s) (hs5 : s ≤ 5) (hη : 0 < η) (hη1 : η ≤ 1)
    {xx : ℝ → ℝ} (hxm : Measurable xx)
    (hP : Integrable fun τ : ℝ ↦ |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2)
    (hx1 : Integrable fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat xx τ‖ ^ 2)
    (hx2 : Integrable fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat xx τ‖ ^ 2) :
    Integrable (fun τ : ℝ ↦ τ ^ 2 * (lineCapHat (lineCapPsi μ) τ * star (lineCapHat xx τ)).re) ∧
      (∀ σ, 0 ≤ lineCapGD s η μ xx σ) ∧
      ∫ σ, lineCapGD s η μ xx σ ≤
        (∫ τ, |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2) +
          2 * (∫ τ, τ ^ 2 * (lineCapHat (lineCapPsi μ) τ * star (lineCapHat xx τ)).re) +
          (∫ τ, |τ| ^ s * ‖lineCapHat xx τ‖ ^ 2) +
          lineCapEc s * η ^ 2 * ∫ τ, (2 + τ ^ 4) * ‖lineCapHat xx τ‖ ^ 2 := by
  have hAm : Measurable (lineCapHat (lineCapPsi μ)) := by
    unfold lineCapHat
    refine measurable_angularInvFourier (Complex.measurable_ofReal.comp ?_)
    unfold lineCapPsi
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  have hBm : Measurable (lineCapHat xx) := by
    unfold lineCapHat
    exact measurable_angularInvFourier (Complex.measurable_ofReal.comp hxm)
  have hne : ∀ᵐ τ : ℝ, τ ≠ 0 := by
    rw [ae_iff]; simp
  have hC : Integrable fun τ : ℝ ↦
      τ ^ 2 * (lineCapHat (lineCapPsi μ) τ * star (lineCapHat xx τ)).re := by
    refine ((hP.add hx1).div_const 2).mono' (by fun_prop) ?_
    filter_upwards [hne] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg τ)]
    have hre : |(lineCapHat (lineCapPsi μ) τ * star (lineCapHat xx τ)).re| ≤
        ‖lineCapHat (lineCapPsi μ) τ‖ * ‖lineCapHat xx τ‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
    have h := lineCap_cross_le (δ := s / 2 - 2) hτ ‖lineCapHat (lineCapPsi μ) τ‖
      ‖lineCapHat xx τ‖
    rw [show 4 + 2 * (s / 2 - 2) = s by ring] at h
    calc τ ^ 2 * |(lineCapHat (lineCapPsi μ) τ * star (lineCapHat xx τ)).re|
        ≤ τ ^ 2 * (‖lineCapHat (lineCapPsi μ) τ‖ * ‖lineCapHat xx τ‖) :=
          mul_le_mul_of_nonneg_left hre (sq_nonneg τ)
      _ ≤ _ := by simpa [mul_comm] using h
  have hG0 (σ : ℝ) : 0 ≤ lineCapGD s η μ xx σ := by
    unfold lineCapGD
    positivity
  refine ⟨hC, hG0, ?_⟩
  have hH : Integrable fun σ : ℝ ↦
      |σ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) σ‖ ^ 2 +
        2 * (σ ^ 2 * (lineCapHat (lineCapPsi μ) σ * star (lineCapHat xx σ)).re) +
        |σ| ^ s * ‖lineCapHat xx σ‖ ^ 2 +
        lineCapEc s * η ^ 2 * ((2 + σ ^ 4) * ‖lineCapHat xx σ‖ ^ 2) :=
    ((hP.add (hC.const_mul 2)).add hx1).add (hx2.const_mul _)
  calc ∫ σ, lineCapGD s η μ xx σ
      ≤ ∫ σ, (|σ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) σ‖ ^ 2 +
          2 * (σ ^ 2 * (lineCapHat (lineCapPsi μ) σ * star (lineCapHat xx σ)).re) +
          |σ| ^ s * ‖lineCapHat xx σ‖ ^ 2 +
          lineCapEc s * η ^ 2 * ((2 + σ ^ 4) * ‖lineCapHat xx σ‖ ^ 2)) := by
        refine integral_mono_of_nonneg (ae_of_all _ hG0) hH ?_
        filter_upwards [hne] with σ hσ
        exact lineCapGD_le hs3 hs5 hη hη1 xx hσ
    _ = _ := by
        rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul]
        · exact hP
        · exact hC.const_mul 2
        · exact hP.add (hC.const_mul 2)
        · exact hx1
        · exact (hP.add (hC.const_mul 2)).add hx1
        · exact hx2.const_mul _

/-- The pointwise identity behind `‖Z‖²`: with `λ = c π η^{s-1}`, the weighted square of
`conj Φ (1 + τ²)^{-s/2} - λ c⁻¹ U_X` is `π² η^s G_D(εητ)`. -/
private theorem lineCap_UZ_eq {s μ ε γ η c : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η) (hc : 0 < c)
    (xx : ℝ → ℝ) (τ : ℝ) :
    ‖star (lineCapPhi μ ε γ η τ) * ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) -
        ((c * Real.pi * η ^ (s - 1) : ℝ) : ℂ) *
          (((c⁻¹ : ℝ) : ℂ) * angularInvFourier (lineCapProf 1 xx ε γ η) τ)‖ ^ 2 *
      (1 + τ ^ 2) ^ (s / 2) =
    Real.pi ^ 2 * η ^ s * lineCapGD s η μ xx (ε * η * τ) := by
  have hεε := lineCap_eps_sq hε
  set d := (1 + τ ^ 2) ^ (s / 2) with hd_def
  have hd : 0 < d := by positivity
  have hw := lineCap_weight_scale hε hη s τ
  rw [← hd_def] at hw
  set w := (η ^ 2 + (ε * η * τ) ^ 2) ^ (s / 2) with hw_def
  have hηs : 0 < η ^ s := Real.rpow_pos_of_pos hη s
  have hdw : η ^ s * d = w := by rw [hw]; field_simp
  have hΦ : lineCapPhi μ ε γ η τ = -((Real.pi * η ^ 2 * τ ^ 2 : ℝ) : ℂ) *
      Complex.exp ((γ : ℂ) * Complex.I * τ) * lineCapHat (lineCapPsi μ) (-(ε * η * τ)) := by
    unfold lineCapPhi
    exact lineCap_midpoint_exp μ hε γ η τ
  have hstarE : star (Complex.exp ((γ : ℂ) * Complex.I * τ)) =
      Complex.exp (↑(-(γ * τ)) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hA := lineCapProf_hat 1 xx hε hη γ τ
  set E := Complex.exp (↑(-(γ * τ)) * Complex.I) with hE
  have hEn : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have e1 : ((Real.pi * η ^ 2 * τ ^ 2 : ℝ) : ℂ) * ((d⁻¹ : ℝ) : ℂ) =
      ((Real.pi * d⁻¹ : ℝ) : ℂ) * (((ε * η * τ) ^ 2 : ℝ) : ℂ) := by
    have : Real.pi * η ^ 2 * τ ^ 2 * d⁻¹ = Real.pi * d⁻¹ * (ε * η * τ) ^ 2 := by
      linear_combination (-(Real.pi * d⁻¹ * η ^ 2 * τ ^ 2)) * hεε
    exact_mod_cast this
  have e2 : ((c * Real.pi * η ^ (s - 1) : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) * (η : ℂ) =
      ((Real.pi * d⁻¹ : ℝ) : ℂ) * (w : ℂ) := by
    have h1 : η ^ (s - 1) * η = η ^ s := by
      rw [Real.rpow_sub hη, Real.rpow_one]; field_simp
    have : c * Real.pi * η ^ (s - 1) * c⁻¹ * η = Real.pi * d⁻¹ * w := by
      rw [← hdw]; field_simp; linear_combination h1
    exact_mod_cast this
  have hinner : star (lineCapPhi μ ε γ η τ) * ((d⁻¹ : ℝ) : ℂ) -
      ((c * Real.pi * η ^ (s - 1) : ℝ) : ℂ) *
        (((c⁻¹ : ℝ) : ℂ) * angularInvFourier (lineCapProf 1 xx ε γ η) τ) =
      E * (-((Real.pi * d⁻¹ : ℝ) : ℂ) * ((((ε * η * τ) ^ 2 : ℝ) : ℂ) *
        lineCapHat (lineCapPsi μ) (ε * η * τ) + (w : ℂ) * lineCapHat xx (ε * η * τ))) := by
    rw [hΦ, hA, star_mul', star_mul', star_neg, hstarE, lineCapHat_star_neg, Complex.star_def,
      Complex.conj_ofReal]
    linear_combination (-(E * lineCapHat (lineCapPsi μ) (ε * η * τ))) * e1 +
      (-(E * lineCapHat xx (ε * η * τ))) * e2
  rw [hinner, norm_mul, hEn, one_mul, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  unfold lineCapGD
  rw [← hw_def, ← hdw]
  field_simp

/-- The residual vector `Z = Y - λ X`, `λ = c π η^{s-1}`, of the midpoint functional `Y` and the
vector `X` of the profile `x(ε(t - γ)/η)`: its pairing, and `2π ‖Z‖² ≤ c π² η^{s-1} (D + E η² W_x)`
for upper bounds `D`, `W_x` of the scale-free data. -/
private theorem lineCap_Zvec {s : ℝ} (hs3 : 3 < s) (hs5 : s ≤ 5) (θ : PontryaginDual C𝔽)
    (μ : ℝ) {ε γ η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η) (hη1 : η ≤ 1) {xx : ℝ → ℝ}
    (hxx : LineCapProfile s xx)
    (hP : Integrable fun τ : ℝ ↦ |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2)
    (hx1 : Integrable fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat xx τ‖ ^ 2)
    (hx2 : Integrable fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat xx τ‖ ^ 2) {D Wx : ℝ}
    (hD : 2 * Real.pi * ((∫ τ : ℝ, |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2) +
      2 * (∫ τ : ℝ, τ ^ 2 * (lineCapHat (lineCapPsi μ) τ * star (lineCapHat xx τ)).re) +
      (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat xx τ‖ ^ 2)) ≤ D)
    (hWx : 2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat xx τ‖ ^ 2) ≤ Wx) :
    ∃ Z X : W(s), LineSobHasProfile s θ X (lineCapProf 1 xx ε γ η) ∧
      FracAdmissible (sobM s) (sobD s) (lineCapProf 1 xx ε γ η) ∧
      (∀ v : W(s), ⟪Z, v⟫_ℂ = tr(v, θ, γ + ε * η) -
        (tr(v, θ, γ) + tr(v, θ, γ + 2 * (ε * η))) / 2 +
        ((1 + 2 * μ) / 4 : ℂ) * ((ε * η : ℝ) : ℂ) *
          (tr'(v, θ, γ + 2 * (ε * η)) - tr'(v, θ, γ)) -
        ((lineTwoScalar F * Real.pi * η ^ (s - 1) : ℝ) : ℂ) * ⟪X, v⟫_ℂ) ∧
      0 ≤ D + lineCapEc s * η ^ 2 * Wx ∧
      2 * Real.pi * ‖Z‖ ^ 2 ≤
        lineTwoScalar F * Real.pi ^ 2 * η ^ (s - 1) * (D + lineCapEc s * η ^ 2 * Wx) := by
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  obtain ⟨Y, hY, hYae⟩ := lineCap_Yvec hs3 θ μ ε γ η
  obtain ⟨X, hX, hadm, -⟩ := lineCap_profVec hs3 hs5 θ 1 hxx hε hη hη1 hx1 hx2
  set lam : ℝ := lineTwoScalar F * Real.pi * η ^ (s - 1) with hlam
  refine ⟨Y - (lam : ℂ) • X, X, hX, hadm, fun v ↦ ?_, ?_⟩
  · rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, hY v]
  obtain ⟨-, hG0, hGle⟩ := lineCap_ID_le hs3 hs5 hη hη1 hxx.1.continuous.measurable hP hx1 hx2
  have hEc : 0 ≤ lineCapEc s := by
    unfold lineCapEc
    have : 0 < s := by linarith
    positivity
  have hπ := Real.pi_pos
  have hkey : 2 * Real.pi * ∫ σ, lineCapGD s η μ xx σ ≤ D + lineCapEc s * η ^ 2 * Wx := by
    have h1 := mul_le_mul_of_nonneg_left hGle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h2 := mul_le_mul_of_nonneg_left hWx (by positivity : (0 : ℝ) ≤ lineCapEc s * η ^ 2)
    nlinarith
  have hGint : 0 ≤ ∫ σ, lineCapGD s η μ xx σ := integral_nonneg hG0
  refine ⟨by nlinarith, ?_⟩
  set U : ℝ → ℂ := fun τ ↦ star (lineCapPhi μ ε γ η τ) *
      ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) -
    (lam : ℂ) * lineFourLogProfile F (lineCapProf 1 xx ε γ η) τ with hU
  have hUm : Measurable U := by
    have h1 : Measurable (lineCapPhi μ ε γ η) := by unfold lineCapPhi; fun_prop
    have h2 : Measurable (lineFourLogProfile F (lineCapProf 1 xx ε γ η)) :=
      measurable_const.mul
        (measurable_angularInvFourier (lineCapProf_contDiff hxx.1).continuous.measurable)
    exact ((continuous_star.measurable.comp h1).mul
      (by fun_prop : Measurable fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (s / 2))⁻¹).complex_ofReal).sub
        (measurable_const.mul h2)
  have hZae : ((Y - (lam : ℂ) • X : W(s)) : C𝔽 → ℂ) =ᵐ[μ𝔽]
      fun y ↦ star (θ y : ℂ) * U (L y) := by
    have hac := (lineTwo_ac (F := F) 0 s).ae_le
    filter_upwards [hYae, hX, hac (Lp.coeFn_sub Y ((lam : ℂ) • X)),
      hac (Lp.coeFn_smul (lam : ℂ) X)] with y h1 h2 h3 h4
    rw [h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul, h1, h2]
    simp only [hU]
    ring
  rw [lineSob_norm_sq s _ (fun y ↦ star (θ y : ℂ)) (fun y ↦ by simp) U hUm hZae]
  have hpt (τ : ℝ) : ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) =
      Real.pi ^ 2 * η ^ s * lineCapGD s η μ xx (ε * η * τ) := by
    simp only [hU, lineFourLogProfile, hlam]
    exact lineCap_UZ_eq hε hη hc xx τ
  simp_rw [hpt]
  rw [integral_const_mul, lineCap_integral_scale hε hη (lineCapGD s η μ xx)]
  have hs1 : η ^ s = η ^ (s - 1) * η := by
    rw [Real.rpow_sub hη, Real.rpow_one]; field_simp
  have hη' : 0 < η ^ (s - 1) := Real.rpow_pos_of_pos hη _
  rw [hs1]
  have e : 2 * Real.pi * (lineTwoScalar F * (Real.pi ^ 2 * (η ^ (s - 1) * η) *
      (η⁻¹ * ∫ σ, lineCapGD s η μ xx σ))) =
      lineTwoScalar F * Real.pi ^ 2 * η ^ (s - 1) * (2 * Real.pi * ∫ σ, lineCapGD s η μ xx σ) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hkey (by positivity)

/-- The vector of the profile `κ W(ε(t - γ)/η)`, with `2π c η^{s-1} ‖V‖² ≤ |κ|² (N + E η² W_W)`
for upper bounds `N`, `W_W` of the scale-free data. -/
private theorem lineCap_Vvec {s : ℝ} (hs3 : 3 < s) (hs5 : s ≤ 5) (θ : PontryaginDual C𝔽)
    (κ : ℂ) {W : ℝ → ℝ} (hW : LineCapProfile s W) {ε γ η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < η)
    (hη1 : η ≤ 1) (h1 : Integrable fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat W τ‖ ^ 2)
    (h2 : Integrable fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat W τ‖ ^ 2) {N WW : ℝ}
    (hN : 2 * Real.pi * (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat W τ‖ ^ 2) ≤ N)
    (hWW : 2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat W τ‖ ^ 2) ≤ WW) :
    ∃ V : W(s), LineSobHasProfile s θ V (lineCapProf κ W ε γ η) ∧
      FracAdmissible (sobM s) (sobD s) (lineCapProf κ W ε γ η) ∧
      0 ≤ N + lineCapEc s * η ^ 2 * WW ∧
      2 * Real.pi * (lineTwoScalar F * η ^ (s - 1) * ‖V‖ ^ 2) ≤
        ‖κ‖ ^ 2 * (N + lineCapEc s * η ^ 2 * WW) := by
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  obtain ⟨V, hV, hadm, hn⟩ := lineCap_profVec hs3 hs5 θ κ hW hε hη hη1 h1 h2
  obtain ⟨-, hle⟩ := lineCap_weighted_integrable hs3 hs5 hη hη1 hW.1.continuous.measurable h1 h2
  have hEc : 0 ≤ lineCapEc s := by
    unfold lineCapEc
    have : 0 < s := by linarith
    positivity
  have hπ := Real.pi_pos
  have hI0 : 0 ≤ ∫ σ, ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2) :=
    integral_nonneg fun σ ↦ by positivity
  have hkey : 2 * Real.pi * ∫ σ, ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2) ≤
      N + lineCapEc s * η ^ 2 * WW := by
    have h1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h2 := mul_le_mul_of_nonneg_left hWW (by positivity : (0 : ℝ) ≤ lineCapEc s * η ^ 2)
    nlinarith
  refine ⟨V, hV, hadm, by nlinarith, ?_⟩
  have hη' : 0 < η ^ (s - 1) := Real.rpow_pos_of_pos hη _
  rw [hn]
  have e : 2 * Real.pi * ((lineTwoScalar F : ℝ) * η ^ (s - 1) * (((lineTwoScalar F : ℝ))⁻¹ *
      ‖κ‖ ^ 2 * (η ^ (s - 1))⁻¹ * ∫ σ, ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2))) =
      ‖κ‖ ^ 2 * (2 * Real.pi * ∫ σ, ‖lineCapHat W σ‖ ^ 2 * (η ^ 2 + σ ^ 2) ^ (s / 2)) := by
    have hc' : (lineTwoScalar F : ℝ) ≠ 0 := hc.ne'
    have hK' : η ^ (s - 1) ≠ 0 := hη'.ne'
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hkey (by positivity)

open Classical in
/-- The core estimate. Let `q` be a vector of the quotient whose only nonzero coordinates are
`A₀`, `A₁` at the jets of orders zero and one of type `ω` at `γ`, and let the jets of type `ω`
at the other ordinates be at distance at least `2η` from `γ`, with jets of orders zero and one at
`γ' = γ + 2εη`. For a profile `W` with `κ W(0) = A₀`, `-i κ (ε/η) W'(0) = A₁`, and a profile `x`
with `x(0) = x'(0) = 0`, the transform `F` of the lift of `q` satisfies at `m = γ + εη`
`|F(m) - A₀/2 - ((1 + 2μ)/4) εη i A₁| ≤ (|κ|/2) √((D + E η² W_x)(N + E η² W_W))`. -/
private theorem lineCap_core (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs)
    (hb : Bases(χ, x, f)) (hs3 : 3 < s) (hs5 : s ≤ 5) {ω : PontryaginDual C₁} {ε γ η : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hgap : ∀ l : jets(χ), l.val.1 = ω → l.val.2.2.1 ≠ γ → 2 * η ≤ |l.val.2.2.1 - γ|)
    {j₀ j₁ j₀' j₁' : jets(χ)}
    (h₀ : j₀.val.1 = ω ∧ j₀.val.2.2.1 = γ ∧ j₀.val.2.2.2 = 0)
    (h₁ : j₁.val.1 = ω ∧ j₁.val.2.2.1 = γ ∧ j₁.val.2.2.2 = 1)
    (h₀' : j₀'.val.1 = ω ∧ j₀'.val.2.2.1 = γ + 2 * (ε * η) ∧ j₀'.val.2.2.2 = 0)
    (h₁' : j₁'.val.1 = ω ∧ j₁'.val.2.2.1 = γ + 2 * (ε * η) ∧ j₁'.val.2.2.2 = 1)
    (q : Hs) {A₀ A₁ : ℂ}
    (hq : ∀ l : jets(χ), f l q = if l.val.1 = ω ∧ l.val.2.2.1 = γ then
      (if l.val.2.2.2 = 0 then A₀ else A₁) else 0)
    (μ : ℝ) {xx : ℝ → ℝ} (hxx : LineCapProfile s xx) (hx0 : xx 0 = 0) (hxd : deriv xx 0 = 0)
    (hP : Integrable fun τ : ℝ ↦ |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2)
    (hx1 : Integrable fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat xx τ‖ ^ 2)
    (hx2 : Integrable fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat xx τ‖ ^ 2) {D Wx : ℝ}
    (hD : 2 * Real.pi * ((∫ τ : ℝ, |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2) +
      2 * (∫ τ : ℝ, τ ^ 2 * (lineCapHat (lineCapPsi μ) τ * star (lineCapHat xx τ)).re) +
      (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat xx τ‖ ^ 2)) ≤ D)
    (hWx : 2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat xx τ‖ ^ 2) ≤ Wx)
    (κ : ℂ) {W : ℝ → ℝ} (hW : LineCapProfile s W) (hA₀ : κ * W 0 = A₀)
    (hA₁ : -Complex.I * (κ * ((ε / η * deriv W 0 : ℝ) : ℂ)) = A₁)
    (hW1 : Integrable fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat W τ‖ ^ 2)
    (hW2 : Integrable fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat W τ‖ ^ 2) {N WW : ℝ}
    (hN : 2 * Real.pi * (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat W τ‖ ^ 2) ≤ N)
    (hWW : 2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat W τ‖ ^ 2) ≤ WW) :
    0 ≤ D + lineCapEc s * η ^ 2 * Wx ∧ 0 ≤ N + lineCapEc s * η ^ 2 * WW ∧
      ‖tr(Sₐ(q), χ ω, γ + ε * η) -
          (A₀ / 2 + ((1 + 2 * μ) / 4 : ℂ) * ((ε * η : ℝ) : ℂ) * (Complex.I * A₁))‖ ≤
        ‖κ‖ / 2 *
          Real.sqrt ((D + lineCapEc s * η ^ 2 * Wx) * (N + lineCapEc s * η ^ 2 * WW)) := by
  obtain ⟨hv, hmk⟩ := lineCap_lift_facts a hα hs q
  have hεη : ε * η ≠ 0 := mul_ne_zero (by rcases hε with h | h <;> rw [h] <;> norm_num) hη.ne'
  have hne : γ + 2 * (ε * η) ≠ γ := fun h ↦ hεη (by linarith)
  -- the data of the transform at `γ` and `γ'`
  have hd0 : tr(Sₐ(q), χ ω, γ) = A₀ := by
    rw [← lineCap_jet0 a hα hs χ x f hb j₀ h₀, hmk, hq, ite_eq_left ⟨h₀.1, h₀.2.1⟩, ite_eq_left h₀.2.2]
  have hd1 : tr'(Sₐ(q), χ ω, γ) = Complex.I * A₁ := by
    rw [lineCap_jet1 a hα hs χ x f hb j₁ h₁, hmk, hq, ite_eq_left ⟨h₁.1, h₁.2.1⟩,
      ite_eq_right (by rw [h₁.2.2]; exact one_ne_zero)]
  have hd0' : tr(Sₐ(q), χ ω, γ + 2 * (ε * η)) = 0 := by
    rw [← lineCap_jet0 a hα hs χ x f hb j₀' h₀', hmk, hq,
      ite_eq_right (fun h ↦ hne (h₀'.2.1.symm.trans h.2))]
  have hd1' : tr'(Sₐ(q), χ ω, γ + 2 * (ε * η)) = 0 := by
    rw [lineCap_jet1 a hα hs χ x f hb j₁' h₁', hmk, hq,
      ite_eq_right (fun h ↦ hne (h₁'.2.1.symm.trans h.2)), mul_zero]
  -- the residual vector, orthogonal to the lift
  obtain ⟨Z, X, hX, hadmX, hZ, hDD, hZn⟩ :=
    lineCap_Zvec hs3 hs5 (χ ω) μ hε hη hη1 hxx hP hx1 hx2 hD hWx
  have hX0 : (Θ₀).mkQ X = 0 := by
    refine lineMid_eq_of_coords x f hb.1 (fun l ↦ ?_)
    rw [map_zero, lineCap_profVec_coord a hα hs χ hχ x f hb hs3 hs5 hxx hε hη hadmX hX l]
    by_cases hω : l.val.1 = ω
    · rw [ite_eq_left hω]
      by_cases hγ : l.val.2.2.1 = γ
      · rw [ite_eq_left hγ]
        split_ifs <;> simp [hx0, hxd]
      · rw [ite_eq_right hγ, ite_eq_left (hgap l hω hγ)]
    · rw [ite_eq_right hω]
  have hXv : ⟪X, Sₐ(q)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal ((Submodule.Quotient.mk_eq_zero _).mp hX0) hv
  -- the competitor with the data of `q`
  obtain ⟨V, hV, hadmV, hNN, hVn⟩ :=
    lineCap_Vvec hs3 hs5 (χ ω) κ hW hε hη hη1 hW1 hW2 hN hWW
  have hVq : (Θ₀).mkQ V = q := by
    refine lineMid_eq_of_coords x f hb.1 (fun l ↦ ?_)
    rw [lineCap_profVec_coord a hα hs χ hχ x f hb hs3 hs5 hW hε hη hadmV hV l, hq]
    by_cases hω : l.val.1 = ω
    · rw [ite_eq_left hω]
      by_cases hγ : l.val.2.2.1 = γ
      · rw [ite_eq_left hγ, ite_eq_left (And.intro hω hγ)]
        split_ifs
        · exact hA₀
        · exact hA₁
      · rw [ite_eq_right hγ, ite_eq_left (hgap l hω hγ), ite_eq_right (fun h ↦ hγ h.2)]
    · rw [ite_eq_right hω, ite_eq_right (fun h ↦ hω h.1)]
  have hvV : ‖Sₐ(q)‖ ≤ ‖V‖ := lineFour_lift_norm_le _ q V hVq
  -- the pairing
  have hinner : tr(Sₐ(q), χ ω, γ + ε * η) -
      (A₀ / 2 + ((1 + 2 * μ) / 4 : ℂ) * ((ε * η : ℝ) : ℂ) * (Complex.I * A₁)) =
      ⟪Z, Sₐ(q)⟫_ℂ := by
    rw [hZ, hd0, hd1, hd0', hd1', hXv]
    ring
  refine ⟨hDD, hNN, ?_⟩
  rw [hinner]
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hK : 0 < (lineTwoScalar F : ℝ) * η ^ (s - 1) := mul_pos hc (Real.rpow_pos_of_pos hη _)
  have hπ := Real.pi_pos
  have hZV : ‖Z‖ * ‖V‖ ≤ ‖κ‖ / 2 *
      Real.sqrt ((D + lineCapEc s * η ^ 2 * Wx) * (N + lineCapEc s * η ^ 2 * WW)) := by
    have hprod := mul_le_mul hZn hVn (by positivity) (by positivity)
    have e1 : 2 * Real.pi * ‖Z‖ ^ 2 *
        (2 * Real.pi * ((lineTwoScalar F : ℝ) * η ^ (s - 1) * ‖V‖ ^ 2)) =
        (4 * Real.pi ^ 2 * ((lineTwoScalar F : ℝ) * η ^ (s - 1))) * (‖Z‖ * ‖V‖) ^ 2 := by ring
    have e2 : (lineTwoScalar F : ℝ) * Real.pi ^ 2 * η ^ (s - 1) *
        (D + lineCapEc s * η ^ 2 * Wx) * (‖κ‖ ^ 2 * (N + lineCapEc s * η ^ 2 * WW)) =
        (4 * Real.pi ^ 2 * ((lineTwoScalar F : ℝ) * η ^ (s - 1))) *
          (‖κ‖ / 2 * Real.sqrt ((D + lineCapEc s * η ^ 2 * Wx) *
            (N + lineCapEc s * η ^ 2 * WW))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hDD hNN)]
      ring
    rw [e1, e2] at hprod
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp
      (le_of_mul_le_mul_left hprod (by positivity))
  calc ‖⟪Z, Sₐ(q)⟫_ℂ‖ ≤ ‖Z‖ * ‖Sₐ(q)‖ := norm_inner_le_norm _ _
    _ ≤ ‖Z‖ * ‖V‖ := mul_le_mul_of_nonneg_left hvV (norm_nonneg _)
    _ ≤ _ := hZV

open Classical in
/-- The coordinates of `B₀ x_{j₀} + B₁ x_{j₁}`, for the jets `j₀`, `j₁` of orders zero and one of
type `ω` at `γ`: `B₀` and `B₁` there, zero elsewhere. -/
private theorem lineCap_coords_two (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f)) (hs5 : s ≤ 5)
    {ω : PontryaginDual C₁} {γ : ℝ} {j₀ j₁ : jets(χ)}
    (h₀ : j₀.val.1 = ω ∧ j₀.val.2.2.1 = γ ∧ j₀.val.2.2.2 = 0)
    (h₁ : j₁.val.1 = ω ∧ j₁.val.2.2.1 = γ ∧ j₁.val.2.2.2 = 1) (B₀ B₁ : ℂ) (l : jets(χ)) :
    f l (B₀ • x j₀ + B₁ • x j₁) = if l.val.1 = ω ∧ l.val.2.2.1 = γ then
      (if l.val.2.2.2 = 0 then B₀ else B₁) else 0 := by
  have hδ (i : jets(χ)) : f l (x i) = if l = i then 1 else 0 := by
    split_ifs with h
    · rw [h]; exact hb.1.1 i
    · exact hb.1.2.1 i l (Ne.symm h)
  have hjet (j : jets(χ)) (k : ℕ) (hj : j.val.1 = ω ∧ j.val.2.2.1 = γ ∧ j.val.2.2.2 = k) :
      l = j ↔ l.val.1 = ω ∧ l.val.2.2.1 = γ ∧ l.val.2.2.2 = k := by
    constructor
    · rintro rfl; exact hj
    · rintro ⟨h1, h2, h3⟩
      exact Subtype.ext (Prod.ext (h1.trans hj.1.symm) (Prod.ext
        ((lineSob_jetIndex_data χ l).1.trans (lineSob_jetIndex_data χ j).1.symm)
        (Prod.ext (h2.trans hj.2.1.symm) (h3.trans hj.2.2.symm))))
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hδ, hδ]
  by_cases hl : l.val.1 = ω ∧ l.val.2.2.1 = γ
  · rw [ite_eq_left hl]
    by_cases hk : l.val.2.2.2 = 0
    · rw [ite_eq_left hk, ite_eq_left ((hjet j₀ 0 h₀).mpr ⟨hl.1, hl.2, hk⟩),
        ite_eq_right (fun h ↦ by have := ((hjet j₁ 1 h₁).mp h).2.2; omega)]
      ring
    · have hk1 : l.val.2.2.2 = 1 := by
        have h := (lineSob_jetIndex_data χ l).2
        have h' : (l.val.2.2.2 : ℝ) < 2 := by linarith
        have : l.val.2.2.2 < 2 := by exact_mod_cast h'
        omega
      rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk ((hjet j₀ 0 h₀).mp h).2.2),
        ite_eq_left ((hjet j₁ 1 h₁).mpr ⟨hl.1, hl.2, hk1⟩)]
      ring
  · rw [ite_eq_right hl, ite_eq_right (fun h ↦ hl ⟨((hjet j₀ 0 h₀).mp h).1, ((hjet j₀ 0 h₀).mp h).2.1⟩),
      ite_eq_right (fun h ↦ hl ⟨((hjet j₁ 1 h₁).mp h).1, ((hjet j₁ 1 h₁).mp h).2.1⟩)]
    ring

/-- The transform at `t` of the lift is linear in the vector of the quotient. -/
private theorem lineCap_tr_lin (hs3 : 3 < s) (θ : PontryaginDual C𝔽) (t : ℝ) (B₀ B₁ : ℂ)
    (q₀ q₁ : Hs) :
    tr(Sₐ(B₀ • q₀ + B₁ • q₁), θ, t) = B₀ * tr(Sₐ(q₀), θ, t) + B₁ * tr(Sₐ(q₁), θ, t) := by
  obtain ⟨r, hr, -⟩ := lineCap_trVec hs3 θ t 0 (by norm_num)
  have htr (v : W(s)) : tr(v, θ, t) = ⟪r, v⟫_ℂ := by
    rw [hr v]
    simp only [pow_zero, one_mul]
  rw [htr, htr, htr, map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul, inner_add_right, inner_smul_right, inner_smul_right]

local notation "order(" χ ", " a ", " z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
    (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros(" χ ", " a ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-0) 0 ∧ 0 < order(χ, a, z)}
local notation "jetCount(" χ ", " z ")" =>
  spectralStripMultiplicity 0 s (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jet(" χ ", " z ", " m ")" =>
  (⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩ : jets(χ))

set_option maxHeartbeats 800000 in
/-- The reduction at the literal width zero: `LineCapDefectBound s` gives
`LineCapHermiteDefect`, with `c = min (L/2) (1/(1/2 + F))` and the `η₀` of the bound. -/
private theorem lineCap_defect_of_bound (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs)
    (hb : Bases(χ, x, f)) (hs3 : 3 < s) (hs5 : s ≤ 5) (hB : LineCapDefectBound s) :
    LineCapHermiteDefect a hα hs χ x := by
  obtain ⟨μ, xx, V, V₀, D, N, N₀, Wx, WV, WV₀, η₀, Lb, Fb, hxx, hV, hV₀, hx0, hxd, hV0, hVd,
    hV₀0, hV₀d, hP, hint, hD, hN, hN₀, hWx, hWV, hWV₀, hη₀, hη₀1, hLb, hFb, hLμ, hprod,
    hprod₀⟩ := hB
  obtain ⟨hx1, hx2⟩ := hint xx (by simp)
  obtain ⟨hV1, hV2⟩ := hint V (by simp)
  obtain ⟨hV₀1, hV₀2⟩ := hint V₀ (by simp)
  have hEc : 0 ≤ lineCapEc s := by
    unfold lineCapEc
    have : 0 < s := by linarith
    positivity
  have hπ := Real.pi_pos
  have hW0 (u : ℝ → ℝ) {Wu : ℝ}
      (h : 2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat u τ‖ ^ 2) ≤ Wu) : 0 ≤ Wu :=
    (mul_nonneg (by positivity) (integral_nonneg fun τ ↦ by positivity)).trans h
  have hWx0 := hW0 xx hWx
  have hWV0 := hW0 V hWV
  have hWV₀0 := hW0 V₀ hWV₀
  have hc : 0 < min (Lb / 2) (1 / (1 / 2 + Fb)) := lt_min (by linarith) (by positivity)
  unfold LineCapHermiteDefect
  refine ⟨min (Lb / 2) (1 / (1 / 2 + Fb)), η₀, hc, hη₀, ?_⟩
  intro z z' hsame hne h2 h2' hnear hclose m₀ m₁ hm₀ hm₁
  have hz0 : z.val.2.1 = 0 := by
    have h := mem_Icc.mp z.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hz0' : z'.val.2.1 = 0 := by
    have h := mem_Icc.mp z'.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hγne : z'.val.2.2 ≠ z.val.2.2 := fun h ↦
    hne (Subtype.ext (Prod.ext hsame (Prod.ext (hz0'.trans hz0.symm) h)))
  -- the jets of orders zero and one at `z'`
  have hceil : Nat.ceil ((s - 1) / 2) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩ <;> norm_num <;> linarith
  rw [hceil, Nat.cast_ofNat] at h2'
  have hcount' : 1 < jetCount(χ, z') := by
    rw [spectralStripMultiplicity_boundary le_rfl (Or.inr hz0')]
    refine (lt_spectralBoundaryMultiplicity _ _ _).mpr ⟨?_, by push_cast; linarith⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (lineTwo_order_ne_top (χ z'.val.1)
      (((a + z'.val.2.1 : ℝ) : ℂ) + (z'.val.2.2 : ℂ) * Complex.I))
    rw [← hn] at h2' ⊢
    rw [WithTop.untop₀_coe]
    have : (2 : ℤ) ≤ n := WithTop.coe_le_coe.mp h2'
    omega
  obtain ⟨n₀, hn₀⟩ : ∃ m : Fin (jetCount(χ, z')), m.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ m : Fin (jetCount(χ, z')), m.val = 1 := ⟨⟨1, hcount'⟩, rfl⟩
  -- the scale `η` and the direction `ε`
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ε * |z'.val.2.2 - z.val.2.2| = z'.val.2.2 - z.val.2.2 := by
    rcases lt_or_gt_of_ne hγne with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg (by linarith)]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos (by linarith)]; ring⟩
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = |z'.val.2.2 - z.val.2.2| / 2 := ⟨_, rfl⟩
  have hgap2 : |z'.val.2.2 - z.val.2.2| = 2 * η := by rw [hη_def]; ring
  have hη : 0 < η := by
    have := abs_pos.mpr (sub_ne_zero.mpr hγne)
    linarith
  have hηη₀ : η ≤ η₀ := by linarith
  have hη1 : η ≤ 1 := hηη₀.trans hη₀1
  have hγ' : z.val.2.2 + 2 * (ε * η) = z'.val.2.2 := by
    rw [hη_def]; linear_combination hεd
  have hm : (z.val.2.2 + z'.val.2.2) / 2 = z.val.2.2 + ε * η := by
    linear_combination (-1 / 2 : ℝ) * hγ'
  have hgap : ∀ l : jets(χ), l.val.1 = z.val.1 → l.val.2.2.1 ≠ z.val.2.2 →
      2 * η ≤ |l.val.2.2.1 - z.val.2.2| := by
    intro l hl1 hl2
    have h : |z'.val.2.2 - z.val.2.2| ≤ |l.val.2.2.1 - z.val.2.2| :=
      hnear ⟨(l.val.1, l.val.2.1, l.val.2.2.1),
        SpectralStripJetIndex.mem_strip_order_pos hα l⟩ hl1
        (fun h ↦ hl2 (congrArg (fun w : zeros(χ, a) ↦ w.val.2.2) h))
    linarith
  -- the bounds at `η`
  have hη2 : η ^ 2 ≤ η₀ ^ 2 := pow_le_pow_left₀ hη.le hηη₀ 2
  have hDle : D + lineCapEc s * η ^ 2 * Wx ≤ D + lineCapEc s * η₀ ^ 2 * Wx := by
    exact (add_le_add_iff_left _).mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2 hEc) hWx0)
  have hNle : N + lineCapEc s * η ^ 2 * WV ≤ N + lineCapEc s * η₀ ^ 2 * WV := by
    exact (add_le_add_iff_left _).mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2 hEc) hWV0)
  have hN₀le : N₀ + lineCapEc s * η ^ 2 * WV₀ ≤ N₀ + lineCapEc s * η₀ ^ 2 * WV₀ := by
    exact (add_le_add_iff_left _).mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2 hEc) hWV₀0)
  have hκn : ‖((ε * η : ℝ) : ℂ)‖ = η := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, lineCap_abs_eps hε, abs_of_pos hη, one_mul]
  -- the defect: `q = εη x_{j₀} + i x_{j₁}`, competitor `εη V`
  have hA₁ : -Complex.I * (((ε * η : ℝ) : ℂ) * ((ε / η * deriv V 0 : ℝ) : ℂ)) = Complex.I := by
    have e : ε * η * (ε / η * deriv V 0) = -1 := by
      rw [hVd]
      rcases hε with rfl | rfl <;> field_simp
    rw [← Complex.ofReal_mul, e]
    push_cast
    ring
  obtain ⟨hDD, hNN, hA⟩ := lineCap_core a hα hs χ hχ x f hb hs3 hs5 (ω := z.val.1)
    (γ := z.val.2.2) hε hη hη1 hgap (j₀ := jet(χ, z, m₀)) (j₁ := jet(χ, z, m₁))
    (j₀' := jet(χ, z', n₀)) (j₁' := jet(χ, z', n₁)) ⟨rfl, rfl, hm₀⟩ ⟨rfl, rfl, hm₁⟩
    ⟨hsame, hγ'.symm, hn₀⟩ ⟨hsame, hγ'.symm, hn₁⟩
    (((ε * η : ℝ) : ℂ) • x jet(χ, z, m₀) + Complex.I • x jet(χ, z, m₁))
    (fun l ↦ lineCap_coords_two a hα hs χ x f hb hs5 (ω := z.val.1) (γ := z.val.2.2)
      (j₀ := jet(χ, z, m₀)) (j₁ := jet(χ, z, m₁)) ⟨rfl, rfl, hm₀⟩ ⟨rfl, rfl, hm₁⟩ _ _ l)
    μ hxx hx0 hxd hP hx1 hx2 hD hWx ((ε * η : ℝ) : ℂ) hV
    (by rw [hV0, Complex.ofReal_one, mul_one]) hA₁ hV1 hV2 hN hWV
  rw [lineCap_tr_lin a hα hs hs3] at hA
  -- the bound on `F₀`: `q = x_{j₀}`, competitor `V₀`
  obtain ⟨-, hNN₀, hB'⟩ := lineCap_core a hα hs χ hχ x f hb hs3 hs5 (ω := z.val.1)
    (γ := z.val.2.2) hε hη hη1 hgap (j₀ := jet(χ, z, m₀)) (j₁ := jet(χ, z, m₁))
    (j₀' := jet(χ, z', n₀)) (j₁' := jet(χ, z', n₁)) ⟨rfl, rfl, hm₀⟩ ⟨rfl, rfl, hm₁⟩
    ⟨hsame, hγ'.symm, hn₀⟩ ⟨hsame, hγ'.symm, hn₁⟩
    ((1 : ℂ) • x jet(χ, z, m₀) + (0 : ℂ) • x jet(χ, z, m₁))
    (fun l ↦ lineCap_coords_two a hα hs χ x f hb hs5 (ω := z.val.1) (γ := z.val.2.2)
      (j₀ := jet(χ, z, m₀)) (j₁ := jet(χ, z, m₁)) ⟨rfl, rfl, hm₀⟩ ⟨rfl, rfl, hm₁⟩ _ _ l)
    μ hxx hx0 hxd hP hx1 hx2 hD hWx 1 hV₀
    (by rw [hV₀0, Complex.ofReal_one, mul_one]) (by rw [hV₀d]; simp) hV₀1 hV₀2 hN₀ hWV₀
  rw [lineCap_tr_lin a hα hs hs3, one_mul, zero_mul, add_zero, mul_zero, mul_zero, add_zero,
    norm_one] at hB'
  rw [hm, add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · -- `‖εη F₀(m) + i F₁(m)‖ ≥ L η`
    have hsq : Real.sqrt ((D + lineCapEc s * η ^ 2 * Wx) * (N + lineCapEc s * η ^ 2 * WV)) ≤
        1 / 2 - μ - 2 * Lb := by
      rw [← Real.sqrt_sq hLμ]
      exact Real.sqrt_le_sqrt ((mul_le_mul hDle hNle hNN (hDD.trans hDle)).trans hprod)
    obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ((ε * η : ℝ) : ℂ) *
        tr(Sₐ(x jet(χ, z, m₀)), χ z.val.1, z.val.2.2 + ε * η) +
      Complex.I * tr(Sₐ(x jet(χ, z, m₁)), χ z.val.1, z.val.2.2 + ε * η) := ⟨_, rfl⟩
    rw [← hT] at hA
    have hM : ((ε * η : ℝ) : ℂ) / 2 + ((1 + 2 * μ) / 4 : ℂ) * ((ε * η : ℝ) : ℂ) *
        (Complex.I * Complex.I) = ((ε * η * (1 / 4 - μ / 2) : ℝ) : ℂ) := by
      rw [Complex.I_mul_I]
      push_cast
      ring
    rw [hM] at hA
    have hMn : η * (1 / 4 - μ / 2) ≤ ‖((ε * η * (1 / 4 - μ / 2) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, lineCap_abs_eps hε,
        abs_of_pos hη, one_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
    have h1 := norm_sub_norm_le ((ε * η * (1 / 4 - μ / 2) : ℝ) : ℂ) T
    rw [norm_sub_rev] at h1
    have h3 : η / 2 * Real.sqrt ((D + lineCapEc s * η ^ 2 * Wx) * (N + lineCapEc s * η ^ 2 * WV))
        ≤ η / 2 * (1 / 2 - μ - 2 * Lb) := mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [hκn] at hA
    have hc2 := min_le_left (Lb / 2) (1 / (1 / 2 + Fb))
    rw [hgap2]
    have hTL : Lb * η ≤ ‖T‖ := by linarith
    calc min (Lb / 2) (1 / (1 / 2 + Fb)) * (2 * η) ≤ Lb / 2 * (2 * η) :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = Lb * η := by ring
      _ ≤ _ := by rw [hT] at hTL; exact hTL
  · -- `‖F₀(m)‖ ≤ 1/2 + F ≤ c⁻¹`
    have hsq : Real.sqrt ((D + lineCapEc s * η ^ 2 * Wx) * (N₀ + lineCapEc s * η ^ 2 * WV₀)) ≤
        2 * Fb := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * Fb)]
      exact Real.sqrt_le_sqrt ((mul_le_mul hDle hN₀le hNN₀ (hDD.trans hDle)).trans hprod₀)
    have h1 := norm_sub_norm_le (tr(Sₐ(x jet(χ, z, m₀)), χ z.val.1, z.val.2.2 + ε * η))
      (1 / 2 : ℂ)
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have hcinv : 1 / 2 + Fb ≤ (min (Lb / 2) (1 / (1 / 2 + Fb)))⁻¹ := by
      have h := inv_anti₀ hc (min_le_right (Lb / 2) (1 / (1 / 2 + Fb)))
      rwa [inv_div, div_one] at h
    have : ‖tr(Sₐ(x jet(χ, z, m₀)), χ z.val.1, z.val.2.2 + ε * η)‖ ≤ 1 / 2 + Fb := by
      linarith
    exact this.trans hcinv

end Reduction

/-! ## The reduction -/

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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero and `3 < s ≤ 5`,
#7406).
At width zero and `3 < s ≤ 5`, the bound `LineCapDefectBound s` on the one-dimensional model
gives B1, `LineCapHermiteDefect`, for every Markushevich basis realizing the strip jets, with
`c = min (L/2) (1/(1/2 + F))` and the `η₀` of the bound.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The model is
the rescaled midpoint identity, Cauchy-Schwarz against the residual `Y - λX`, and the
minimality of the lift against the walls competitor, as described in the module docstring and in
the scope note on #7406. -/
theorem lineCapHermiteDefect_of_defectBound (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (x : jets(χ) → H(a, hα, hs))
    (f : jets(χ) → StrongDual ℂ H(a, hα, hs)) (hb : Bases(χ, x, f)) (hline : α = 0)
    (hs3 : 3 < s) (hs5 : s ≤ 5) (hB : LineCapDefectBound s) :
    LineCapHermiteDefect a hα hs χ x := by
  subst hline
  exact lineCap_defect_of_bound a hα hs χ hχ x f hb hs3 hs5 hB

end Main

end RiemannMasullo
