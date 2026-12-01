module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.Kernel
public import RiemannMasullo.ForMathlib.Analysis.Fourier.SecondOrderPlancherel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Riesz potential identity

For `0 < a < 1` and a real function `u` that is measurable, bounded and zero outside a bounded
interval, `riesz_identity` proves that `τ ↦ |τ|^{-a} |U τ|²` is integrable, where
`U = angularInvFourier u`, and

  `2π ∫ |τ|^{-a} |U τ|² dτ = c(a) ∫∫ u(x) u(y) |x - y|^{a-1} dx dy`,  `c(a) = 1/(2Γ(a) cos(πa/2))`.

The proof writes `|τ|^{-a} = Γ(a/2)⁻¹ ∫₀^∞ r^{a/2-1} e^{-rτ²} dr`, uses the Gaussian Plancherel
identity `∫ e^{-rτ²} |U|² = (2π)⁻² ∫∫ u(x) u(y) q_r(x - y)` with the heat kernel `q_r`,
exchanges the integrals, and evaluates `∫₀^∞ r^{a/2-1} q_r(x) dr = √π Γ((1-a)/2) 2^{1-a} |x|^{a-1}`.
Γ duplication and reflection identify the constant.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace RiemannMasullo
namespace HomSob

/-! ## Gamma integrals -/

/-- Subordination: `|τ|^{-a} = Γ(a/2)⁻¹ ∫₀^∞ r^{a/2-1} e^{-τ² r} dr` for `τ ≠ 0`, `a > 0`. -/
theorem abs_rpow_neg_eq_integral {a τ : ℝ} (ha : 0 < a) (hτ : τ ≠ 0) :
    |τ| ^ (-a) = (Real.Gamma (a / 2))⁻¹ *
      ∫ r in Ioi (0 : ℝ), r ^ (a / 2 - 1) * Real.exp (-(τ ^ 2 * r)) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)]
  have hΓ := (Real.Gamma_pos_of_pos (by linarith : 0 < a / 2)).ne'
  have hτ' : 0 < |τ| := abs_pos.mpr hτ
  rw [← sq_abs, one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hτ'.le, Real.rpow_neg hτ'.le]
  field_simp
  norm_num

/-- `r ↦ r^{a/2-1} e^{-τ² r}` is integrable on `(0, ∞)` for `τ ≠ 0`, `a > 0`. -/
theorem integrableOn_rpow_mul_exp_sq {a τ : ℝ} (ha : 0 < a) (hτ : τ ≠ 0) :
    IntegrableOn (fun r : ℝ ↦ r ^ (a / 2 - 1) * Real.exp (-(τ ^ 2 * r))) (Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul (by linarith) (by positivity)

/-- The heat-kernel mixture `r ↦ r^{a/2-1} q_r(x)`, written with the substitution `r = 1/t`. -/
private theorem rpow_mul_heatKernel_eq {a x t : ℝ} (ht : 0 < t) :
    (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • ((t ^ (-1 : ℝ)) ^ (a / 2 - 1) * heatKernel (t ^ (-1 : ℝ)) x)
      = Real.sqrt Real.pi * (t ^ ((1 - a) / 2 - 1) * Real.exp (-(x ^ 2 / 4 * t))) := by
  have hpi := Real.pi_pos
  rw [smul_eq_mul, heatKernel, Real.rpow_neg_one, abs_neg, abs_one, one_mul, Real.inv_rpow ht.le,
    div_inv_eq_mul, Real.sqrt_mul hpi.le, Real.sqrt_eq_rpow t]
  have he : -x ^ 2 / (4 * t⁻¹) = -(x ^ 2 / 4 * t) := by field_simp
  have key : t ^ ((-1 : ℝ) - 1) * (t ^ (a / 2 - 1))⁻¹ * t ^ (1 / 2 : ℝ) =
      t ^ ((1 - a) / 2 - 1) := by
    rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
    ring_nf
  rw [he, ← key]
  ring

/-- `r ↦ r^{a/2-1} q_r(x)` is integrable on `(0, ∞)` for `x ≠ 0`, `a < 1`. -/
theorem integrableOn_rpow_mul_heatKernel {a x : ℝ} (ha : a < 1) (hx : x ≠ 0) :
    IntegrableOn (fun r : ℝ ↦ r ^ (a / 2 - 1) * heatKernel r x) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff _ (by norm_num : (-1 : ℝ) ≠ 0)]
  refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul (s := (1 - a) / 2 - 1)
    (b := x ^ 2 / 4) (by linarith) (by positivity)).const_mul (Real.sqrt Real.pi))
    (fun t ht ↦ (rpow_mul_heatKernel_eq ht).symm) measurableSet_Ioi

/-- `∫₀^∞ r^{a/2-1} q_r(x) dr = √π Γ((1-a)/2) 2^{1-a} |x|^{a-1}` for `x ≠ 0`, `a < 1`. -/
theorem integral_rpow_mul_heatKernel {a x : ℝ} (ha : a < 1) (hx : x ≠ 0) :
    ∫ r in Ioi (0 : ℝ), r ^ (a / 2 - 1) * heatKernel r x =
      Real.sqrt Real.pi * Real.Gamma ((1 - a) / 2) * 2 ^ (1 - a) * |x| ^ (a - 1) := by
  rw [← integral_comp_rpow_Ioi _ (by norm_num : (-1 : ℝ) ≠ 0)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ rpow_mul_heatKernel_eq ht),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)]
  have hx' : 0 < |x| := abs_pos.mpr hx
  rw [← sq_abs, one_div, inv_div, Real.div_rpow (by norm_num) (by positivity),
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul hx'.le]
  rw [show (2 : ℝ) * ((1 - a) / 2) = 1 - a by ring, show ((2 : ℕ) : ℝ) * ((1 - a) / 2) = 1 - a by
    push_cast; ring, show a - 1 = -(1 - a) by ring, Real.rpow_neg hx'.le]
  ring

/-- The constant of the Riesz identity: `Γ((1-a)/2) √π 2^{1-a} / (2π Γ(a/2)) = c(a)`. -/
theorem riesz_const {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    2 * Real.pi * ((Real.Gamma (a / 2))⁻¹ * (((2 * Real.pi) ^ 2)⁻¹ *
      (Real.sqrt Real.pi * Real.Gamma ((1 - a) / 2) * 2 ^ (1 - a)))) = cb a := by
  have hdup := Real.Gamma_mul_Gamma_add_half (a / 2)
  have hrefl := Real.Gamma_mul_Gamma_one_sub ((1 - a) / 2)
  rw [show 1 - (1 - a) / 2 = a / 2 + 1 / 2 by ring, show Real.pi * ((1 - a) / 2) =
    Real.pi / 2 - Real.pi * a / 2 by ring, Real.sin_pi_div_two_sub] at hrefl
  rw [show 2 * (a / 2) = a by ring] at hdup
  have hcos : 0 < Real.cos (Real.pi * a / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have hΓ1 := Real.Gamma_pos_of_pos (by linarith : 0 < a / 2)
  have hΓ2 := Real.Gamma_pos_of_pos (by linarith : 0 < a / 2 + 1 / 2)
  have hΓ3 := Real.Gamma_pos_of_pos ha0
  have hpi := Real.pi_pos
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hsq0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have h2 : (0 : ℝ) < 2 ^ (1 - a) := by positivity
  rw [eq_div_iff hcos.ne'] at hrefl
  have hG : Real.Gamma ((1 - a) / 2) = Real.pi /
      (Real.cos (Real.pi * a / 2) * Real.Gamma (a / 2 + 1 / 2)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hrefl
  have hg2 : Real.Gamma (a / 2 + 1 / 2) = Real.Gamma a * 2 ^ (1 - a) * Real.sqrt Real.pi /
      Real.Gamma (a / 2) := by
    rw [eq_div_iff hΓ1.ne']
    linear_combination hdup
  rw [hG, hg2, cb]
  field_simp

/-! ## The Gaussian Plancherel identity

Copied from the private lemmas `angInv_norm_sq_eq_integral`,
`integrable_mul_conj_mul_heatKernel` and `integral_gaussian_mul_angInv` of
`RiemannMasullo/ForMathlib/Analysis/Fourier/BesselEnergy.lean`, stated for `angularInvFourier`. -/

section Gaussian

variable {G : ℝ → ℂ}

/-- Copied from `BesselEnergy.lean` (`angInv_norm_sq_eq_integral`). -/
private theorem angInv_norm_sq_eq_integral (τ : ℝ) :
    ((‖angularInvFourier G τ‖ ^ 2 : ℝ) : ℂ) = ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
      ∫ p : ℝ × ℝ, G p.1 * conj (G p.2) *
        Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I) ∂(volume.prod volume) := by
  have hz : ((‖angularInvFourier G τ‖ ^ 2 : ℝ) : ℂ) =
      angularInvFourier G τ * conj (angularInvFourier G τ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hz, angularInvFourier, map_mul, ← integral_conj]
  have hc : conj ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by
    rw [map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]
  rw [hc, mul_mul_mul_comm, ← integral_prod_mul, ← inv_pow, sq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [map_mul]
  rw [← Complex.exp_conj]
  have hE : Complex.exp (↑(-(p.1 * τ)) * Complex.I) *
      Complex.exp (conj (↑(-(p.2 * τ)) * Complex.I)) =
      Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I) := by
    rw [← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  calc G p.1 * Complex.exp (↑(-(p.1 * τ)) * Complex.I) *
        (conj (G p.2) * Complex.exp (conj (↑(-(p.2 * τ)) * Complex.I)))
      = G p.1 * conj (G p.2) * (Complex.exp (↑(-(p.1 * τ)) * Complex.I) *
        Complex.exp (conj (↑(-(p.2 * τ)) * Complex.I))) := by ring
    _ = _ := by rw [hE]

/-- Copied from `BesselEnergy.lean` (`integrable_mul_conj_mul_heatKernel`). -/
private theorem integrable_mul_conj_mul_heatKernel (hG₁ : Integrable G) (hGm : Measurable G)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ ↦ G p.1 * conj (G p.2) * (heatKernel r (p.1 - p.2) : ℂ))
      (volume.prod volume) := by
  have hq : Measurable fun p : ℝ × ℝ ↦ heatKernel r (p.1 - p.2) :=
    measurable_heatKernel.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))
  refine ((hG₁.norm.mul_prod hG₁.norm).const_mul (Real.sqrt (Real.pi / r))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (heatKernel_nonneg _ _)]
  calc ‖G p.1‖ * ‖G p.2‖ * heatKernel r (p.1 - p.2)
      ≤ ‖G p.1‖ * ‖G p.2‖ * Real.sqrt (Real.pi / r) :=
        mul_le_mul_of_nonneg_left (heatKernel_le hr _) (by positivity)
    _ = _ := by ring

/-- The Gaussian-weighted Plancherel identity
`∫ e^{-rτ²} |U τ|² = (2π)⁻² ∫∫ Re (G t conj (G u)) q_r(t - u)`.
Copied from `BesselEnergy.lean` (`integral_gaussian_mul_angInv`). -/
theorem integral_gaussian_mul_angularInvFourier (hG₁ : Integrable G) (hGm : Measurable G)
    {r : ℝ} (hr : 0 < r) :
    ∫ τ, Real.exp (-r * τ ^ 2) * ‖angularInvFourier G τ‖ ^ 2 =
      ((2 * Real.pi) ^ 2)⁻¹ * ∫ p : ℝ × ℝ, (G p.1 * conj (G p.2)).re * heatKernel r (p.1 - p.2)
        ∂(volume.prod volume) := by
  set F : ℝ → ℝ × ℝ → ℂ := fun τ p ↦ (Real.exp (-r * τ ^ 2) : ℂ) *
    (G p.1 * conj (G p.2) * Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I)) with hF
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.prod volume)) := by
    refine ((integrable_exp_neg_mul_sq hr).mul_prod (hG₁.norm.mul_prod hG₁.norm)).mono'
      (Measurable.aestronglyMeasurable (by simp only [hF]; fun_prop)) (ae_of_all _ fun z ↦ ?_)
    simp only [hF, Function.uncurry]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
  have hcplx : ∫ τ, ((Real.exp (-r * τ ^ 2) * ‖angularInvFourier G τ‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ p : ℝ × ℝ, G p.1 * conj (G p.2) *
        (heatKernel r (p.1 - p.2) : ℂ) ∂(volume.prod volume) := by
    have h1 : ∀ τ : ℝ, ((Real.exp (-r * τ ^ 2) * ‖angularInvFourier G τ‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ p : ℝ × ℝ, F τ p ∂(volume.prod volume) := by
      intro τ
      rw [Complex.ofReal_mul, angInv_norm_sq_eq_integral, mul_left_comm, ← integral_const_mul]
    simp_rw [h1]
    rw [integral_const_mul, integral_integral_swap hint]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [hF]
    have : ∀ τ : ℝ, (Real.exp (-r * τ ^ 2) : ℂ) *
        (G p.1 * conj (G p.2) * Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I)) =
        G p.1 * conj (G p.2) * ((Real.exp (-r * τ ^ 2) : ℂ) *
          Complex.exp (↑(-((p.1 - p.2) * τ)) * Complex.I)) := fun τ ↦ by ring
    simp_rw [this]
    rw [integral_const_mul, integral_gaussian_mul_cexp_neg hr]
  have hre := congrArg Complex.re hcplx
  rw [integral_complex_ofReal, Complex.ofReal_re] at hre
  rw [hre, show ((2 * Real.pi : ℂ) ^ 2)⁻¹ = (((2 * Real.pi) ^ 2)⁻¹ : ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  congr 1
  have h2 := integral_re (integrable_mul_conj_mul_heatKernel hG₁ hGm hr)
  simp only [RCLike.re_to_complex, Complex.re_mul_ofReal] at h2
  exact h2.symm

end Gaussian

/-! ## The Riesz identity -/

section Riesz

variable {u : ℝ → ℝ}

/-- A bounded measurable function vanishing outside `[-R, R]` is integrable. -/
theorem integrable_of_bound_support (hu : Measurable u) {B R : ℝ} (hB : ∀ x, |u x| ≤ B)
    (hR : ∀ x, R < |x| → u x = 0) : Integrable u := by
  have hi : Integrable ((Icc (-R) R).indicator fun _ ↦ B) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp) (by simp)
  refine hi.mono' hu.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : |x| ≤ R
  · rw [indicator_of_mem (abs_le.mp hx), Real.norm_eq_abs]
    exact hB x
  · rw [hR x (not_le.mp hx)]
    simp only [norm_zero]
    exact indicator_nonneg (fun _ _ ↦ (abs_nonneg _).trans (hB 0)) x

/-- The diagonal of `ℝ × ℝ` is null. -/
theorem ae_ne_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ p.2 := by
  refine (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × ℝ ↦ q.1 ≠ q.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 (ae_of_all _ fun x ↦ ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
  exact fun h ↦ hy h.symm

/-- **The Riesz identity.** For `0 < a < 1` and `u` measurable, bounded and zero outside
`[-R, R]`, `τ ↦ |τ|^{-a} |U τ|²` is integrable (`U = angularInvFourier u`) and
`2π ∫ |τ|^{-a} |U τ|² = c(a) ∫∫ u(x) u(y) |x - y|^{a-1}`. -/
theorem riesz_identity (hu : Measurable u) {B R : ℝ} (hR0 : 0 ≤ R) (hB : ∀ x, |u x| ≤ B)
    (hR : ∀ x, R < |x| → u x = 0) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Integrable (fun τ : ℝ ↦ |τ| ^ (-a) * ‖angularInvFourier (fun t ↦ (u t : ℂ)) τ‖ ^ 2) ∧
      2 * Real.pi * ∫ τ, |τ| ^ (-a) * ‖angularInvFourier (fun t ↦ (u t : ℂ)) τ‖ ^ 2 =
        cb a * ∫ p : ℝ × ℝ, u p.1 * u p.2 * |p.1 - p.2| ^ (a - 1) ∂(volume.prod volume) := by
  set G : ℝ → ℂ := fun t ↦ (u t : ℂ) with hGdef
  set U := angularInvFourier G with hUdef
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hGm : Measurable G := Complex.measurable_ofReal.comp hu
  have hu1 : Integrable u := integrable_of_bound_support hu hB hR
  have hG1 : Integrable G := hu1.ofReal
  have hG2 : MemLp G 2 := by
    rw [memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable]
    refine (hu1.norm.const_mul B).mono' (hGm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hGdef, Complex.norm_real, Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
  have hUm : Measurable U := measurable_angularInvFourier hGm
  have hUsq : Integrable fun τ ↦ ‖U τ‖ ^ 2 := integrable_norm_angularInvFourier_sq hG1 hG2
  have hgauss : ∀ r : ℝ, 0 < r → ∫ τ, Real.exp (-r * τ ^ 2) * ‖U τ‖ ^ 2 =
      ((2 * Real.pi) ^ 2)⁻¹ * ∫ p : ℝ × ℝ, u p.1 * u p.2 * heatKernel r (p.1 - p.2)
        ∂(volume.prod volume) := by
    intro r hr
    rw [integral_gaussian_mul_angularInvFourier hG1 hGm hr]
    congr 2
    funext p
    simp [hGdef, Complex.conj_ofReal]
  set C0 : ℝ := Real.sqrt Real.pi * Real.Gamma ((1 - a) / 2) * 2 ^ (1 - a) with hC0
  set D : ℝ := ∫ p : ℝ × ℝ, u p.1 * u p.2 * |p.1 - p.2| ^ (a - 1) ∂(volume.prod volume) with hD
  set Γa : ℝ := Real.Gamma (a / 2) with hΓa
  have hΓpos : 0 < Γa := Real.Gamma_pos_of_pos (by linarith)
  -- the triple integrand
  set Kf : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ q.1 ^ (a / 2 - 1) *
    (u q.2.1 * u q.2.2 * heatKernel q.1 (q.2.1 - q.2.2)) with hKf
  have hKm : Measurable Kf := by
    have h1 : Measurable fun q : ℝ × (ℝ × ℝ) ↦ heatKernel q.1 (q.2.1 - q.2.2) :=
      measurable_heatKernel.comp (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))
    exact (measurable_fst.pow_const _).mul (((hu.comp (measurable_fst.comp measurable_snd)).mul
      (hu.comp (measurable_snd.comp measurable_snd))).mul h1)
  have hslice : ∀ p : ℝ × ℝ, p.1 ≠ p.2 →
      Integrable (fun r ↦ Kf (r, p)) (volume.restrict (Ioi 0)) ∧
      ∫ r in Ioi (0 : ℝ), Kf (r, p) = u p.1 * u p.2 * C0 * |p.1 - p.2| ^ (a - 1) ∧
      ∫ r in Ioi (0 : ℝ), ‖Kf (r, p)‖ = |u p.1 * u p.2| * C0 * |p.1 - p.2| ^ (a - 1) := by
    intro p hp
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
    have hI := integrableOn_rpow_mul_heatKernel ha1 hne
    have hE := integral_rpow_mul_heatKernel ha1 hne
    have hform : ∀ c : ℝ, ∀ r : ℝ, r ^ (a / 2 - 1) * (c * heatKernel r (p.1 - p.2)) =
        c * (r ^ (a / 2 - 1) * heatKernel r (p.1 - p.2)) := fun c r ↦ by ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [hKf, hform]
      exact hI.const_mul _
    · simp only [hKf, hform]
      rw [integral_const_mul, hE, hC0]
      ring
    · have : ∀ r ∈ Ioi (0 : ℝ), ‖Kf (r, p)‖ =
          |u p.1 * u p.2| * (r ^ (a / 2 - 1) * heatKernel r (p.1 - p.2)) := by
        intro r hr
        simp only [hKf, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg (Real.rpow_nonneg (le_of_lt hr) _),
          abs_of_nonneg (heatKernel_nonneg _ _)]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul, hE, hC0]
      ring
  have hD_int := integrable_prod_mul_rpow hu hR0 hB hR ha0
  have habs_int : Integrable (fun p : ℝ × ℝ ↦ |u p.1 * u p.2| * C0 * |p.1 - p.2| ^ (a - 1))
      (volume.prod volume) := by
    have h := integrable_prod_mul_rpow (u := fun x ↦ |u x|) hu.norm hR0
      (fun x ↦ by rw [abs_abs]; exact hB x) (fun x hx ↦ by rw [hR x hx, abs_zero]) ha0
    refine (h.mul_const C0).congr (ae_of_all _ fun p ↦ ?_)
    simp only [abs_mul]
    ring
  have hKint : Integrable Kf ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := by
    rw [integrable_prod_iff' hKm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_ne_prod] with p hp
      exact (hslice p hp).1
    · refine habs_int.congr ?_
      filter_upwards [ae_ne_prod] with p hp
      exact (hslice p hp).2.2.symm
  -- the `r`-integral of the `p`-integral
  set ψ : ℝ → ℝ := fun r ↦ ∫ p : ℝ × ℝ, Kf (r, p) ∂(volume.prod volume) with hψ
  have hψint : IntegrableOn ψ (Ioi 0) := hKint.integral_prod_left
  have hψC : ∫ r in Ioi (0 : ℝ), ψ r = C0 * D := by
    have hK' : Integrable (Function.uncurry fun r (p : ℝ × ℝ) ↦ Kf (r, p))
        ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := hKint
    rw [hψ, integral_integral_swap hK', hD, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_prod] with p hp
    rw [(hslice p hp).2.1]
    ring
  have hψeq : ∀ r : ℝ, 0 < r → ψ r =
      r ^ (a / 2 - 1) * ((2 * Real.pi) ^ 2 * ∫ τ, Real.exp (-r * τ ^ 2) * ‖U τ‖ ^ 2) := by
    intro r hr
    rw [hgauss r hr, hψ]
    simp only [hKf]
    rw [integral_const_mul]
    have : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp
  have hψ0 : ∀ r : ℝ, 0 < r → 0 ≤ ψ r := by
    intro r hr
    rw [hψeq r hr]
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (mul_nonneg (by positivity)
      (integral_nonneg fun τ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  -- the lintegral computation
  set c : ℝ := Γa⁻¹ * ((2 * Real.pi) ^ 2)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set f : ℝ → ℝ := fun τ ↦ |τ| ^ (-a) * ‖U τ‖ ^ 2 with hf
  have hf0 : ∀ τ, 0 ≤ f τ := fun τ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hfm : Measurable f :=
    (measurable_norm.pow_const (-a)).mul (hUm.norm.pow_const 2)
  set g : ℝ → ℝ → ℝ≥0∞ := fun τ r ↦
    ENNReal.ofReal (Γa⁻¹ * (r ^ (a / 2 - 1) * Real.exp (-(τ ^ 2 * r))) * ‖U τ‖ ^ 2) with hg
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.ennreal_ofReal ?_
    exact (measurable_const.mul ((measurable_snd.pow_const _).mul
      (((measurable_fst.pow_const 2).mul measurable_snd).neg.exp))).mul
      ((hUm.comp measurable_fst).norm.pow_const 2)
  have hA : ∀ᵐ τ : ℝ, ENNReal.ofReal (f τ) = ∫⁻ r in Ioi (0 : ℝ), g τ r := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with τ hτ
    have hτ' : τ ≠ 0 := hτ
    rw [hf]
    simp only
    rw [abs_rpow_neg_eq_integral ha0 hτ', ← integral_const_mul, ← integral_mul_const,
      ofReal_integral_eq_lintegral_ofReal]
    · exact ((integrableOn_rpow_mul_exp_sq ha0 hτ').const_mul _).mul_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hΓpos.le) (mul_nonneg
        (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)) (sq_nonneg _)
  have hC : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ τ, g τ r = ENNReal.ofReal (c * ψ r) := by
    intro r hr
    have hr' : 0 < r := hr
    have hint : Integrable fun τ ↦
        Γa⁻¹ * (r ^ (a / 2 - 1) * Real.exp (-(τ ^ 2 * r))) * ‖U τ‖ ^ 2 := by
      refine (hUsq.const_mul (Γa⁻¹ * r ^ (a / 2 - 1))).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun τ ↦ ?_)
      have he : Real.exp (-(τ ^ 2 * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_nonneg (sq_nonneg τ) hr'.le; linarith)
      have h1 : 0 ≤ Γa⁻¹ * r ^ (a / 2 - 1) :=
        mul_nonneg (inv_nonneg.mpr hΓpos.le) (Real.rpow_nonneg hr'.le _)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hΓpos.le) (mul_nonneg
        (Real.rpow_nonneg hr'.le _) (Real.exp_pos _).le)) (sq_nonneg _))]
      calc Γa⁻¹ * (r ^ (a / 2 - 1) * Real.exp (-(τ ^ 2 * r))) * ‖U τ‖ ^ 2
          = (Γa⁻¹ * r ^ (a / 2 - 1)) * (Real.exp (-(τ ^ 2 * r)) * ‖U τ‖ ^ 2) := by ring
        _ ≤ (Γa⁻¹ * r ^ (a / 2 - 1)) * (1 * ‖U τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg _)) h1
        _ = _ := by ring
    simp only [hg]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun τ ↦ mul_nonneg (mul_nonneg
      (inv_nonneg.mpr hΓpos.le) (mul_nonneg (Real.rpow_nonneg hr'.le _) (Real.exp_pos _).le))
      (sq_nonneg _))]
    congr 1
    rw [hψeq r hr', hc]
    have : ∀ τ : ℝ, Γa⁻¹ * (r ^ (a / 2 - 1) * Real.exp (-(τ ^ 2 * r))) * ‖U τ‖ ^ 2 =
        (Γa⁻¹ * r ^ (a / 2 - 1)) * (Real.exp (-r * τ ^ 2) * ‖U τ‖ ^ 2) := fun τ ↦ by
      ring_nf
    simp_rw [this]
    rw [integral_const_mul]
    have : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp
  have hlin : ∫⁻ τ, ENNReal.ofReal (f τ) = ENNReal.ofReal (c * (C0 * D)) := by
    rw [lintegral_congr_ae hA, lintegral_lintegral_swap hgm.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioi hC, ← hψC, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hψint.const_mul c)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg hc0 (hψ0 r hr)
  have hV0 : 0 ≤ c * (C0 * D) := by
    rw [← hψC]
    exact mul_nonneg hc0 (setIntegral_nonneg measurableSet_Ioi fun r hr ↦ hψ0 r hr)
  have hfint : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have : (fun τ ↦ ‖f τ‖ₑ) = fun τ ↦ ENNReal.ofReal (f τ) := by
      funext τ
      rw [Real.eNorm_eq_ofReal (hf0 τ)]
    rw [this, hlin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfint, ?_⟩
  have hfI : ∫ τ, f τ = c * (C0 * D) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm.aestronglyMeasurable, hlin,
      ENNReal.toReal_ofReal hV0]
  change 2 * Real.pi * ∫ τ, f τ = cb a * D
  rw [hfI, ← riesz_const ha0 ha1, hc, hC0, hΓa]
  ring

end Riesz

end HomSob
end RiemannMasullo
