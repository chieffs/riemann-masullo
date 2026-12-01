module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.SecondOrderPlancherel
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The angular inverse transform: affine changes of variable, derivatives with corners, and the
polarized Plancherel identity

For the angular inverse transform `angularInvFourier G τ = (2π)⁻¹ ∫ G ξ e^{-iξτ} dξ`:

* `angularInvFourier_comp_affine`: for `ε = ±1` and `η > 0`, the transform of
  `t ↦ g (ε (t - γ) / η)` at `τ` is `η e^{-iγτ}` times the transform of `g` at `ε η τ`.
* `integral_deriv_mul_cexp_neg_of_countable`, `angularInvFourier_deriv_of_countable`: the rule
  `U_{g'} = iτ U_g` for a continuous `g` vanishing outside `(A, B)` that is differentiable off a
  countable set, with derivative `g'` integrable on `[A, B]` and zero outside it (so `g` may have
  corners, as a piecewise polynomial of class `C⁰` does).
* `integral_re_angularInvFourier_mul_star`: the polarized Plancherel identity
  `∫ Re (U_g conj U_h) = (2π)⁻¹ ∫ Re (g conj h)` for `g, h ∈ L¹ ∩ L²`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set

namespace RiemannMasullo

/-- The angular inverse transform of an affine rescaling: for `ε = ±1` and `η > 0`,
`U_{g(ε(· - γ)/η)}(τ) = η e^{-iγτ} U_g(ε η τ)`. -/
theorem angularInvFourier_comp_affine (g : ℝ → ℂ) {ε η : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hη : 0 < η) (γ τ : ℝ) :
    angularInvFourier (fun t ↦ g (ε * (t - γ) / η)) τ =
      (η : ℂ) * Complex.exp (↑(-(γ * τ)) * Complex.I) * angularInvFourier g (ε * η * τ) := by
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  unfold angularInvFourier
  -- shift `t = u + γ`
  have h1 : ∫ t, g (ε * (t - γ) / η) * Complex.exp (↑(-(t * τ)) * Complex.I) =
      Complex.exp (↑(-(γ * τ)) * Complex.I) *
        ∫ u, g (ε / η * u) * Complex.exp (↑(-(u * τ)) * Complex.I) := by
    rw [← integral_const_mul,
      ← integral_add_right_eq_self (fun t ↦ g (ε * (t - γ) / η) *
        Complex.exp (↑(-(t * τ)) * Complex.I)) γ]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [add_sub_cancel_right]
    rw [show ε * u / η = ε / η * u by ring, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  -- rescale `u = ε η y`
  have h2 : ∫ u, g (ε / η * u) * Complex.exp (↑(-(u * τ)) * Complex.I) =
      (η : ℂ) * ∫ y, g y * Complex.exp (↑(-(y * (ε * η * τ))) * Complex.I) := by
    have h := Measure.integral_comp_mul_left
      (fun y ↦ g y * Complex.exp (↑(-(y * (ε * η * τ))) * Complex.I)) (ε / η)
    have hinv : |(ε / η)⁻¹| = η := by
      rw [inv_div, abs_div, abs_of_pos hη]
      rcases hε with h | h <;> rw [h] <;> norm_num
    rw [hinv, Complex.real_smul] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hx : ε / η * u * (ε * η * τ) = u * τ := by
      calc ε / η * u * (ε * η * τ) = (ε * ε) * (η / η) * (u * τ) := by ring
        _ = u * τ := by rw [hεε, div_self hη.ne']; ring
    dsimp only
    rw [hx]
  rw [h1, h2]
  ring

/-- Integration by parts against the character for a function with corners: if `g` is
continuous, vanishes outside `(A, B)`, and has derivative `g'` off a countable set, with `g'`
integrable on `[A, B]` and zero outside it, then `∫ g' e^{-iξτ} = iτ ∫ g e^{-iξτ}`. -/
theorem integral_deriv_mul_cexp_neg_of_countable {g g' : ℝ → ℂ} {A B : ℝ} (hAB : A ≤ B)
    (hc : Continuous g) (hz : ∀ t, t ∉ Ioo A B → g t = 0) (hz' : ∀ t, t ∉ Icc A B → g' t = 0)
    {S : Set ℝ} (hS : S.Countable) (hd : ∀ t ∈ Ioo A B \ S, HasDerivAt g (g' t) t)
    (hi : IntegrableOn g' (Icc A B)) (τ : ℝ) :
    ∫ ξ, g' ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) =
      ((τ : ℂ) * Complex.I) * ∫ ξ, g ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) := by
  set c : ℂ := -((τ : ℂ) * Complex.I) with hcdef
  set e : ℝ → ℂ := fun ξ ↦ Complex.exp (↑(-(ξ * τ)) * Complex.I) with he
  have he_eq (ξ : ℝ) : e ξ = Complex.exp (c * ξ) := by
    simp only [he, hcdef]
    congr 1
    push_cast
    ring
  have he_d (ξ : ℝ) : HasDerivAt e (c * e ξ) ξ := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul c).cexp
    simp only [Complex.ofRealCLM_apply] at h
    rw [show (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) = e from (funext he_eq).symm] at h
    convert h using 1
    rw [he_eq]
    push_cast
    ring
  have he_c : Continuous e := by
    simp only [he]
    fun_prop
  have he_n (ξ : ℝ) : ‖e ξ‖ = 1 := by
    simp only [he]
    exact Complex.norm_exp_ofReal_mul_I _
  -- the product `F = g e` has derivative `g' e + c g e` off `S`
  have hF : ∫ ξ in A..B, (g' ξ * e ξ + g ξ * (c * e ξ)) = g B * e B - g A * e A := by
    refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun ξ ↦ g ξ * e ξ) _ hAB hS
      (hc.mul he_c).continuousOn (fun ξ hξ ↦ (hd ξ hξ).mul (he_d ξ)) ?_
    refine IntervalIntegrable.add ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
      refine hi.mul_continuousOn_of_subset (by fun_prop) measurableSet_Icc isCompact_Icc
        subset_rfl
    · exact (hc.mul (continuous_const.mul he_c)).intervalIntegrable _ _
  have hgA : g A = 0 := hz A (fun h ↦ (lt_irrefl _ h.1))
  have hgB : g B = 0 := hz B (fun h ↦ (lt_irrefl _ h.2))
  rw [hgA, hgB, zero_mul, zero_mul, sub_zero] at hF
  have hsplit : ∫ ξ in A..B, (g' ξ * e ξ + g ξ * (c * e ξ)) =
      (∫ ξ in A..B, g' ξ * e ξ) + c * ∫ ξ in A..B, g ξ * e ξ := by
    rw [intervalIntegral.integral_add, ← intervalIntegral.integral_const_mul]
    · congr 1
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      ring
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
      exact hi.mul_continuousOn_of_subset (by fun_prop) measurableSet_Icc isCompact_Icc subset_rfl
    · exact (hc.mul (continuous_const.mul he_c)).intervalIntegrable _ _
  -- the integrals over `ℝ` are those over `[A, B]`
  have hwhole {f : ℝ → ℂ} (hf : ∀ ξ, ξ ∉ Icc A B → f ξ = 0) :
      ∫ ξ, f ξ = ∫ ξ in A..B, f ξ := by
    rw [intervalIntegral.integral_of_le hAB, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  have hz'' : ∀ ξ, ξ ∉ Icc A B → g ξ = 0 := fun ξ hξ ↦ hz ξ (fun h ↦ hξ (Ioo_subset_Icc_self h))
  have h1 : ∫ ξ, g' ξ * e ξ = ∫ ξ in A..B, g' ξ * e ξ :=
    hwhole fun ξ hξ ↦ by rw [hz' ξ hξ, zero_mul]
  have h2 : ∫ ξ, g ξ * e ξ = ∫ ξ in A..B, g ξ * e ξ :=
    hwhole fun ξ hξ ↦ by rw [hz'' ξ hξ, zero_mul]
  show ∫ ξ, g' ξ * e ξ = ((τ : ℂ) * Complex.I) * ∫ ξ, g ξ * e ξ
  rw [h1, h2]
  have h3 := hsplit.symm.trans hF
  rw [hcdef] at h3
  linear_combination h3

/-- `U_{g'} = iτ U_g` for a continuous `g` vanishing outside `(A, B)` that is differentiable off
a countable set (`integral_deriv_mul_cexp_neg_of_countable`). -/
theorem angularInvFourier_deriv_of_countable {g g' : ℝ → ℂ} {A B : ℝ} (hAB : A ≤ B)
    (hc : Continuous g) (hz : ∀ t, t ∉ Ioo A B → g t = 0) (hz' : ∀ t, t ∉ Icc A B → g' t = 0)
    {S : Set ℝ} (hS : S.Countable) (hd : ∀ t ∈ Ioo A B \ S, HasDerivAt g (g' t) t)
    (hi : IntegrableOn g' (Icc A B)) (τ : ℝ) :
    angularInvFourier g' τ = ((τ : ℂ) * Complex.I) * angularInvFourier g τ := by
  rw [angularInvFourier, angularInvFourier,
    integral_deriv_mul_cexp_neg_of_countable hAB hc hz hz' hS hd hi τ]
  ring

/-- The angular inverse transform is additive on integrable functions. -/
theorem angularInvFourier_add_of_integrable {g h : ℝ → ℂ} (hg : Integrable g) (hh : Integrable h)
    (τ : ℝ) : angularInvFourier (g + h) τ = angularInvFourier g τ + angularInvFourier h τ := by
  have hb (f : ℝ → ℂ) (hf : Integrable f) :
      Integrable fun ξ ↦ f ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) :=
    hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun ξ ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  unfold angularInvFourier
  rw [← mul_add, ← integral_add (hb g hg) (hb h hh)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- The angular inverse transform commutes with negation. -/
theorem angularInvFourier_neg (g : ℝ → ℂ) (τ : ℝ) :
    angularInvFourier (-g) τ = -angularInvFourier g τ := by
  unfold angularInvFourier
  rw [← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [Pi.neg_apply]
  ring

/-- The polarized Plancherel identity for the angular inverse transform: for `g, h ∈ L¹ ∩ L²`,
`∫ Re (U_g conj U_h) = (2π)⁻¹ ∫ Re (g conj h)`. -/
theorem integral_re_angularInvFourier_mul_star {g h : ℝ → ℂ} (hg₁ : Integrable g)
    (hg₂ : MemLp g 2) (hh₁ : Integrable h) (hh₂ : MemLp h 2) :
    ∫ τ, (angularInvFourier g τ * star (angularInvFourier h τ)).re =
      (2 * Real.pi)⁻¹ * ∫ ξ, (g ξ * star (h ξ)).re := by
  have hpol (a b : ℂ) : (a * star b).re = (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hp₁ := hg₁.add hh₁
  have hp₂ := hg₂.add hh₂
  have hm₁ := hg₁.sub hh₁
  have hm₂ := hg₂.sub hh₂
  have hUp (τ : ℝ) : angularInvFourier (g + h) τ = angularInvFourier g τ + angularInvFourier h τ :=
    angularInvFourier_add_of_integrable hg₁ hh₁ τ
  have hUm (τ : ℝ) :
      angularInvFourier (g - h) τ = angularInvFourier g τ - angularInvFourier h τ := by
    rw [sub_eq_add_neg, angularInvFourier_add_of_integrable hg₁ hh₁.neg, angularInvFourier_neg,
      ← sub_eq_add_neg]
  have ip := integrable_norm_angularInvFourier_sq hp₁ hp₂
  have im := integrable_norm_angularInvFourier_sq hm₁ hm₂
  have ep := integral_norm_angularInvFourier_sq hp₁ hp₂
  have em := integral_norm_angularInvFourier_sq hm₁ hm₂
  simp_rw [hUp] at ip ep
  simp_rw [hUm] at im em
  simp_rw [hpol]
  rw [integral_div, integral_sub ip im, ep, em, integral_div, integral_sub]
  · simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · exact hp₂.integrable_norm_pow two_ne_zero
  · exact hm₂.integrable_norm_pow two_ne_zero

end RiemannMasullo
