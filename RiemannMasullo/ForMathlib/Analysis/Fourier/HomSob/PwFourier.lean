module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.PwLayer
public import RiemannMasullo.ForMathlib.Analysis.Fourier.AngularAffine

/-!
# Transforms of piecewise polynomials: derivatives and Plancherel

For piece lists with rational data (`HomSob.PwLayer`), with `Û_ps = angularInvFourier (pwFunC ps)`:

* `angularInvFourier_pwFunC_of_hasDerivAt`: if `pwFun ps` is continuous, its pieces lie in
  `[A, B]`, and `pwFun qs` is its derivative off the knots, then `Û_qs(τ) = iτ Û_ps(τ)`.
* `integral_norm_angularInvFourier_pwFunC_sq`: `2π ∫ |Û_ps|² = innerQ ps ps`.
* `integral_re_angularInvFourier_pwFunC_mul_star`: `2π ∫ Re(Û_ps conj Û_qs) = innerQ ps qs`.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace RiemannMasullo
namespace HomSob

/-- The pieces of `derivPieces ps` lie where those of `ps` lie. -/
theorem insideB_derivPieces {ps : List Piece} {A B : ℚ} (h : insideB ps A B = true) :
    insideB (derivPieces ps) A B = true := by
  simpa [insideB, derivPieces] using h

/-- The transform of a derivative: if `pwFun ps` is continuous with pieces in `[A, B]`, and
`pwFun qs` (pieces in `[A, B]`) is its derivative off the knots of `ps`, then
`Û_qs(τ) = iτ Û_ps(τ)`. -/
theorem angularInvFourier_pwFunC_of_hasDerivAt {ps qs : List Piece} {A B : ℚ} (hAB : A ≤ B)
    (h0 : smoothB ps 0 = true) (hps : insideB ps A B = true) (hqs : insideB qs A B = true)
    (hd : ∀ t ∉ (knots ps).toFinset, HasDerivAt (pwFun ps) (pwFun qs t) t) (τ : ℝ) :
    angularInvFourier (pwFunC qs) τ = ((τ : ℂ) * Complex.I) * angularInvFourier (pwFunC ps) τ :=
  angularInvFourier_deriv_of_countable (A := (A : ℝ)) (B := (B : ℝ)) (by exact_mod_cast hAB)
    (continuous_pwFunC h0) (fun _ ht ↦ pwFunC_eq_zero_of_not_mem_Ioo (insideB_spec hps) h0 ht)
    (fun _ ht ↦ pwFunC_eq_zero_of_not_mem_Icc (insideB_spec hqs) ht)
    (S := ((knots ps).toFinset : Set ℝ)) (Finset.countable_toSet _)
    (fun t ht ↦ (hd t ht.2).ofReal_comp) (integrable_pwFunC qs).integrableOn τ

/-- The transform of the derivative pieces: `Û_{ps'}(τ) = iτ Û_ps(τ)` for continuous `pwFun ps`
with pieces in `[A, B]`. -/
theorem angularInvFourier_pwFunC_derivPieces {ps : List Piece} {A B : ℚ} (hAB : A ≤ B)
    (h0 : smoothB ps 0 = true) (hps : insideB ps A B = true) (τ : ℝ) :
    angularInvFourier (pwFunC (derivPieces ps)) τ =
      ((τ : ℂ) * Complex.I) * angularInvFourier (pwFunC ps) τ :=
  angularInvFourier_pwFunC_of_hasDerivAt hAB h0 hps (insideB_derivPieces hps)
    (fun _ ht ↦ hasDerivAt_pwFun_of_not_mem_knots ht) τ

/-- `|Û_ps|²` is integrable. -/
theorem integrable_norm_angularInvFourier_pwFunC_sq (ps : List Piece) :
    Integrable fun τ ↦ ‖angularInvFourier (pwFunC ps) τ‖ ^ 2 :=
  integrable_norm_angularInvFourier_sq (integrable_pwFunC ps) (memLp_two_pwFunC ps)

/-- Plancherel: `2π ∫ |Û_ps|² = ∫ (pwFun ps)² = innerQ ps ps`. -/
theorem integral_norm_angularInvFourier_pwFunC_sq (ps : List Piece) :
    2 * Real.pi * ∫ τ, ‖angularInvFourier (pwFunC ps) τ‖ ^ 2 = (innerQ ps ps : ℝ) := by
  rw [integral_norm_angularInvFourier_sq (integrable_pwFunC ps) (memLp_two_pwFunC ps),
    ← integral_pwFun_mul_pwFun]
  have h : (fun ξ ↦ ‖pwFunC ps ξ‖ ^ 2) = fun ξ ↦ pwFun ps ξ * pwFun ps ξ := by
    funext ξ
    rw [pwFunC, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  rw [h]
  have : (0 : ℝ) < 2 * Real.pi := by positivity
  field_simp

/-- Polarized Plancherel: `2π ∫ Re(Û_ps conj Û_qs) = ∫ pwFun ps · pwFun qs = innerQ ps qs`. -/
theorem integral_re_angularInvFourier_pwFunC_mul_star (ps qs : List Piece) :
    2 * Real.pi * ∫ τ, (angularInvFourier (pwFunC ps) τ *
      star (angularInvFourier (pwFunC qs) τ)).re = (innerQ ps qs : ℝ) := by
  rw [integral_re_angularInvFourier_mul_star (integrable_pwFunC ps) (memLp_two_pwFunC ps)
    (integrable_pwFunC qs) (memLp_two_pwFunC qs), ← integral_pwFun_mul_pwFun]
  have h : (fun ξ ↦ (pwFunC ps ξ * star (pwFunC qs ξ)).re) =
      fun ξ ↦ pwFun ps ξ * pwFun qs ξ := by
    funext ξ
    rw [pwFunC, pwFunC, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [h]
  have : (0 : ℝ) < 2 * Real.pi := by positivity
  field_simp

end HomSob
end RiemannMasullo
