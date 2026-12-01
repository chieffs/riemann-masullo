module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.Riesz

/-!
# The Fourier transform of a piecewise polynomial

For a piecewise polynomial `u = pwFun ps` of degree `≤ K`:

* `integral_pwFunC_mul_cexp_eq`: integrating by parts `K + 1` times, for `τ ≠ 0`
  `∫ u(t) e^{-iτt} dt = -Σ_x Σ_{j ≤ K} (-1)^j J_j(x) e^{-iτx} / (-iτ)^{j+1}`, where the sum is over
  the distinct endpoints and `J_j(x) = jumpAt ps x j` is the jump of `u^{(j)}` at `x`.
* `norm_integral_pwFunC_mul_cexp_le_atTop`: if every nonzero jump has order `≥ ν`, then
  `|û(τ)| ≤ C |τ|^{-ν-1}` for `|τ| ≥ 1`.
* `norm_integral_pwFunC_mul_cexp_le_nhds`: if the moments of order `< r` vanish, then
  `|û(τ)| ≤ C |τ|^r` near `0`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace RiemannMasullo
namespace HomSob

variable {K : ℕ} {ps : List Piece}

/-- The (unnormalised) Fourier transform `û(τ) = ∫ u(t) e^{-iτt} dt` of `pwFunC ps`. -/
def hatU (ps : List Piece) (τ : ℝ) : ℂ :=
  ∫ ξ, pwFunC ps ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)

/-- `angularInvFourier (pwFunC ps) = (2π)⁻¹ hatU ps`. -/
theorem angularInvFourier_pwFunC (ps : List Piece) (τ : ℝ) :
    angularInvFourier (pwFunC ps) τ = (2 * Real.pi : ℂ)⁻¹ * hatU ps τ := rfl

/-! ## Grouping a sum over endpoints by position -/

/-- A sum over the endpoints with weights `epW e j` equals the sum over the distinct positions with
weights `jumpAt`. -/
theorem endpoints_sum_eq_jump_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (j : ℕ)
    (φ : ℚ → E) :
    ((endpoints ps).map fun e ↦ (epW e j : ℝ) • φ e.1).sum =
      ∑ x ∈ ((endpoints ps).map Prod.fst).toFinset, (jumpAt ps x j : ℝ) • φ x := by
  set S := ((endpoints ps).map Prod.fst).toFinset
  have h1 : ∀ e ∈ endpoints ps, (epW e j : ℝ) • φ e.1 =
      ∑ x ∈ S, (if e.1 = x then ((e.2.1 * qEval (qDerivN j e.2.2) x : ℚ) : ℝ) else 0) • φ x := by
    intro e he
    have hmem : e.1 ∈ S := by simpa [S] using ⟨e.2.1, e.2.2, he⟩
    rw [Finset.sum_eq_single_of_mem e.1 hmem]
    · simp [epW]
    · intro x _ hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hx), zero_smul]
  rw [List.map_congr_left h1]
  have hswap : ∀ (l : List (ℚ × ℚ × List ℚ)), (l.map fun e ↦ ∑ x ∈ S,
      (if e.1 = x then ((e.2.1 * qEval (qDerivN j e.2.2) x : ℚ) : ℝ) else 0) • φ x).sum =
      ∑ x ∈ S, ((l.map fun e ↦ if e.1 = x then e.2.1 * qEval (qDerivN j e.2.2) x else 0).sum
        : ℝ) • φ x := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Rat.cast_add, add_smul,
        Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
  rw [hswap]
  rfl

/-! ## The transform formula -/

/-- The functions `φ m t = e^{-iτt} / (-iτ)^{K+1-m}`, iterated antiderivatives of `e^{-iτt}`. -/
def expPhi (K : ℕ) (τ : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  ((-(τ : ℂ) * Complex.I) ^ (K + 1 - m))⁻¹ * Complex.exp (↑(-(t * τ)) * Complex.I)

private theorem hasDerivAt_cexp_mul (τ t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (↑(-(t * τ)) * Complex.I))
      (Complex.exp (↑(-(t * τ)) * Complex.I) * (-(τ : ℂ) * Complex.I)) t := by
  have h : HasDerivAt (fun t : ℝ ↦ (↑(-(t * τ)) * Complex.I : ℂ)) (-(τ : ℂ) * Complex.I) t := by
    have := ((hasDerivAt_id t).mul_const τ).neg.ofReal_comp.mul_const Complex.I
    exact this.congr_deriv (by push_cast; ring)
  exact h.cexp

/-- For `τ ≠ 0`: `û(τ) = -Σ_e Σ_{j ≤ K} (-1)^j w_e^j e^{-iτx_e} / (-iτ)^{j+1}`. -/
theorem hatU_eq_endpoints (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) {τ : ℝ}
    (hτ : τ ≠ 0) :
    hatU ps τ = -((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1),
      ((-1 : ℝ) ^ j * (epW e j : ℝ)) • expPhi K τ (K - j) e.1).sum := by
  have hτc : (-(τ : ℂ) * Complex.I) ≠ 0 := by
    simp [hτ, Complex.I_ne_zero]
  have h := integral_pwFun_smul_eq K ps hps (expPhi K τ) ∅ countable_empty
    (fun m _ ↦ continuous_const.mul (by fun_prop))
    (fun m hm t _ ↦ by
      have := (hasDerivAt_cexp_mul τ t).const_mul ((-(τ : ℂ) * Complex.I) ^ (K + 1 - m))⁻¹
      refine this.congr_deriv ?_
      simp only [expPhi]
      rw [show K + 1 - m = (K + 1 - (m + 1)) + 1 by omega, pow_succ, mul_inv]
      have : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
      field_simp)
    (fun α β ↦ (continuous_const.mul (by fun_prop)).intervalIntegrable _ _)
  rw [hatU, ← h]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [expPhi, pwFunC, Complex.real_smul]

/-- `‖expPhi K τ (K - j) x‖ = |τ|^{-(j+1)}`. -/
theorem norm_expPhi {τ : ℝ} {j : ℕ} (hj : j ≤ K) (x : ℝ) :
    ‖expPhi K τ (K - j) x‖ = (|τ| ^ (j + 1))⁻¹ := by
  rw [expPhi, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_pow,
    show K + 1 - (K - j) = j + 1 by omega]
  simp

/-- Decay of `û` at infinity: if every nonzero jump has order `≥ ν`, then for `|τ| ≥ 1`,
`|û(τ)| ≤ C |τ|^{-ν-1}`. -/
theorem norm_hatU_le_atTop (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) (ν : ℕ)
    (hν : ∀ x : ℚ, ∀ j, jumpAt ps x j ≠ 0 → ν ≤ j) :
    ∃ C, ∀ τ : ℝ, 1 ≤ |τ| → ‖hatU ps τ‖ ≤ C * (|τ| ^ (ν + 1))⁻¹ := by
  set S := ((endpoints ps).map Prod.fst).toFinset
  refine ⟨∑ j ∈ Finset.range (K + 1), ∑ x ∈ S, |(jumpAt ps x j : ℝ)|, fun τ hτ ↦ ?_⟩
  have hτ0 : τ ≠ 0 := by
    rintro rfl; simp at hτ; linarith
  rw [hatU_eq_endpoints hps hτ0, norm_neg]
  -- regroup by position
  have hreg : ((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1),
      ((-1 : ℝ) ^ j * (epW e j : ℝ)) • expPhi K τ (K - j) e.1).sum =
      ∑ j ∈ Finset.range (K + 1), ∑ x ∈ S,
        (jumpAt ps x j : ℝ) • ((-1 : ℝ) ^ j • expPhi K τ (K - j) x) := by
    have hl : ∀ (l : List (ℚ × ℚ × List ℚ)), (l.map fun e ↦ ∑ j ∈ Finset.range (K + 1),
        ((-1 : ℝ) ^ j * (epW e j : ℝ)) • expPhi K τ (K - j) e.1).sum =
        ∑ j ∈ Finset.range (K + 1), (l.map fun e ↦
          (epW e j : ℝ) • ((-1 : ℝ) ^ j • expPhi K τ (K - j) e.1)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_comm]
    rw [hl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact endpoints_sum_eq_jump_sum j (fun x : ℚ ↦ (-1 : ℝ) ^ j • expPhi K τ (K - j) (x : ℝ))
  rw [hreg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [norm_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_expPhi hj',
    Real.norm_eq_abs]
  by_cases hJ : jumpAt ps x j = 0
  · simp [hJ]
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : 0 < |τ| := by linarith
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ hτ (by have := hν x j hJ; omega)

/-- Near `0`: if the moments of order `< r` vanish, then `|û(τ)| ≤ C |τ|^r` for `|τ|` small. -/
theorem norm_hatU_le_nhds (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) (r : ℕ)
    (hmom : ∀ k < r, momentQ ps k = 0) :
    ∃ C δ, 0 < δ ∧ ∀ τ : ℝ, |τ| ≤ δ → ‖hatU ps τ‖ ≤ C * |τ| ^ r := by
  obtain ⟨B, R, hR0, hB, hR⟩ := exists_bound_support_pwFun ps
  have hps' : ∀ P ∈ ps, P.a ≤ P.b := fun P hP ↦ (hps P hP).1.le
  set u := pwFun ps
  have hu1 : Integrable u := integrable_of_bound_support (measurable_pwFun ps) hB hR
  have hint : Integrable fun t ↦ |u t| * |t| ^ r := by
    refine ((hu1.norm.mul_const ((R + 1) ^ r))).mono'
      ((measurable_pwFun ps).norm.mul (measurable_norm.pow_const r)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    by_cases ht : |t| ≤ R
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith) r)
        (abs_nonneg _)
    · rw [show u t = 0 from hR t (not_le.mp ht)]
      simp
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨∫ t, |u t|, 1, one_pos, fun τ _ ↦ ?_⟩
    rw [hr, pow_zero, mul_one, hatU]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext t
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, pwFunC, Complex.norm_real,
      Real.norm_eq_abs]
  -- subtract the vanishing moments
  set cr : ℝ := (r.succ : ℝ) * ((r.factorial : ℝ) * r)⁻¹ with hcr
  refine ⟨cr * ∫ t, |u t| * |t| ^ r, (R + 1)⁻¹, by positivity, fun τ hτ ↦ ?_⟩
  set T : ℝ → ℂ := fun t ↦ ∑ m ∈ Finset.range r, (↑(-(t * τ)) * Complex.I) ^ m / (m.factorial : ℂ)
  have hform : ∀ m (t : ℝ), pwFunC ps t * ((↑(-(t * τ)) * Complex.I) ^ m / (m.factorial : ℂ)) =
      ((-(τ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) * ((u t * t ^ m : ℝ) : ℂ) := by
    intro m t
    simp only [pwFunC, u]
    push_cast
    ring
  have hum : ∀ m, Integrable fun t ↦ ((u t * t ^ m : ℝ) : ℂ) := fun m ↦ by
    have := integrable_pwFun_smul ps hps' (f := fun t : ℝ ↦ t ^ m)
      (fun P _ ↦ (continuous_pow m).intervalIntegrable _ _)
    simp only [smul_eq_mul] at this
    exact this.ofReal
  have hTint : Integrable fun t ↦ pwFunC ps t * T t := by
    simp only [T, Finset.mul_sum, hform]
    exact integrable_finsetSum _ fun m _ ↦ (hum m).const_mul _
  have hT : ∫ t, pwFunC ps t * T t = 0 := by
    simp only [T, Finset.mul_sum, hform]
    rw [integral_finsetSum _ fun m _ ↦ (hum m).const_mul _]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal, integral_pwFun_mul_pow ps hps' m,
      hmom m (Finset.mem_range.mp hm)]
    simp
  have hEint : Integrable fun t ↦ pwFunC ps t * Complex.exp (↑(-(t * τ)) * Complex.I) := by
    refine (Integrable.ofReal (𝕜 := ℂ) hu1).norm.mono' (by
      refine Measurable.aestronglyMeasurable ?_
      have := measurable_pwFun ps
      simp only [pwFunC]
      fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rfl
  have hsplit : hatU ps τ = ∫ t, pwFunC ps t * (Complex.exp (↑(-(t * τ)) * Complex.I) - T t) := by
    simp_rw [mul_sub]
    rw [integral_sub hEint hTint, hT, sub_zero]
    rfl
  rw [hsplit]
  refine (norm_integral_le_of_norm_le (hint.const_mul (cr * |τ| ^ r))
    (ae_of_all _ fun t ↦ ?_)).trans (le_of_eq (by rw [integral_const_mul]; ring))
  by_cases ht : |t| ≤ R
  · have hx : ‖(↑(-(t * τ)) * Complex.I : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_mul]
      have h1 : |τ| * (R + 1) ≤ 1 := by
        rw [← le_div_iff₀ (by linarith), one_div]
        exact hτ
      nlinarith [abs_nonneg t, abs_nonneg τ]
    have hb := Complex.exp_bound hx hr
    rw [norm_mul, pwFunC, Complex.norm_real, Real.norm_eq_abs]
    calc |u t| * ‖Complex.exp (↑(-(t * τ)) * Complex.I) - T t‖
        ≤ |u t| * (‖(↑(-(t * τ)) * Complex.I : ℂ)‖ ^ r * cr) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = cr * |τ| ^ r * (|u t| * |t| ^ r) := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_mul, mul_pow]
          ring
  · have h0 : pwFunC ps t = 0 := by
      have := hR t (not_le.mp ht)
      simp only [pwFunC]
      exact_mod_cast this
    rw [h0, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (mul_nonneg (abs_nonneg _) (by positivity))

end HomSob
end RiemannMasullo
