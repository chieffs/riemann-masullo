module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselInterpolation
import RiemannMasullo.ForMathlib.Analysis.Fourier.SecondOrderPlancherel
import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselHatEnergy
import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselCutoff
import RiemannMasullo.ForMathlib.Analysis.Fourier.LogGagliardo
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Order.Chebyshev

/-!
# Gagliardo energies of fractional order on the line

For `m : ℕ` and `0 ≤ δ < 1` the Sobolev weight `(1 + τ²)^{m + δ}` on the transform side is, on
the frequency side, the energy

  `fracEnergy m δ ψ = ∑_{k ≤ m} C(m, k) 𝓔_δ(ψ^(k))`,
  `𝓔_δ(G) = ∫ |G|² + ½ ∫∫ |G t - G u|² J_δ(t - u)`,

with `𝓔_δ = besselEnergy δ` and the jump kernel `J_δ = jumpKernel δ` (`J_0 = 0`). The local part
of the energy and half of the jump part with first point `t` form the density `fracDensity`.

* `lintegral_weight_eq_fracEnergy`: `∫ (1 + τ²)^{m + δ} |U|² = (2π)⁻¹ fracEnergy m δ ψ` for the
  angular inverse transform `U` of `ψ`; `fracEnergy_eq_lintegral_fracDensity`.
* `jumpKernel_tail_le`, `lintegral_min_sq_pow_jumpKernel_lt_top`: the jump kernel has an
  exponential tail, and `min(1, x²) (1 + |x|)^N J_δ` is integrable.
* `fracEnergy_mul_le`, `fracEnergy_mul_le_min`, `fracAdmissible_mul`: multipliers with
  polynomially weighted derivatives (Leibniz's rule, the mean value theorem and Peetre's
  inequality).
* `fracEnergy_cutoff_hole`: hole filling for a cut-off; besides the local cost on the annulus it
  costs the shells `n < R`, smeared by `q^{R - n}` with `q = e^{-1/2}`, because the energy is not
  local.
* `tail_iterate_nonlocal`: a discrete Lyapunov argument that turns the smeared hole-filling
  inequality into geometric decay of the tails.
* `fracEnergy_scaled_bump`, `besselKernel_fracAdmissible`: scaled bumps and translates of the
  Bessel kernel `k_{m + δ}` (for `1 < m + 2δ`) are admissible, with the energy of a bump of width
  `h` of order `h^{1 - 2(m + δ)}`.

These are the real-variable steps of the converse of #7406 at width zero and every Sobolev
order `s = 2(m + δ) > 2` (Theorem 10.4.3.5(2), p. 472), where the norm is not local and the
hole-filling argument of `Sec4b_LineFourSufficient` (order four) has to see the jump kernel.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace RiemannMasullo

/-! ## Definitions -/

/-- The Sobolev energy of order `2(m + δ)`, `0 ≤ δ < 1`, of a profile on the frequency line:
`∑_{k ≤ m} C(m, k) 𝓔_δ(ψ^(k))` with `𝓔_δ = besselEnergy δ`. By `lintegral_weight_eq_fracEnergy`
it is `2π ∫ (1 + τ²)^{m + δ} |U|²` for `U = angularInvFourier ψ`. At `δ = 0` the jump kernel
vanishes and this is the local energy `∑ C(m, k) ∫ |ψ^(k)|²`. -/
def fracEnergy (m : ℕ) (δ : ℝ) (ψ : ℝ → ℂ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) * besselEnergy δ (iteratedDeriv k ψ)

/-- The energy density at `t`: the local term and half the jump term with first point `t`. Its
integral is `fracEnergy` (`fracEnergy_eq_lintegral_fracDensity`). -/
def fracDensity (m : ℕ) (δ : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) *
    (‖iteratedDeriv k ψ t‖ₑ ^ 2 + 2⁻¹ * ∫⁻ u, ‖iteratedDeriv k ψ t - iteratedDeriv k ψ u‖ₑ ^ 2 *
      ENNReal.ofReal (jumpKernel δ (t - u)))

/-- The energy at distance at least `R` from `γ`. -/
def fracTail (m : ℕ) (δ : ℝ) (ψ : ℝ → ℂ) (γ R : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in {t : ℝ | R ≤ |t - γ|}, fracDensity m δ ψ t

/-- The energy in the shell `n ≤ |t - γ| < n + 1`. -/
def fracShell (m : ℕ) (δ : ℝ) (ψ : ℝ → ℂ) (γ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in {t : ℝ | (n : ℝ) ≤ |t - γ| ∧ |t - γ| < n + 1}, fracDensity m δ ψ t

/-- Admissible profiles at order `2(m + δ)`: `C^m`, derivatives of order `≤ m` in `L¹ ∩ L²`,
finite energy. At `m = 2`, `δ = 0` it is `LineFourAdmissible`. -/
def FracAdmissible (m : ℕ) (δ : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ContDiff ℝ m ψ ∧ (∀ k ≤ m, Integrable (iteratedDeriv k ψ)) ∧
    (∀ k ≤ m, MemLp (iteratedDeriv k ψ) 2) ∧ fracEnergy m δ ψ ≠ ⊤

/-! ## Elementary facts -/

/-- The jump kernel of order zero vanishes. -/
private theorem jumpKernel_zero_left (x : ℝ) : jumpKernel 0 x = 0 := by
  simp [jumpKernel]

/-- The jump kernel is even. -/
private theorem jumpKernel_neg' (δ x : ℝ) : jumpKernel δ (-x) = jumpKernel δ x := by
  simp only [jumpKernel, heatKernel_neg]

private theorem continuous_iteratedDeriv_of_le {m k : ℕ} {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ)
    (hk : k ≤ m) : Continuous (iteratedDeriv k ψ) :=
  hψ.continuous_iteratedDeriv k (by exact_mod_cast hk)

private theorem differentiable_iteratedDeriv_of_lt {m k : ℕ} {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ)
    (hk : k < m) : Differentiable ℝ (iteratedDeriv k ψ) :=
  hψ.differentiable_iteratedDeriv k (by exact_mod_cast hk)

private theorem measurable_ofReal_jumpKernel_sub (δ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (jumpKernel δ (p.1 - p.2)) :=
  ((measurable_jumpKernel δ).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

/-! ## The weighted Plancherel identity -/

/-- `U_{ψ^(k)}(τ) = (iτ)^k U_ψ(τ)` for `k ≤ m`, by `angularInvFourier_deriv`. -/
private theorem angularInvFourier_iteratedDeriv {m : ℕ} {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ)
    (hi : ∀ k ≤ m, Integrable (iteratedDeriv k ψ)) :
    ∀ k ≤ m, ∀ τ : ℝ, angularInvFourier (iteratedDeriv k ψ) τ =
      ((τ : ℂ) * Complex.I) ^ k * angularInvFourier ψ τ := by
  intro k
  induction k with
  | zero => intro _ τ; simp
  | succ k ih =>
    intro hk τ
    have hk' : k < m := by omega
    rw [iteratedDeriv_succ, angularInvFourier_deriv (differentiable_iteratedDeriv_of_lt hψ hk')
      (hi k hk'.le) (by rw [← iteratedDeriv_succ]; exact hi (k + 1) hk), ih hk'.le, pow_succ]
    ring

/-- The key identity of order `2δ`, including `δ = 0` (Plancherel). -/
private theorem lintegral_weight_besselEnergy {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {G : ℝ → ℂ}
    (hG₁ : Integrable G) (hG₂ : MemLp G 2) :
    ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ δ) * ‖angularInvFourier G τ‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * besselEnergy δ G := by
  rcases hδ0.lt_or_eq with h | h
  · exact lintegral_weight_eq_besselEnergy h hδ1 hG₁ hG₂
  · subst h
    have hE : besselEnergy 0 G = ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
      simp [besselEnergy, jumpKernel_zero_left]
    simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [hE, lintegral_enorm_sq_eq_ofReal_integral hG₂, ← ENNReal.ofReal_mul (by positivity),
      ← integral_norm_angularInvFourier_sq hG₁ hG₂,
      ofReal_integral_eq_lintegral_ofReal (integrable_norm_angularInvFourier_sq hG₁ hG₂)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    simp_rw [ofReal_norm_sq_eq_enorm_sq]

/-- The weighted Plancherel identity at order `2(m + δ)`, `0 ≤ δ < 1`: for `ψ ∈ C^m` with `ψ, …,
ψ^(m)` in `L¹ ∩ L²` and `U = angularInvFourier ψ`,
`∫ (1 + τ²)^{m + δ} |U|² = (2π)⁻¹ fracEnergy m δ ψ`. It combines
`(1 + τ²)^m = ∑ C(m, k) τ^{2k}`, `U_{ψ^(k)} = (iτ)^k U` (`angularInvFourier_deriv`) and, for
each `k`, the key identity `lintegral_weight_eq_besselEnergy` (`δ > 0`) or Plancherel
(`δ = 0`). -/
theorem lintegral_weight_eq_fracEnergy {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ) (hi : ∀ k ≤ m, Integrable (iteratedDeriv k ψ))
    (h2 : ∀ k ≤ m, MemLp (iteratedDeriv k ψ) 2) :
    ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ ((m : ℝ) + δ)) * ‖angularInvFourier ψ τ‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * fracEnergy m δ ψ := by
  have hU := angularInvFourier_iteratedDeriv hψ hi
  have hpt (τ : ℝ) : ENNReal.ofReal ((1 + τ ^ 2) ^ ((m : ℝ) + δ)) * ‖angularInvFourier ψ τ‖ₑ ^ 2 =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) *
        (ENNReal.ofReal ((1 + τ ^ 2) ^ δ) * ‖angularInvFourier (iteratedDeriv k ψ) τ‖ₑ ^ 2) := by
    have hτ : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have hterm (k : ℕ) (hk : k ∈ Finset.range (m + 1)) : (m.choose k : ℝ≥0∞) *
        (ENNReal.ofReal ((1 + τ ^ 2) ^ δ) * ‖angularInvFourier (iteratedDeriv k ψ) τ‖ₑ ^ 2) =
        ENNReal.ofReal ((m.choose k : ℝ) * (1 + τ ^ 2) ^ δ * (τ ^ 2) ^ k) *
          ‖angularInvFourier ψ τ‖ₑ ^ 2 := by
      rw [hU k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) τ, enorm_sq_eq_ofReal,
        enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        mul_one, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, sq_abs]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
      (fun k _ ↦ by positivity)]
    congr 1
    congr 1
    rw [Real.rpow_add hτ, Real.rpow_natCast, add_comm 1 (τ ^ 2), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one]
    ring
  simp_rw [hpt]
  have hmeas (k : ℕ) (hk : k ∈ Finset.range (m + 1)) : Measurable fun τ : ℝ ↦
      (m.choose k : ℝ≥0∞) * (ENNReal.ofReal ((1 + τ ^ 2) ^ δ) *
        ‖angularInvFourier (iteratedDeriv k ψ) τ‖ₑ ^ 2) := by
    have hc := continuous_iteratedDeriv_of_le hψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    exact (((by fun_prop : Measurable fun τ : ℝ ↦ (1 + τ ^ 2) ^ δ).ennreal_ofReal).mul
      ((measurable_angularInvFourier hc.measurable).eNorm.pow_const 2)).const_mul _
  rw [lintegral_finsetSum _ hmeas, fracEnergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [lintegral_const_mul' _ _ (by simp), lintegral_weight_besselEnergy hδ0 hδ1 (hi k hk')
    (h2 k hk'), mul_left_comm]

/-! ## The density -/

/-- The jump integral with first point `t` is measurable in `t`. -/
private theorem measurable_jumpIntegral {f : ℝ → ℂ} (hf : Measurable f) (δ : ℝ) :
    Measurable fun t ↦ ∫⁻ u, ‖f t - f u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u)) := by
  have hJ := measurable_jumpKernel δ
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦
    ‖f p.1 - f p.2‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (p.1 - p.2))) ?_
  exact ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).eNorm.pow_const 2 |>.mul
    (hJ.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

/-- The energy is the integral of the density (Tonelli). -/
theorem fracEnergy_eq_lintegral_fracDensity {m : ℕ} {δ : ℝ} {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ m ψ) : fracEnergy m δ ψ = ∫⁻ t, fracDensity m δ ψ t := by
  unfold fracEnergy fracDensity
  have hm (k : ℕ) (hk : k ∈ Finset.range (m + 1)) : Measurable (iteratedDeriv k ψ) :=
    (continuous_iteratedDeriv_of_le hψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).measurable
  rw [lintegral_finsetSum' _ fun k hk ↦ ?_]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left ((hm k hk).eNorm.pow_const 2),
      lintegral_const_mul' _ _ (by simp), besselEnergy]
  · exact (((hm k hk).eNorm.pow_const 2).add
      ((measurable_jumpIntegral (hm k hk) δ).const_mul _)).const_mul _ |>.aemeasurable

/-! ## The jump kernel -/

/-- Pointwise exponential bound for the jump kernel away from the origin. -/
private theorem exists_jumpKernel_le_exp {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ, 1 ≤ |x| → jumpKernel δ x ≤ C₀ * Real.exp (-(3 / 4) * |x|) := by
  have hΓ := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - δ)
  set c := δ / (2 * Real.pi * Real.Gamma (1 - δ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hI := integrableOn_rpow_mul_exp_neg_mul (s := 1 / 2 - δ) (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 4)
  set I := ∫ r in Ioi (0 : ℝ), r ^ (1 / 2 - δ) * Real.exp (-(1 / 4 * r)) with hIdef
  refine ⟨c * (512 * Real.sqrt Real.pi * I), ?_, fun x hx ↦ ?_⟩
  · have : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r hr ↦ by
      have : 0 < r := hr
      positivity
    positivity
  have hx0 : x ≠ 0 := by
    intro h; rw [h, abs_zero] at hx; linarith
  unfold jumpKernel
  rw [← hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  rw [show 512 * Real.sqrt Real.pi * I * Real.exp (-(3 / 4) * |x|) =
      ∫ r in Ioi (0 : ℝ), 512 * Real.sqrt Real.pi * Real.exp (-(3 / 4) * |x|) *
        (r ^ (1 / 2 - δ) * Real.exp (-(1 / 4 * r))) by
    rw [integral_const_mul, hIdef]; ring]
  refine setIntegral_mono_on (integrableOn_jumpKernel_integrand (by linarith) hx0)
    (hI.const_mul _) measurableSet_Ioi fun r hr ↦ ?_
  have hr : 0 < r := hr
  have hax : 1 ≤ |x| := hx
  -- `e^{-r} e^{-x²/(4r)} ≤ e^{-3|x|/4} e^{-r/4} e^{-1/(16 r)}`.
  have hsplit : Real.exp (-r) * Real.exp (-x ^ 2 / (4 * r)) ≤
      Real.exp (-(3 / 4) * |x|) * Real.exp (-(1 / 4 * r)) * Real.exp (-(1 / (16 * r))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have key : 3 / 4 * |x| + 1 / 4 * r + 1 / (16 * r) ≤ r + x ^ 2 / (4 * r) := by
      have h16 : 1 / (16 * r) ≤ x ^ 2 / (16 * r) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [hx2]; nlinarith
      have hq : 3 / 4 * |x| + 1 / 4 * r + x ^ 2 / (16 * r) ≤ r + x ^ 2 / (4 * r) := by
        have e : r + x ^ 2 / (4 * r) - (3 / 4 * |x| + 1 / 4 * r + x ^ 2 / (16 * r)) =
            3 / 4 * (r - |x| + x ^ 2 / (4 * r)) := by field_simp; ring
        have hn : 0 ≤ r - |x| + x ^ 2 / (4 * r) := by
          have e2 : r - |x| + x ^ 2 / (4 * r) = (2 * r - |x|) ^ 2 / (4 * r) := by
            rw [hx2]; field_simp; ring
          rw [e2]; positivity
        linarith
      linarith
    have e3 : -x ^ 2 / (4 * r) = -(x ^ 2 / (4 * r)) := neg_div _ _
    rw [e3]; linarith
  -- `e^{-1/(16 r)} ≤ 512 r²`.
  have hy : Real.exp (-(1 / (16 * r))) ≤ 512 * r ^ 2 := by
    have hpos : 0 < 1 / (16 * r) := by positivity
    have h2 : (1 / (16 * r)) ^ 2 / 2 ≤ Real.exp (1 / (16 * r)) := by
      simpa using Real.pow_div_factorial_le_exp _ hpos.le 2
    have h4 : Real.exp (-(1 / (16 * r))) * ((1 / (16 * r)) ^ 2 / 2) ≤ 1 := by
      calc Real.exp (-(1 / (16 * r))) * ((1 / (16 * r)) ^ 2 / 2)
          ≤ Real.exp (-(1 / (16 * r))) * Real.exp (1 / (16 * r)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have e : (1 / (16 * r)) ^ 2 / 2 = 1 / (512 * r ^ 2) := by field_simp; ring
    rw [e, mul_one_div, div_le_one (by positivity)] at h4
    exact h4
  have hpow : r ^ (-1 - δ) * Real.sqrt (Real.pi / r) * r ^ 2 =
      Real.sqrt Real.pi * r ^ (1 / 2 - δ) := by
    rw [rpow_mul_sqrt_pi_div hr, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 2
    push_cast
    ring
  calc Real.exp (-r) * r ^ (-1 - δ) * heatKernel r x
      = r ^ (-1 - δ) * Real.sqrt (Real.pi / r) *
          (Real.exp (-r) * Real.exp (-x ^ 2 / (4 * r))) := by unfold heatKernel; ring
    _ ≤ r ^ (-1 - δ) * Real.sqrt (Real.pi / r) *
          (Real.exp (-(3 / 4) * |x|) * Real.exp (-(1 / 4 * r)) * (512 * r ^ 2)) := by
        exact mul_le_mul_of_nonneg_left
          (hsplit.trans (mul_le_mul_of_nonneg_left hy (by positivity))) (by positivity)
    _ = 512 * Real.exp (-(3 / 4) * |x|) * Real.exp (-(1 / 4 * r)) *
          (r ^ (-1 - δ) * Real.sqrt (Real.pi / r) * r ^ 2) := by ring
    _ = _ := by rw [hpow]; ring

/-- `e^{-|x|/4}` has finite integral. -/
private theorem lintegral_exp_neg_abs_div_four_lt_top :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(1 / 4) * |x|)) < ⊤ := by
  have hint : Integrable fun x : ℝ ↦ 32 * (1 + x ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul 32
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_) hint.lintegral_lt_top
  have h := exp_neg_abs_div_two_le (x / 2)
  rw [abs_div, abs_two] at h
  have e : -(|x| / 2) / 2 = -(1 / 4) * |x| := by ring
  rw [e] at h
  refine h.trans ?_
  have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + (x / 2) ^ 2 := by positivity
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ h2 h1]
  nlinarith [sq_nonneg x]

/-- The jump kernel has an exponential tail: `∫_{|x| ≥ r} J_δ ≤ C e^{-r/2}` for `r ≥ 1`. From the
subordination integral, `ρ + x²/(4ρ) ≥ 3|x|/4 + ρ/4 + x²/(16ρ)` gives `J_δ(x) ≤ C e^{-3|x|/4}` for
`|x| ≥ 1`. -/
theorem jumpKernel_tail_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      ∫⁻ x in {x : ℝ | r ≤ |x|}, ENNReal.ofReal (jumpKernel δ x) ≤
        ENNReal.ofReal (C * Real.exp (-r / 2)) := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_jumpKernel_le_exp h0 h1
  set K := ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(1 / 4) * |x|)) with hK
  have hKt : K ≠ ⊤ := lintegral_exp_neg_abs_div_four_lt_top.ne
  refine ⟨C₀ * K.toReal, fun r hr ↦ ?_⟩
  calc ∫⁻ x in {x : ℝ | r ≤ |x|}, ENNReal.ofReal (jumpKernel δ x)
      ≤ ∫⁻ x in {x : ℝ | r ≤ |x|}, ENNReal.ofReal (C₀ * Real.exp (-r / 2)) *
          ENNReal.ofReal (Real.exp (-(1 / 4) * |x|)) := by
        refine setLIntegral_mono' (measurableSet_le measurable_const continuous_abs.measurable)
          fun x hx ↦ ?_
        have hx' : r ≤ |x| := hx
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((hC x (hr.trans hx')).trans ?_)
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀
        linarith
    _ ≤ ∫⁻ x, ENNReal.ofReal (C₀ * Real.exp (-r / 2)) *
          ENNReal.ofReal (Real.exp (-(1 / 4) * |x|)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (C₀ * Real.exp (-r / 2)) * K := lintegral_const_mul' _ _ (by simp)
    _ = ENNReal.ofReal (C₀ * K.toReal * Real.exp (-r / 2)) := by
        rw [← ENNReal.ofReal_toReal hKt, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring_nf

/-- `∫ min(1, x²) (1 + |x|)^N J_δ < ∞` for every `N` and `0 ≤ δ < 1`: near the origin
`∫ x² J_δ = 2δ` (`lintegral_sq_mul_jumpKernel`), at infinity the exponential tail. -/
theorem lintegral_min_sq_pow_jumpKernel_lt_top {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (N : ℕ) :
    ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2) * (1 + |x|) ^ N * jumpKernel δ x) < ⊤ := by
  rcases h0.lt_or_eq with h0 | h0
  · obtain ⟨C₀, hC₀, hC⟩ := exists_jumpKernel_le_exp h0 h1
    obtain ⟨D, hD0, hD⟩ := exists_one_add_abs_pow_mul_exp_le N
    have hint : Integrable fun x : ℝ ↦ 2 ^ N * (x ^ 2 * jumpKernel δ x) +
        C₀ * (D * (1 + x ^ 2)⁻¹) :=
      ((integrable_sq_mul_jumpKernel h0 h1).const_mul _).add
        ((integrable_inv_one_add_sq.const_mul D).const_mul C₀)
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_)
      hint.lintegral_lt_top
    have hJ := jumpKernel_nonneg h0.le h1 x
    have hA : 0 ≤ 2 ^ N * (x ^ 2 * jumpKernel δ x) := by positivity
    have hB : 0 ≤ C₀ * (D * (1 + x ^ 2)⁻¹) := by positivity
    by_cases hx : |x| ≤ 1
    · have hp : (1 + |x|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      have hm : min 1 (x ^ 2) ≤ x ^ 2 := min_le_right _ _
      calc min 1 (x ^ 2) * (1 + |x|) ^ N * jumpKernel δ x ≤ x ^ 2 * 2 ^ N * jumpKernel δ x := by
            gcongr
        _ = 2 ^ N * (x ^ 2 * jumpKernel δ x) := by ring
        _ ≤ _ := le_add_of_nonneg_right hB
    · push Not at hx
      have hm : min 1 (x ^ 2) ≤ 1 := min_le_left _ _
      have hk := hC x hx.le
      have he : Real.exp (-(3 / 4) * |x|) ≤ Real.exp (-|x| / 2) :=
        Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
      calc min 1 (x ^ 2) * (1 + |x|) ^ N * jumpKernel δ x
          ≤ 1 * (1 + |x|) ^ N * (C₀ * Real.exp (-|x| / 2)) := by
            have hm0 : 0 ≤ min 1 (x ^ 2) := le_min zero_le_one (sq_nonneg x)
            have hk' := hk.trans (mul_le_mul_of_nonneg_left he hC₀)
            gcongr
        _ = C₀ * ((1 + |x|) ^ N * Real.exp (-|x| / 2)) := by ring
        _ ≤ C₀ * (D * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (hD x) hC₀
        _ ≤ _ := le_add_of_nonneg_left hA
  · subst h0
    simp [jumpKernel_zero_left]

/-! ## Multipliers -/

/-- The constant of the Leibniz bounds. -/
private def cstLeib (m : ℕ) : ℝ := 8 * ((m : ℝ) + 1) ^ 2 * 4 ^ m

private theorem cstLeib_nonneg (m : ℕ) : 0 ≤ cstLeib m := by unfold cstLeib; positivity

private theorem norm_add_sq_le' (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := norm_add_le x y
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

/-- `‖∑_{i ≤ k} f i‖² ≤ (m + 1)² A` when every term has `‖f i‖² ≤ A` and `k ≤ m`. -/
private theorem norm_sum_range_sq_le {m k : ℕ} (hk : k ≤ m) (f : ℕ → ℂ) {A : ℝ}
    (hf : ∀ i ∈ Finset.range (k + 1), ‖f i‖ ^ 2 ≤ A) :
    ‖∑ i ∈ Finset.range (k + 1), f i‖ ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * A := by
  have hA : 0 ≤ A := (sq_nonneg _).trans (hf 0 (by simp))
  have h1 : ‖∑ i ∈ Finset.range (k + 1), f i‖ ^ 2 ≤ (∑ i ∈ Finset.range (k + 1), ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ i ∈ Finset.range (k + 1), ‖f i‖) ^ 2 ≤
      (Finset.range (k + 1)).card * ∑ i ∈ Finset.range (k + 1), ‖f i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ i ∈ Finset.range (k + 1), ‖f i‖ ^ 2 ≤ (Finset.range (k + 1)).card * A := by
    have := Finset.sum_le_sum hf
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  rw [Finset.card_range] at h2 h3
  have hk' : ((k : ℝ) + 1) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  push_cast at h2 h3
  calc _ ≤ _ := h1.trans h2
    _ ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) * A) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ((k : ℝ) + 1) ^ 2 * A := by ring
    _ ≤ ((m : ℝ) + 1) ^ 2 * A :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk' 2) hA

private theorem choose_sq_le {m k i : ℕ} (hk : k ≤ m) : ‖(k.choose i : ℂ)‖ ^ 2 ≤ 4 ^ m := by
  rw [Complex.norm_natCast]
  have h : (k.choose i : ℝ) ≤ 2 ^ m := by
    exact_mod_cast (Nat.choose_le_two_pow k i).trans (Nat.pow_le_pow_right two_pos hk)
  calc (k.choose i : ℝ) ^ 2 ≤ (2 ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Leibniz's rule for the derivatives of order `≤ m` of `μ ψ`. -/
private theorem iteratedDeriv_mul_eq {m k : ℕ} (hk : k ≤ m) {μ ψ : ℝ → ℂ}
    (hμ : ContDiff ℝ (m + 1) μ) (hψ : ContDiff ℝ m ψ) (x : ℝ) :
    iteratedDeriv k (fun x ↦ μ x * ψ x) x = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * iteratedDeriv i μ x * iteratedDeriv (k - i) ψ x :=
  iteratedDeriv_fun_mul (hμ.of_le (by exact_mod_cast (by omega : k ≤ m + 1))).contDiffAt
    (hψ.of_le (by exact_mod_cast hk)).contDiffAt

/-- The increment of a derivative of the multiplier, by the mean value theorem and Peetre's
inequality for the weight. -/
private theorem norm_iteratedDeriv_sub_sq_le {m N i : ℕ} (hi : i ≤ m) {μ : ℝ → ℂ} {w : ℝ → ℝ}
    (hμ : ContDiff ℝ (m + 1) μ) (hμw : ∀ j ≤ m + 1, ∀ x, ‖iteratedDeriv j μ x‖ ^ 2 ≤ w x)
    (hw : ∀ x u, w x ≤ w u * (1 + |x - u|) ^ (2 * N)) (t u : ℝ) :
    ‖iteratedDeriv i μ t - iteratedDeriv i μ u‖ ^ 2 ≤
      4 * (min 1 ((t - u) ^ 2) * (1 + |t - u|) ^ (2 * N) * w u) := by
  set W := w u * (1 + |t - u|) ^ (2 * N) with hW
  have hwu : 0 ≤ w u := (sq_nonneg _).trans (hμw 0 (by omega) u)
  have hP : 1 ≤ (1 + |t - u|) ^ (2 * N) := one_le_pow₀ (by linarith [abs_nonneg (t - u)])
  have hW0 : 0 ≤ W := by positivity
  have hdiff : Differentiable ℝ (iteratedDeriv i μ) :=
    hμ.differentiable_iteratedDeriv i (by exact_mod_cast (by omega : i < m + 1))
  have hmv : ‖iteratedDeriv i μ t - iteratedDeriv i μ u‖ ≤ Real.sqrt W * ‖t - u‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (s := uIcc u t)
      (fun x _ ↦ hdiff x) (fun x hx ↦ ?_) (convex_uIcc u t) left_mem_uIcc right_mem_uIcc
    rw [← iteratedDeriv_succ]
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖iteratedDeriv (i + 1) μ x‖ ^ 2 ≤ w x := hμw (i + 1) (by omega) x
      _ ≤ w u * (1 + |x - u|) ^ (2 * N) := hw x u
      _ ≤ W := by
          have hxu : |x - u| ≤ |t - u| := abs_sub_left_of_mem_uIcc hx
          rw [hW]
          gcongr
  have hsq1 : ‖iteratedDeriv i μ t - iteratedDeriv i μ u‖ ^ 2 ≤ W * (t - u) ^ 2 := by
    calc _ ≤ (Real.sqrt W * ‖t - u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmv 2
      _ = W * (t - u) ^ 2 := by rw [mul_pow, Real.sq_sqrt hW0, Real.norm_eq_abs, sq_abs]
  have hsq2 : ‖iteratedDeriv i μ t - iteratedDeriv i μ u‖ ^ 2 ≤ 4 * W := by
    have ht : ‖iteratedDeriv i μ t‖ ^ 2 ≤ W := (hμw i (by omega) t).trans (hw t u)
    have hu : ‖iteratedDeriv i μ u‖ ^ 2 ≤ W :=
      (hμw i (by omega) u).trans (le_mul_of_one_le_right hwu hP)
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (iteratedDeriv i μ t)
      (iteratedDeriv i μ u)) 2
    nlinarith [sq_nonneg (‖iteratedDeriv i μ t‖ - ‖iteratedDeriv i μ u‖)]
  rcases le_total ((t - u) ^ 2) 1 with h | h
  · rw [min_eq_right h]
    calc _ ≤ W * (t - u) ^ 2 := hsq1
      _ ≤ 4 * (W * (t - u) ^ 2) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by rw [hW]; ring
  · rw [min_eq_left h]
    calc _ ≤ 4 * W := hsq2
      _ = _ := by rw [hW]; ring

/-- Leibniz for the local term: `|(μψ)^(k)(t)|² ≤ c_m w(t) ∑_{l ≤ m} |ψ^(l)(t)|²`. -/
private theorem norm_iteratedDeriv_mul_sq_le {m k : ℕ} (hk : k ≤ m) {μ ψ : ℝ → ℂ} {w : ℝ → ℝ}
    (hμ : ContDiff ℝ (m + 1) μ) (hψ : ContDiff ℝ m ψ)
    (hμw : ∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i μ x‖ ^ 2 ≤ w x) (t : ℝ) :
    ‖iteratedDeriv k (fun x ↦ μ x * ψ x) t‖ ^ 2 ≤
      cstLeib m * (w t * ∑ l ∈ Finset.range (m + 1), ‖iteratedDeriv l ψ t‖ ^ 2) := by
  set S := ∑ l ∈ Finset.range (m + 1), ‖iteratedDeriv l ψ t‖ ^ 2 with hS
  have hwt : 0 ≤ w t := (sq_nonneg _).trans (hμw 0 (by omega) t)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [iteratedDeriv_mul_eq hk hμ hψ t]
  refine (norm_sum_range_sq_le hk _ (A := 8 * 4 ^ m * (w t * S)) fun i hi ↦ ?_).trans
    (le_of_eq (by unfold cstLeib; ring))
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hψS : ‖iteratedDeriv (k - i) ψ t‖ ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun l ↦ ‖iteratedDeriv l ψ t‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_range.mpr (by omega))
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  have hc := choose_sq_le (k := k) (i := i) hk
  have hμi := hμw i (by omega) t
  calc ‖(k.choose i : ℂ)‖ ^ 2 * ‖iteratedDeriv i μ t‖ ^ 2 * ‖iteratedDeriv (k - i) ψ t‖ ^ 2
      ≤ 4 ^ m * w t * S := by gcongr
    _ ≤ 8 * 4 ^ m * (w t * S) := by
        nlinarith [mul_nonneg hwt hS0, pow_pos (by norm_num : (0 : ℝ) < 4) m]

/-- Leibniz for the jump term, with the multiplier increment anchored at `u`. -/
private theorem norm_iteratedDeriv_mul_sub_sq_le {m N k : ℕ} (hk : k ≤ m) {μ ψ : ℝ → ℂ}
    {w : ℝ → ℝ} (hμ : ContDiff ℝ (m + 1) μ) (hψ : ContDiff ℝ m ψ)
    (hμw : ∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i μ x‖ ^ 2 ≤ w x)
    (hw : ∀ x u, w x ≤ w u * (1 + |x - u|) ^ (2 * N)) (t u : ℝ) :
    ‖iteratedDeriv k (fun x ↦ μ x * ψ x) t - iteratedDeriv k (fun x ↦ μ x * ψ x) u‖ ^ 2 ≤
      cstLeib m * (w t * ∑ l ∈ Finset.range (m + 1),
          ‖iteratedDeriv l ψ t - iteratedDeriv l ψ u‖ ^ 2 +
        min 1 ((t - u) ^ 2) * (1 + |t - u|) ^ (2 * N) * w u *
          ∑ l ∈ Finset.range (m + 1), ‖iteratedDeriv l ψ u‖ ^ 2) := by
  set SΔ := ∑ l ∈ Finset.range (m + 1), ‖iteratedDeriv l ψ t - iteratedDeriv l ψ u‖ ^ 2 with hSΔ
  set Su := ∑ l ∈ Finset.range (m + 1), ‖iteratedDeriv l ψ u‖ ^ 2 with hSu
  set Mx := min 1 ((t - u) ^ 2) * (1 + |t - u|) ^ (2 * N) with hMx
  have hwt : 0 ≤ w t := (sq_nonneg _).trans (hμw 0 (by omega) t)
  have hwu : 0 ≤ w u := (sq_nonneg _).trans (hμw 0 (by omega) u)
  have hMx0 : 0 ≤ Mx := mul_nonneg (le_min zero_le_one (sq_nonneg _)) (by positivity)
  have hSΔ0 : 0 ≤ SΔ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSu0 : 0 ≤ Su := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [iteratedDeriv_mul_eq hk hμ hψ t, iteratedDeriv_mul_eq hk hμ hψ u, ← Finset.sum_sub_distrib]
  refine (norm_sum_range_sq_le hk _ (A := 8 * 4 ^ m * (w t * SΔ + Mx * w u * Su))
    fun i hi ↦ ?_).trans (le_of_eq (by unfold cstLeib; ring))
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  set a := iteratedDeriv i μ t
  set b := iteratedDeriv i μ u
  set p := iteratedDeriv (k - i) ψ t
  set q := iteratedDeriv (k - i) ψ u
  have e : (k.choose i : ℂ) * a * p - (k.choose i : ℂ) * b * q =
      (k.choose i : ℂ) * (a * (p - q) + (a - b) * q) := by ring
  rw [e, norm_mul, mul_pow]
  have hpq : ‖p - q‖ ^ 2 ≤ SΔ :=
    Finset.single_le_sum (f := fun l ↦ ‖iteratedDeriv l ψ t - iteratedDeriv l ψ u‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
  have hq : ‖q‖ ^ 2 ≤ Su :=
    Finset.single_le_sum (f := fun l ↦ ‖iteratedDeriv l ψ u‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have ha : ‖a‖ ^ 2 ≤ w t := hμw i (by omega) t
  have hab : ‖a - b‖ ^ 2 ≤ 4 * (Mx * w u) := by
    have := norm_iteratedDeriv_sub_sq_le (N := N) (by omega : i ≤ m) hμ hμw hw t u
    rwa [hMx]
  have hsum : ‖a * (p - q) + (a - b) * q‖ ^ 2 ≤
      2 * (‖a‖ ^ 2 * ‖p - q‖ ^ 2 + ‖a - b‖ ^ 2 * ‖q‖ ^ 2) := by
    have := norm_add_sq_le' (a * (p - q)) ((a - b) * q)
    rwa [norm_mul, norm_mul, mul_pow, mul_pow] at this
  have hc := choose_sq_le (k := k) (i := i) hk
  have h1 : ‖a‖ ^ 2 * ‖p - q‖ ^ 2 ≤ w t * SΔ := by gcongr
  have h2 : ‖a - b‖ ^ 2 * ‖q‖ ^ 2 ≤ 4 * (Mx * w u) * Su := by gcongr
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  calc ‖(k.choose i : ℂ)‖ ^ 2 * ‖a * (p - q) + (a - b) * q‖ ^ 2
      ≤ 4 ^ m * (2 * (w t * SΔ + 4 * (Mx * w u) * Su)) := by
        gcongr
        exact hsum.trans (by linarith)
    _ ≤ 8 * 4 ^ m * (w t * SΔ + Mx * w u * Su) := by
        nlinarith [mul_nonneg hwt hSΔ0, mul_nonneg (mul_nonneg hMx0 hwu) hSu0]

/-- Exchanging the two points of a double integral against the symmetric jump kernel. -/
private theorem lintegral_lintegral_jump_swap (δ : ℝ) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (uncurry F)) :
    ∫⁻ t, ∫⁻ u, F u t * ENNReal.ofReal (jumpKernel δ (t - u)) =
      ∫⁻ t, ∫⁻ u, F t u * ENNReal.ofReal (jumpKernel δ (t - u)) := by
  rw [lintegral_lintegral_swap ((hF.comp measurable_swap).mul
    (measurable_ofReal_jumpKernel_sub δ)).aemeasurable]
  refine lintegral_congr fun t ↦ lintegral_congr fun u ↦ ?_
  rw [show u - t = -(t - u) by ring, jumpKernel_neg']

/-- Additivity of a double integral, the first summand measurable. -/
private theorem lintegral_lintegral_add {F G : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    ∫⁻ t, ∫⁻ u, (F t u + G t u) = (∫⁻ t, ∫⁻ u, F t u) + ∫⁻ t, ∫⁻ u, G t u := by
  rw [← lintegral_add_left (hF.lintegral_prod_right (ν := volume))]
  exact lintegral_congr fun t ↦ lintegral_add_left (hF.comp measurable_prodMk_left) _

private theorem lintegral_lintegral_const_mul (c : ℝ≥0∞) (hc : c ≠ ⊤) (F : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ t, ∫⁻ u, c * F t u = c * ∫⁻ t, ∫⁻ u, F t u := by
  simp_rw [lintegral_const_mul' _ _ hc]

/-- The density dominates the unweighted local sum and half the unweighted jump sum. -/
private theorem ofReal_sum_le_fracDensity {m : ℕ} {δ : ℝ} {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ)
    (t : ℝ) :
    ENNReal.ofReal (∑ l ∈ Finset.range (m + 1), ‖iteratedDeriv l ψ t‖ ^ 2) +
      2⁻¹ * ∫⁻ u, ENNReal.ofReal (∑ l ∈ Finset.range (m + 1),
        ‖iteratedDeriv l ψ t - iteratedDeriv l ψ u‖ ^ 2) * ENNReal.ofReal (jumpKernel δ (t - u)) ≤
      fracDensity m δ ψ t := by
  have hm (l : ℕ) (hl : l ∈ Finset.range (m + 1)) : Measurable (iteratedDeriv l ψ) :=
    (continuous_iteratedDeriv_of_le hψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).measurable
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
  rw [lintegral_finsetSum _ fun l hl ↦ ?_]
  · simp_rw [ofReal_norm_sq_eq_enorm_sq]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, fracDensity]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have h1 : (1 : ℝ≥0∞) ≤ (m.choose l : ℝ≥0∞) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    exact le_mul_of_one_le_left (by simp) h1
  · exact ((measurable_const.sub (hm l hl)).norm.pow_const 2).ennreal_ofReal.mul
      ((measurable_jumpKernel δ).comp (measurable_const.sub measurable_id)).ennreal_ofReal

/-- The weighted multiplier bound for a general weight satisfying Peetre's inequality. -/
private theorem fracEnergy_mul_le_weight {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ ψ : ℝ → ℂ} {w : ℝ → ℝ}, Continuous w →
      (∀ x u, w x ≤ w u * (1 + |x - u|) ^ (2 * N)) → ContDiff ℝ (m + 1) μ →
      (∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i μ x‖ ^ 2 ≤ w x) → ContDiff ℝ m ψ →
      fracEnergy m δ (fun x ↦ μ x * ψ x) ≤
        ENNReal.ofReal C * ∫⁻ t, ENNReal.ofReal (w t) * fracDensity m δ ψ t := by
  set K := ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2) * (1 + |x|) ^ (2 * N) * jumpKernel δ x) with hK
  have hKt : K ≠ ⊤ := (lintegral_min_sq_pow_jumpKernel_lt_top hδ0 hδ1 (2 * N)).ne
  have hc0 := cstLeib_nonneg m
  refine ⟨2 ^ m * (cstLeib m * (3 + K.toReal)), by positivity, ?_⟩
  intro μ ψ w hwc hw hμ hμw hψ
  set X := ∫⁻ t, ENNReal.ofReal (w t) * fracDensity m δ ψ t with hX
  set S : ℝ → ℝ := fun t ↦ ∑ l ∈ Finset.range (m + 1), ‖iteratedDeriv l ψ t‖ ^ 2 with hS
  set SΔ : ℝ → ℝ → ℝ := fun t u ↦ ∑ l ∈ Finset.range (m + 1),
    ‖iteratedDeriv l ψ t - iteratedDeriv l ψ u‖ ^ 2 with hSΔ
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ (sq_nonneg _).trans (hμw 0 (by omega) x)
  have hcont (l : ℕ) (hl : l ∈ Finset.range (m + 1)) : Continuous (iteratedDeriv l ψ) :=
    continuous_iteratedDeriv_of_le hψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  have hSc : Continuous S := continuous_finsetSum _ fun l hl ↦ (hcont l hl).norm.pow 2
  have hSΔc : Continuous (uncurry SΔ) := continuous_finsetSum _ fun l hl ↦
    (((hcont l hl).comp continuous_fst).sub ((hcont l hl).comp continuous_snd)).norm.pow 2
  have hJm := measurable_ofReal_jumpKernel_sub δ
  have hD := ofReal_sum_le_fracDensity (δ := δ) hψ
  set c := cstLeib m with hcdef
  have hgk (k : ℕ) (hk : k ≤ m) : besselEnergy δ (iteratedDeriv k (fun x ↦ μ x * ψ x)) ≤
      ENNReal.ofReal c * (3 + K) * X := by
    set g := iteratedDeriv k (fun x ↦ μ x * ψ x) with hg
    -- the local part
    have hloc : ∫⁻ t, ‖g t‖ₑ ^ 2 ≤ ENNReal.ofReal c * X := by
      calc ∫⁻ t, ‖g t‖ₑ ^ 2 ≤ ∫⁻ t, ENNReal.ofReal c *
            (ENNReal.ofReal (w t) * fracDensity m δ ψ t) := by
            refine lintegral_mono fun t ↦ ?_
            rw [enorm_sq_eq_ofReal]
            calc ENNReal.ofReal (‖g t‖ ^ 2) ≤ ENNReal.ofReal (c * (w t * S t)) :=
                  ENNReal.ofReal_le_ofReal (norm_iteratedDeriv_mul_sq_le hk hμ hψ hμw t)
              _ = ENNReal.ofReal c * (ENNReal.ofReal (w t) * ENNReal.ofReal (S t)) := by
                  rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul (hw0 t)]
              _ ≤ _ := by
                  gcongr
                  exact le_trans le_self_add (hD t)
        _ = ENNReal.ofReal c * X := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    -- the jump part
    set F : ℝ → ℝ → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (S a * w a) *
      ENNReal.ofReal (min 1 ((a - b) ^ 2) * (1 + |a - b|) ^ (2 * N)) with hF
    have hFm : Measurable (uncurry F) := by
      show Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (S p.1 * w p.1) *
        ENNReal.ofReal (min 1 ((p.1 - p.2) ^ 2) * (1 + |p.1 - p.2|) ^ (2 * N))
      exact (((hSc.comp continuous_fst).mul
        (hwc.comp continuous_fst)).measurable.ennreal_ofReal).mul
        ((Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          min 1 ((p.1 - p.2) ^ 2) * (1 + |p.1 - p.2|) ^ (2 * N)))).ennreal_ofReal
    have hAm : Measurable (uncurry fun t u ↦ ENNReal.ofReal (w t) *
        (ENNReal.ofReal (SΔ t u) * ENNReal.ofReal (jumpKernel δ (t - u)))) :=
      (hwc.comp continuous_fst).measurable.ennreal_ofReal.mul
        (hSΔc.measurable.ennreal_ofReal.mul hJm)
    have hpt (t u : ℝ) : ‖g t - g u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u)) ≤
        ENNReal.ofReal c * (ENNReal.ofReal (w t) * (ENNReal.ofReal (SΔ t u) *
          ENNReal.ofReal (jumpKernel δ (t - u))) +
          F u t * ENNReal.ofReal (jumpKernel δ (t - u))) := by
      have h := norm_iteratedDeriv_mul_sub_sq_le hk hμ hψ hμw hw t u
      have e : min 1 ((t - u) ^ 2) * (1 + |t - u|) ^ (2 * N) * w u * S u =
          S u * w u * (min 1 ((u - t) ^ 2) * (1 + |u - t|) ^ (2 * N)) := by
        rw [show (u - t) ^ 2 = (t - u) ^ 2 by ring, abs_sub_comm]; ring
      rw [e] at h
      have hMx : 0 ≤ min 1 ((u - t) ^ 2) * (1 + |u - t|) ^ (2 * N) :=
        mul_nonneg (le_min zero_le_one (sq_nonneg _)) (by positivity)
      rw [enorm_sq_eq_ofReal]
      calc ENNReal.ofReal (‖g t - g u‖ ^ 2) * ENNReal.ofReal (jumpKernel δ (t - u))
          ≤ ENNReal.ofReal (c * (w t * SΔ t u + S u * w u *
              (min 1 ((u - t) ^ 2) * (1 + |u - t|) ^ (2 * N)))) *
            ENNReal.ofReal (jumpKernel δ (t - u)) := by
            gcongr
        _ = _ := by
            rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_add (mul_nonneg (hw0 t)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg (mul_nonneg
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hw0 u)) hMx),
              ENNReal.ofReal_mul (hw0 t), ENNReal.ofReal_mul (mul_nonneg
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hw0 u))]
            simp only [hF]
            rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            ring
    have hA : ∫⁻ t, ∫⁻ u, ENNReal.ofReal (w t) * (ENNReal.ofReal (SΔ t u) *
        ENNReal.ofReal (jumpKernel δ (t - u))) ≤ 2 * X := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [hX, ← lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
      refine lintegral_mono fun t ↦ ?_
      rw [mul_left_comm]
      gcongr
      have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
      calc ∫⁻ u, ENNReal.ofReal (SΔ t u) * ENNReal.ofReal (jumpKernel δ (t - u))
          = 2 * (2⁻¹ * ∫⁻ u, ENNReal.ofReal (SΔ t u) * ENNReal.ofReal (jumpKernel δ (t - u))) := by
            rw [← mul_assoc, h2, one_mul]
        _ ≤ 2 * fracDensity m δ ψ t := by
            gcongr
            exact le_trans le_add_self (hD t)
    have hB : ∫⁻ t, ∫⁻ u, F u t * ENNReal.ofReal (jumpKernel δ (t - u)) ≤ K * X := by
      rw [lintegral_lintegral_jump_swap δ hFm]
      have hin (t : ℝ) : ∫⁻ u, F t u * ENNReal.ofReal (jumpKernel δ (t - u)) =
          ENNReal.ofReal (S t * w t) * K := by
        simp only [hF]
        simp_rw [mul_assoc]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [hK, ← lintegral_sub_left_eq_self (fun x ↦ ENNReal.ofReal
          (min 1 (x ^ 2) * (1 + |x|) ^ (2 * N) * jumpKernel δ x)) t]
        refine lintegral_congr fun u ↦ ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (le_min zero_le_one (sq_nonneg _))
          (by positivity))]
      simp_rw [hin]
      rw [lintegral_mul_const' _ _ hKt, mul_comm K]
      gcongr
      rw [hX]
      refine lintegral_mono fun t ↦ ?_
      rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
      gcongr
      exact le_trans le_self_add (hD t)
    have hjump : ∫⁻ t, ∫⁻ u, ‖g t - g u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u)) ≤
        ENNReal.ofReal c * (2 * X + K * X) := by
      calc _ ≤ ∫⁻ t, ∫⁻ u, ENNReal.ofReal c * (ENNReal.ofReal (w t) *
            (ENNReal.ofReal (SΔ t u) * ENNReal.ofReal (jumpKernel δ (t - u))) +
            F u t * ENNReal.ofReal (jumpKernel δ (t - u))) :=
            lintegral_mono fun t ↦ lintegral_mono fun u ↦ hpt t u
        _ = ENNReal.ofReal c * ((∫⁻ t, ∫⁻ u, ENNReal.ofReal (w t) *
            (ENNReal.ofReal (SΔ t u) * ENNReal.ofReal (jumpKernel δ (t - u)))) +
            ∫⁻ t, ∫⁻ u, F u t * ENNReal.ofReal (jumpKernel δ (t - u))) := by
            rw [lintegral_lintegral_const_mul _ ENNReal.ofReal_ne_top, lintegral_lintegral_add hAm]
        _ ≤ _ := by gcongr
    have h2le : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.mpr one_le_two
    calc besselEnergy δ g = (∫⁻ t, ‖g t‖ₑ ^ 2) + 2⁻¹ *
          ∫⁻ t, ∫⁻ u, ‖g t - g u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u)) := rfl
      _ ≤ ENNReal.ofReal c * X + 1 * (ENNReal.ofReal c * (2 * X + K * X)) := by
          gcongr
      _ = ENNReal.ofReal c * (3 + K) * X := by ring
  calc fracEnergy m δ (fun x ↦ μ x * ψ x)
      ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) * (ENNReal.ofReal c * (3 + K) * X) :=
        Finset.sum_le_sum fun k hk ↦ by
          gcongr
          exact hgk k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = (2 ^ m : ℝ≥0∞) * (ENNReal.ofReal c * (3 + K) * X) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose m
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc0,
          ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKt,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        ring

/-- Peetre's inequality for the weight `(1 + |x - γ|)^{2N}`. -/
private theorem one_add_abs_pow_le_mul (N : ℕ) (γ x u : ℝ) :
    (1 + |x - γ|) ^ (2 * N) ≤ (1 + |u - γ|) ^ (2 * N) * (1 + |x - u|) ^ (2 * N) := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  nlinarith [abs_sub_le x u γ, abs_nonneg (u - γ), abs_nonneg (x - u),
    mul_nonneg (abs_nonneg (u - γ)) (abs_nonneg (x - u))]

/-- The weighted multiplier bound: if the derivatives of order `≤ m + 1` of `μ` satisfy
`|μ^(i)(x)|² ≤ B (1 + |x - γ|)^{2N}`, then
`fracEnergy (μ ψ) ≤ C B ∫ (1 + |t - γ|)^{2N} fracDensity ψ`, with `C` depending on `m`, `δ` and
`N` only. The local part is Leibniz's rule. In the jump part the increment of `μ^(i) ψ^(k-i)` is
`μ^(i)(t) Δψ^(k-i) + Δμ^(i) ψ^(k-i)(u)`, and
`|Δμ^(i)|² ≤ 4 B min(1, |t - u|²) (1 + |t - u|)^{2N} (1 + |u - γ|)^{2N}` by the mean value
theorem and Peetre's inequality; `lintegral_min_sq_pow_jumpKernel_lt_top` integrates it. -/
theorem fracEnergy_mul_le {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ ψ : ℝ → ℂ} {B γ : ℝ}, ContDiff ℝ (m + 1) μ →
      (∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i μ x‖ ^ 2 ≤ B * (1 + |x - γ|) ^ (2 * N)) →
      FracAdmissible m δ ψ →
      fracEnergy m δ (fun x ↦ μ x * ψ x) ≤
        ENNReal.ofReal (C * B) * ∫⁻ t, ENNReal.ofReal ((1 + |t - γ|) ^ (2 * N)) *
          fracDensity m δ ψ t := by
  obtain ⟨C, hC0, hC⟩ := fracEnergy_mul_le_weight (m := m) hδ0 hδ1 N
  refine ⟨C, hC0, fun {μ ψ B γ} hμ hμB hψ ↦ ?_⟩
  have hB : 0 ≤ B := by
    have := (sq_nonneg _).trans (hμB 0 (by omega) γ)
    simpa using this
  have hpe (x u : ℝ) : B * (1 + |x - γ|) ^ (2 * N) ≤
      B * (1 + |u - γ|) ^ (2 * N) * (1 + |x - u|) ^ (2 * N) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (one_add_abs_pow_le_mul N γ x u) hB
  refine (hC (w := fun x ↦ B * (1 + |x - γ|) ^ (2 * N)) (by fun_prop) hpe hμ hμB
    hψ.1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC0, mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [ENNReal.ofReal_mul hB, mul_assoc]

/-- The multiplier bound with the weight `min(B (1 + |t - γ|)^{2N}, B')`, for a multiplier whose
derivatives of order `≤ m + 1` are also bounded by `B'`. This weight satisfies Peetre's
inequality too, which is all the proof of `fracEnergy_mul_le` uses. -/
theorem fracEnergy_mul_le_min {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ ψ : ℝ → ℂ} {B B' γ : ℝ}, ContDiff ℝ (m + 1) μ →
      (∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i μ x‖ ^ 2 ≤ B * (1 + |x - γ|) ^ (2 * N)) →
      (∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i μ x‖ ^ 2 ≤ B') →
      FracAdmissible m δ ψ →
      fracEnergy m δ (fun x ↦ μ x * ψ x) ≤
        ENNReal.ofReal C * ∫⁻ t, ENNReal.ofReal (min (B * (1 + |t - γ|) ^ (2 * N)) B') *
          fracDensity m δ ψ t := by
  obtain ⟨C, hC0, hC⟩ := fracEnergy_mul_le_weight (m := m) hδ0 hδ1 N
  refine ⟨C, hC0, fun {μ ψ B B' γ} hμ hμB hμB' hψ ↦ ?_⟩
  have hB : 0 ≤ B := by
    have := (sq_nonneg _).trans (hμB 0 (by omega) γ)
    simpa using this
  have hB' : 0 ≤ B' := (sq_nonneg _).trans (hμB' 0 (by omega) γ)
  have hpe (x u : ℝ) : min (B * (1 + |x - γ|) ^ (2 * N)) B' ≤
      min (B * (1 + |u - γ|) ^ (2 * N)) B' * (1 + |x - u|) ^ (2 * N) := by
    have hP : 1 ≤ (1 + |x - u|) ^ (2 * N) := one_le_pow₀ (by linarith [abs_nonneg (x - u)])
    rw [min_mul_of_nonneg _ _ (by positivity)]
    refine min_le_min ?_ (le_mul_of_one_le_right hB' hP)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (one_add_abs_pow_le_mul N γ x u) hB
  exact hC (w := fun x ↦ min (B * (1 + |x - γ|) ^ (2 * N)) B') (by fun_prop) hpe hμ
    (fun i hi x ↦ le_min (hμB i hi x) (hμB' i hi x)) hψ.1

/-- Multiplying an admissible profile by a `C^{m+1}` function whose derivatives of order `≤ m + 1`
are bounded keeps it admissible (`fracEnergy_mul_le` with a constant weight). -/
theorem fracAdmissible_mul {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {μ ψ : ℝ → ℂ} {B : ℝ}
    (hμ : ContDiff ℝ (m + 1) μ) (hB : ∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i μ x‖ ≤ B)
    (hψ : FracAdmissible m δ ψ) : FracAdmissible m δ (fun x ↦ μ x * ψ x) := by
  obtain ⟨hψc, hψi, hψ2, hψE⟩ := hψ
  have hB2 : ∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i μ x‖ ^ 2 ≤ B ^ 2 := fun i hi x ↦
    pow_le_pow_left₀ (norm_nonneg _) (hB i hi x) 2
  have hgc : ContDiff ℝ m (fun x ↦ μ x * ψ x) :=
    (hμ.of_le (by exact_mod_cast Nat.le_succ m)).mul hψc
  have hSi : Integrable (fun t ↦ ∑ l ∈ Finset.range (m + 1), ‖iteratedDeriv l ψ t‖ ^ 2) :=
    integrable_finsetSum _ fun l hl ↦
      (hψ2 l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).integrable_norm_pow two_ne_zero
  refine ⟨hgc, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · have e : iteratedDeriv k (fun x ↦ μ x * ψ x) = fun x ↦ ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * iteratedDeriv i μ x * iteratedDeriv (k - i) ψ x :=
      funext (iteratedDeriv_mul_eq hk hμ hψc)
    rw [e]
    refine integrable_finsetSum _ fun i hi ↦ ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc : Continuous fun x ↦ (k.choose i : ℂ) * iteratedDeriv i μ x :=
      continuous_const.mul
        (hμ.continuous_iteratedDeriv i (by exact_mod_cast (by omega : i ≤ m + 1)))
    exact (hψi (k - i) (by omega)).bdd_mul (c := (k.choose i : ℝ) * B) hc.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hB i (by omega) x) (Nat.cast_nonneg _))
  · have hcg := continuous_iteratedDeriv_of_le hgc hk
    rw [memLp_two_iff_integrable_sq_norm hcg.aestronglyMeasurable]
    refine (hSi.const_mul (cstLeib m * B ^ 2)).mono' (hcg.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
    exact norm_iteratedDeriv_mul_sq_le (w := fun _ ↦ B ^ 2) hk hμ hψc hB2 t
  · obtain ⟨C, hC0, hC⟩ := fracEnergy_mul_le_weight (m := m) hδ0 hδ1 0
    have h := hC (w := fun _ ↦ B ^ 2) continuous_const (fun x u ↦ by simp) hμ hB2 hψc
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← fracEnergy_eq_lintegral_fracDensity hψc] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψE)) h

/-! ## Hole filling -/

/-- The tail bound with a nonnegative constant, for `0 ≤ δ < 1`. -/
private theorem exists_jumpKernel_tail_le' {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      ∫⁻ x in {x : ℝ | r ≤ |x|}, ENNReal.ofReal (jumpKernel δ x) ≤
        ENNReal.ofReal (C * Real.exp (-r / 2)) := by
  rcases h0.lt_or_eq with h0 | h0
  · obtain ⟨C, hC⟩ := jumpKernel_tail_le h0 h1
    refine ⟨max C 0, le_max_right _ _, fun r hr ↦ (hC r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · subst h0
    exact ⟨0, le_rfl, fun r _ ↦ by simp [jumpKernel_zero_left]⟩

/-- The jump kernel mass seen from a point of the shell `n < R` beyond distance `R + 1`. -/
private theorem lintegral_far_jumpKernel_le {δ CJ : ℝ}
    (htail : ∀ r : ℝ, 1 ≤ r → ∫⁻ x in {x : ℝ | r ≤ |x|}, ENNReal.ofReal (jumpKernel δ x) ≤
      ENNReal.ofReal (CJ * Real.exp (-r / 2)))
    {γ : ℝ} {R n : ℕ} (hn : n < R) {t : ℝ} (ht : |t - γ| < n + 1) :
    ∫⁻ u, {u : ℝ | (R : ℝ) + 1 ≤ |u - γ|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u *
        ENNReal.ofReal (jumpKernel δ (t - u)) ≤
      ENNReal.ofReal (CJ * Real.exp (-1 / 2) ^ (R - n)) := by
  have hnR : (n : ℝ) + 1 ≤ R := by exact_mod_cast hn
  have hr : (1 : ℝ) ≤ (R : ℝ) - n := by linarith
  have hmeas : MeasurableSet {x : ℝ | (R : ℝ) - n ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  calc _ ≤ ∫⁻ u, {x : ℝ | (R : ℝ) - n ≤ |x|}.indicator
        (fun x ↦ ENNReal.ofReal (jumpKernel δ x)) (t - u) := by
        refine lintegral_mono fun u ↦ ?_
        by_cases hu : (R : ℝ) + 1 ≤ |u - γ|
        · rw [indicator_of_mem (show u ∈ {u : ℝ | (R : ℝ) + 1 ≤ |u - γ|} from hu), one_mul,
            indicator_of_mem]
          show (R : ℝ) - n ≤ |t - u|
          have h := abs_sub_abs_le_abs_sub (u - γ) (t - γ)
          rw [show u - γ - (t - γ) = u - t by ring, abs_sub_comm u t] at h
          linarith
        · rw [indicator_of_notMem (show u ∉ {u : ℝ | (R : ℝ) + 1 ≤ |u - γ|} from hu), zero_mul]
          simp
    _ = ∫⁻ x in {x : ℝ | (R : ℝ) - n ≤ |x|}, ENNReal.ofReal (jumpKernel δ x) := by
        rw [lintegral_sub_left_eq_self ({x : ℝ | (R : ℝ) - n ≤ |x|}.indicator
          (fun x ↦ ENNReal.ofReal (jumpKernel δ x))) t, lintegral_indicator hmeas]
    _ ≤ ENNReal.ofReal (CJ * Real.exp (-((R : ℝ) - n) / 2)) := htail _ hr
    _ = _ := by
        rw [← Real.exp_nat_mul, Nat.cast_sub hn.le]
        congr 3
        ring

/-- A derivative of a function that vanishes at distance `≥ ρ` from `γ` vanishes there too. -/
private theorem iteratedDeriv_eq_zero_of_far {m : ℕ} {η : ℝ → ℂ} (hη : ContDiff ℝ (m + 1) η)
    {γ ρ : ℝ} (h0 : ∀ x, ρ ≤ |x - γ| → η x = 0) {i : ℕ} (hi : i ≤ m + 1) {t : ℝ}
    (ht : ρ ≤ |t - γ|) : iteratedDeriv i η t = 0 := by
  have hc : Continuous (iteratedDeriv i η) :=
    hη.continuous_iteratedDeriv i (by exact_mod_cast hi)
  have hZ : IsClosed {x | iteratedDeriv i η x = 0} := isClosed_eq hc continuous_const
  have hO : ∀ x, ρ < |x - γ| → iteratedDeriv i η x = 0 := by
    intro x hx
    have hev : η =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have hopen : IsOpen {y : ℝ | ρ < |y - γ|} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hx] with y hy using h0 y hy.le
    rw [hev.iteratedDeriv_eq i, iteratedDeriv_const]
    simp
  rcases le_or_gt 0 (t - γ) with h | h
  · rw [abs_of_nonneg h] at ht
    have hsub : Ioi (γ + ρ) ⊆ {x | iteratedDeriv i η x = 0} := fun x hx ↦ hO x (by
      rw [mem_Ioi] at hx; linarith [le_abs_self (x - γ)])
    have := hZ.closure_subset_iff.mpr hsub
    rw [closure_Ioi] at this
    exact this (show t ∈ Ici (γ + ρ) by rw [mem_Ici]; linarith)
  · rw [abs_of_neg h] at ht
    have hsub : Iio (γ - ρ) ⊆ {x | iteratedDeriv i η x = 0} := fun x hx ↦ hO x (by
      rw [mem_Iio] at hx; linarith [neg_abs_le (x - γ)])
    have := hZ.closure_subset_iff.mpr hsub
    rw [closure_Iio] at this
    exact this (show t ∈ Iic (γ - ρ) by rw [mem_Iic]; linarith)

/-- The density is measurable. -/
private theorem measurable_fracDensity {m : ℕ} {δ : ℝ} {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ) :
    Measurable (fracDensity m δ ψ) := by
  unfold fracDensity
  refine Finset.measurable_sum _ fun k hk ↦ ?_
  have hc := continuous_iteratedDeriv_of_le hψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  exact ((hc.measurable.eNorm.pow_const 2).add
    ((measurable_jumpIntegral hc.measurable δ).const_mul _)).const_mul _

private theorem indicator_one_le (s : Set ℝ) (x : ℝ) :
    s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤ 1 := by
  by_cases h : x ∈ s
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; simp

private theorem indicator_one_ne_top (s : Set ℝ) (x : ℝ) :
    s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le s x)

/-- Integrating against the indicator of `s` is integrating over `s`. -/
private theorem lintegral_indicator_one_mul {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) t * f t = ∫⁻ t in s, f t := by
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun t ↦ ?_
  by_cases h : t ∈ s
  · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

private theorem le_add5_1 {a b c d e : ℝ≥0∞} : a ≤ a + b + c + d + e :=
  le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))

private theorem le_add5_2 {a b c d e : ℝ≥0∞} : b ≤ a + b + c + d + e :=
  le_add_right (le_add_right (le_add_right (le_add_left le_rfl)))

private theorem le_add5_3 {a b c d e : ℝ≥0∞} : c ≤ a + b + c + d + e :=
  le_add_right (le_add_right (le_add_left le_rfl))

private theorem le_add5_4 {a b c d e : ℝ≥0∞} : d ≤ a + b + c + d + e :=
  le_add_right (le_add_left le_rfl)

private theorem le_add5_5 {a b c d e : ℝ≥0∞} : e ≤ a + b + c + d + e :=
  le_add_left le_rfl

/-- The hole-filling step with explicit constants. -/
private theorem fracEnergy_cutoff_hole_core {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {B CJ : ℝ}
    (htail : ∀ r : ℝ, 1 ≤ r → ∫⁻ x in {x : ℝ | r ≤ |x|}, ENNReal.ofReal (jumpKernel δ x) ≤
      ENNReal.ofReal (CJ * Real.exp (-r / 2)))
    (γ : ℝ) (R : ℕ) {η ψ : ℝ → ℂ} (hη : ContDiff ℝ (m + 1) η)
    (hηB : ∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i η x‖ ≤ B)
    (h1 : ∀ x, |x - γ| ≤ R → η x = 1) (h0 : ∀ x, (R : ℝ) + 1 ≤ |x - γ| → η x = 0)
    (hψ : ContDiff ℝ m ψ) :
    fracEnergy m δ (fun x ↦ η x * ψ x) + fracTail m δ ψ γ ((R : ℝ) + 1) ≤
      fracEnergy m δ ψ + (ENNReal.ofReal (2 ^ m * (cstLeib m * B ^ 2 *
          (3 + (∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2) * jumpKernel δ x)).toReal))) *
          fracShell m δ ψ γ R +
        ∑ n ∈ Finset.range R, ENNReal.ofReal (CJ * Real.exp (-1 / 2) ^ (R - n)) *
          fracShell m δ ψ γ n) := by
  -- Notation.
  set K₀ := ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2) * jumpKernel δ x) with hK₀
  have hK₀t : K₀ ≠ ⊤ := by
    have h := lintegral_min_sq_pow_jumpKernel_lt_top hδ0 hδ1 0
    simp only [pow_zero, mul_one] at h
    exact h.ne
  set c := cstLeib m with hc
  have hc0 : 0 ≤ c := cstLeib_nonneg m
  set cB : ℝ≥0∞ := ENNReal.ofReal (c * B ^ 2) with hcB
  set D := fracDensity m δ ψ with hDdef
  set Ns : Set ℝ := {t | |t - γ| < R} with hNs
  set As : Set ℝ := {t | (R : ℝ) ≤ |t - γ| ∧ |t - γ| < R + 1} with hAs
  set Fs : Set ℝ := {t | (R : ℝ) + 1 ≤ |t - γ|} with hFs
  have hcontγ : Continuous fun t : ℝ ↦ |t - γ| := by fun_prop
  have hNm : MeasurableSet Ns := measurableSet_lt hcontγ.measurable measurable_const
  have hAm : MeasurableSet As :=
    (measurableSet_le measurable_const hcontγ.measurable).inter
      (measurableSet_lt hcontγ.measurable measurable_const)
  have hFm : MeasurableSet Fs := measurableSet_le measurable_const hcontγ.measurable
  set iN := Ns.indicator (fun _ ↦ (1 : ℝ≥0∞)) with hiN
  set iA := As.indicator (fun _ ↦ (1 : ℝ≥0∞)) with hiA
  set iF := Fs.indicator (fun _ ↦ (1 : ℝ≥0∞)) with hiF
  have hiNm : Measurable iN := measurable_const.indicator hNm
  have hiAm : Measurable iA := measurable_const.indicator hAm
  have hiFm : Measurable iF := measurable_const.indicator hFm
  set S : ℝ → ℝ := fun t ↦ ∑ l ∈ Finset.range (m + 1), ‖iteratedDeriv l ψ t‖ ^ 2 with hS
  set SΔ : ℝ → ℝ → ℝ := fun t u ↦ ∑ l ∈ Finset.range (m + 1),
    ‖iteratedDeriv l ψ t - iteratedDeriv l ψ u‖ ^ 2 with hSΔ
  have hS0 : ∀ t, 0 ≤ S t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSΔ0 : ∀ t u, 0 ≤ SΔ t u := fun t u ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSΔs : ∀ t u, SΔ t u = SΔ u t := fun t u ↦
    Finset.sum_congr rfl fun l _ ↦ by rw [norm_sub_rev]
  have hcont (l : ℕ) (hl : l ≤ m) : Continuous (iteratedDeriv l ψ) :=
    continuous_iteratedDeriv_of_le hψ hl
  have hSc : Continuous S := continuous_finsetSum _ fun l hl ↦
    (hcont l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).norm.pow 2
  have hSΔc : Continuous (uncurry SΔ) := continuous_finsetSum _ fun l hl ↦
    (((hcont l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).comp continuous_fst).sub
      ((hcont l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).comp continuous_snd)).norm.pow 2
  have hJm := measurable_ofReal_jumpKernel_sub δ
  have hD := ofReal_sum_le_fracDensity (δ := δ) hψ
  have hB2 : ∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i η x‖ ^ 2 ≤ (fun _ ↦ B ^ 2) x := fun i hi x ↦
    pow_le_pow_left₀ (norm_nonneg _) (hηB i hi x) 2
  -- The product near and far from `γ`.
  have hgN (k : ℕ) {t : ℝ} (ht : t ∈ Ns) :
      iteratedDeriv k (fun x ↦ η x * ψ x) t = iteratedDeriv k ψ t := by
    have hev : (fun x ↦ η x * ψ x) =ᶠ[𝓝 t] ψ := by
      have hopen : IsOpen Ns := isOpen_lt hcontγ continuous_const
      filter_upwards [hopen.mem_nhds ht] with y hy
      rw [h1 y (le_of_lt hy), one_mul]
    exact hev.iteratedDeriv_eq k
  have hgF (k : ℕ) (hk : k ≤ m) {t : ℝ} (ht : t ∈ Fs) :
      iteratedDeriv k (fun x ↦ η x * ψ x) t = 0 := by
    rw [iteratedDeriv_mul_eq hk hη hψ t]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedDeriv_eq_zero_of_far hη h0 (by omega : i ≤ m + 1) ht]
    ring
  have hreg (t : ℝ) : t ∈ Ns ∨ t ∈ As ∨ t ∈ Fs := by
    simp only [hNs, hAs, hFs, mem_ofPred_eq]
    by_cases h : |t - γ| < R
    · exact Or.inl h
    · by_cases h' : |t - γ| < R + 1
      · exact Or.inr (Or.inl ⟨le_of_not_gt h, h'⟩)
      · exact Or.inr (Or.inr (le_of_not_gt h'))
  -- The weight of the far region seen from the near region.
  set wF : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ u, iF u * ENNReal.ofReal (jumpKernel δ (t - u)) with hwF
  have hwFm : Measurable wF :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦
      iF p.2 * ENNReal.ofReal (jumpKernel δ (p.1 - p.2))) ((hiFm.comp measurable_snd).mul hJm)
  set G : ℝ → ℝ → ℝ≥0∞ := fun a b ↦ iA a * (cB * (ENNReal.ofReal (SΔ a b) +
    ENNReal.ofReal (min 1 ((a - b) ^ 2)) * ENNReal.ofReal (S a))) with hG
  have hGm : Measurable (uncurry G) := by
    show Measurable fun p : ℝ × ℝ ↦ iA p.1 * (cB * (ENNReal.ofReal (SΔ p.1 p.2) +
      ENNReal.ofReal (min 1 ((p.1 - p.2) ^ 2)) * ENNReal.ofReal (S p.1)))
    exact (hiAm.comp measurable_fst).mul (measurable_const.mul
      (hSΔc.measurable.ennreal_ofReal.add
        ((Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          min 1 ((p.1 - p.2) ^ 2))).ennreal_ofReal.mul
          (hSc.comp continuous_fst).measurable.ennreal_ofReal)))
  -- Per order `k`.
  have hk_bound (k : ℕ) (hk : k ≤ m) :
      besselEnergy δ (iteratedDeriv k (fun x ↦ η x * ψ x)) ≤
        (∫⁻ t, iN t * (‖iteratedDeriv k ψ t‖ₑ ^ 2 + 2⁻¹ * ∫⁻ u,
          ‖iteratedDeriv k ψ t - iteratedDeriv k ψ u‖ₑ ^ 2 *
            ENNReal.ofReal (jumpKernel δ (t - u)))) +
        cB * (3 + K₀) * (∫⁻ t, iA t * D t) +
        ∫⁻ t, iN t * ‖iteratedDeriv k ψ t‖ₑ ^ 2 * wF t := by
    set g := iteratedDeriv k (fun x ↦ η x * ψ x) with hg
    set ψk := iteratedDeriv k ψ with hψk
    have hψkc : Continuous ψk := hcont k hk
    have hPJ := norm_iteratedDeriv_mul_sub_sq_le (N := 0) (w := fun _ ↦ B ^ 2) hk hη hψ hB2
      (fun x u ↦ by simp)
    simp only [mul_zero, pow_zero, mul_one] at hPJ
    have hPJe (t u : ℝ) : ‖g t - g u‖ₑ ^ 2 ≤ cB * (ENNReal.ofReal (SΔ t u) +
        ENNReal.ofReal (min 1 ((t - u) ^ 2)) * ENNReal.ofReal (S u)) := by
      rw [enorm_sq_eq_ofReal, hcB, ← ENNReal.ofReal_mul (le_min zero_le_one (sq_nonneg _)),
        ← ENNReal.ofReal_add (hSΔ0 t u) (mul_nonneg (le_min zero_le_one (sq_nonneg _)) (hS0 u)),
        ← ENNReal.ofReal_mul (mul_nonneg hc0 (sq_nonneg B))]
      refine ENNReal.ofReal_le_ofReal ((hPJ t u).trans (le_of_eq ?_))
      ring
    -- The pointwise jump bound.
    have hjpt (t u : ℝ) : ‖g t - g u‖ₑ ^ 2 ≤
        iN t * iN u * ‖ψk t - ψk u‖ₑ ^ 2 + G t u + G u t + iN t * iF u * ‖ψk t‖ₑ ^ 2 +
          iN u * iF t * ‖ψk u‖ₑ ^ 2 := by
      by_cases htA : t ∈ As
      · refine le_trans ?_ le_add5_2
        simp only [hG, hiA, indicator_of_mem htA, one_mul]
        rw [← eNorm_neg, neg_sub, hSΔs t u, show (t - u) ^ 2 = (u - t) ^ 2 by ring]
        exact hPJe u t
      by_cases huA : u ∈ As
      · refine le_trans ?_ le_add5_3
        simp only [hG, hiA, indicator_of_mem huA, one_mul]
        rw [hSΔs u t, show (u - t) ^ 2 = (t - u) ^ 2 by ring]
        exact hPJe t u
      rcases hreg t with htN | htA' | htF
      · rcases hreg u with huN | huA' | huF
        · refine le_trans ?_ le_add5_1
          simp only [hiN, indicator_of_mem htN, indicator_of_mem huN, one_mul, hg]
          rw [hgN k htN, hgN k huN]
        · exact absurd huA' huA
        · refine le_trans ?_ le_add5_4
          simp only [hiN, hiF, indicator_of_mem htN, indicator_of_mem huF, one_mul, hg]
          rw [hgN k htN, hgF k hk huF, sub_zero]
      · exact absurd htA' htA
      · rcases hreg u with huN | huA' | huF
        · refine le_trans ?_ le_add5_5
          simp only [hiN, hiF, indicator_of_mem htF, indicator_of_mem huN, one_mul, hg]
          rw [hgF k hk htF, hgN k huN, zero_sub, eNorm_neg]
        · exact absurd huA' huA
        · simp only [hg]
          rw [hgF k hk htF, hgF k hk huF, sub_zero]
          simp
    -- The pointwise local bound.
    have hlpt (t : ℝ) : ‖g t‖ₑ ^ 2 ≤ iN t * ‖ψk t‖ₑ ^ 2 + iA t * (cB * ENNReal.ofReal (S t)) := by
      rcases hreg t with htN | htA | htF
      · refine le_add_right (le_of_eq ?_)
        simp only [hiN, indicator_of_mem htN, one_mul, hg]
        rw [hgN k htN]
      · refine le_add_left ?_
        simp only [hiA, indicator_of_mem htA, one_mul]
        rw [enorm_sq_eq_ofReal, hcB, ← ENNReal.ofReal_mul (mul_nonneg hc0 (sq_nonneg B))]
        refine ENNReal.ofReal_le_ofReal ((norm_iteratedDeriv_mul_sq_le (w := fun _ ↦ B ^ 2)
          hk hη hψ hB2 t).trans (le_of_eq ?_))
        ring
      · simp only [hg]
        rw [hgF k hk htF]
        simp
    -- Measurability of the pieces.
    have hψkm : Measurable fun t ↦ ‖ψk t‖ₑ ^ 2 := hψkc.measurable.eNorm.pow_const 2
    have m1 : Measurable (uncurry fun t u ↦ iN t * iN u * ‖ψk t - ψk u‖ₑ ^ 2 *
        ENNReal.ofReal (jumpKernel δ (t - u))) :=
      (((hiNm.comp measurable_fst).mul (hiNm.comp measurable_snd)).mul
        (((hψkc.comp continuous_fst).sub (hψkc.comp continuous_snd)).measurable.eNorm.pow_const
          2)).mul hJm
    have m2 : Measurable (uncurry fun t u ↦ G t u * ENNReal.ofReal (jumpKernel δ (t - u))) :=
      hGm.mul hJm
    have m3 : Measurable (uncurry fun t u ↦ G u t * ENNReal.ofReal (jumpKernel δ (t - u))) :=
      (hGm.comp measurable_swap).mul hJm
    have mH : Measurable (uncurry fun a b ↦ iN a * iF b * ‖ψk a‖ₑ ^ 2) :=
      ((hiNm.comp measurable_fst).mul (hiFm.comp measurable_snd)).mul
        (hψkm.comp measurable_fst)
    have m4 : Measurable (uncurry fun t u ↦ iN t * iF u * ‖ψk t‖ₑ ^ 2 *
        ENNReal.ofReal (jumpKernel δ (t - u))) := mH.mul hJm
    -- Integrate the jump bound.
    have hJ : ∫⁻ t, ∫⁻ u, ‖g t - g u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u)) ≤
        (∫⁻ t, iN t * ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u))) +
          2 * (∫⁻ t, ∫⁻ u, G t u * ENNReal.ofReal (jumpKernel δ (t - u))) +
          2 * ∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2 * wF t := by
      calc _ ≤ ∫⁻ t, ∫⁻ u, (iN t * iN u * ‖ψk t - ψk u‖ₑ ^ 2 *
              ENNReal.ofReal (jumpKernel δ (t - u)) +
            G t u * ENNReal.ofReal (jumpKernel δ (t - u)) +
            G u t * ENNReal.ofReal (jumpKernel δ (t - u)) +
            iN t * iF u * ‖ψk t‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u)) +
            iN u * iF t * ‖ψk u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u))) := by
            refine lintegral_mono fun t ↦ lintegral_mono fun u ↦ ?_
            have := mul_le_mul_left (hjpt t u) (ENNReal.ofReal (jumpKernel δ (t - u)))
            simpa only [add_mul] using this
        _ = (∫⁻ t, ∫⁻ u, iN t * iN u * ‖ψk t - ψk u‖ₑ ^ 2 *
              ENNReal.ofReal (jumpKernel δ (t - u))) +
            (∫⁻ t, ∫⁻ u, G t u * ENNReal.ofReal (jumpKernel δ (t - u))) +
            (∫⁻ t, ∫⁻ u, G u t * ENNReal.ofReal (jumpKernel δ (t - u))) +
            (∫⁻ t, ∫⁻ u, iN t * iF u * ‖ψk t‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u))) +
            (∫⁻ t, ∫⁻ u, iN u * iF t * ‖ψk u‖ₑ ^ 2 *
              ENNReal.ofReal (jumpKernel δ (t - u))) := by
            rw [lintegral_lintegral_add, lintegral_lintegral_add, lintegral_lintegral_add,
              lintegral_lintegral_add]
            all_goals first | exact m1 | exact m1.add m2 | exact (m1.add m2).add m3 |
              exact ((m1.add m2).add m3).add m4
        _ ≤ _ := by
            rw [lintegral_lintegral_jump_swap δ hGm,
              lintegral_lintegral_jump_swap δ (F := fun a b ↦ iN a * iF b * ‖ψk a‖ₑ ^ 2) mH]
            have e1 : ∫⁻ t, ∫⁻ u, iN t * iN u * ‖ψk t - ψk u‖ₑ ^ 2 *
                ENNReal.ofReal (jumpKernel δ (t - u)) ≤
                ∫⁻ t, iN t * ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u)) := by
              refine lintegral_mono fun t ↦ ?_
              rw [← lintegral_const_mul' _ _ (indicator_one_ne_top _ _)]
              refine lintegral_mono fun u ↦ ?_
              calc iN t * iN u * ‖ψk t - ψk u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u))
                  ≤ iN t * 1 * ‖ψk t - ψk u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u)) := by
                    gcongr
                    exact indicator_one_le _ _
                _ = _ := by ring
            have e4 : ∫⁻ t, ∫⁻ u, iN t * iF u * ‖ψk t‖ₑ ^ 2 *
                ENNReal.ofReal (jumpKernel δ (t - u)) = ∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2 * wF t := by
              refine lintegral_congr fun t ↦ ?_
              rw [hwF, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (indicator_one_ne_top _ _)
                (ENNReal.pow_ne_top eNorm_ne_top))]
              exact lintegral_congr fun u ↦ by ring
            rw [e4]
            calc _ ≤ (∫⁻ t, iN t * ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 *
                    ENNReal.ofReal (jumpKernel δ (t - u))) +
                  (∫⁻ t, ∫⁻ u, G t u * ENNReal.ofReal (jumpKernel δ (t - u))) +
                  (∫⁻ t, ∫⁻ u, G t u * ENNReal.ofReal (jumpKernel δ (t - u))) +
                  (∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2 * wF t) + (∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2 * wF t) :=
                  add_le_add (add_le_add (add_le_add (add_le_add e1 le_rfl) le_rfl) le_rfl) le_rfl
              _ = _ := by ring
    -- Integrate the `G` term.
    have hGint : ∫⁻ t, ∫⁻ u, G t u * ENNReal.ofReal (jumpKernel δ (t - u)) ≤
        cB * (2 + K₀) * ∫⁻ t, iA t * D t := by
      have hin (t : ℝ) : ∫⁻ u, G t u * ENNReal.ofReal (jumpKernel δ (t - u)) =
          iA t * (cB * ((∫⁻ u, ENNReal.ofReal (SΔ t u) * ENNReal.ofReal (jumpKernel δ (t - u))) +
            ENNReal.ofReal (S t) * K₀)) := by
        have hm1 : Measurable fun u ↦ ENNReal.ofReal (SΔ t u) *
            ENNReal.ofReal (jumpKernel δ (t - u)) :=
          (hSΔc.comp (Continuous.prodMk_right t)).measurable.ennreal_ofReal.mul
            ((measurable_jumpKernel δ).comp (measurable_const.sub measurable_id)).ennreal_ofReal
        have hK (t : ℝ) : ∫⁻ u, ENNReal.ofReal (min 1 ((t - u) ^ 2)) *
            ENNReal.ofReal (jumpKernel δ (t - u)) = K₀ := by
          rw [hK₀, ← lintegral_sub_left_eq_self (fun x ↦ ENNReal.ofReal
            (min 1 (x ^ 2) * jumpKernel δ x)) t]
          refine lintegral_congr fun u ↦ ?_
          rw [ENNReal.ofReal_mul (le_min zero_le_one (sq_nonneg _))]
        calc ∫⁻ u, G t u * ENNReal.ofReal (jumpKernel δ (t - u))
            = ∫⁻ u, iA t * cB * (ENNReal.ofReal (SΔ t u) * ENNReal.ofReal (jumpKernel δ (t - u)) +
                ENNReal.ofReal (S t) * (ENNReal.ofReal (min 1 ((t - u) ^ 2)) *
                  ENNReal.ofReal (jumpKernel δ (t - u)))) := by
              refine lintegral_congr fun u ↦ ?_
              simp only [hG]
              ring
          _ = _ := by
              rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (indicator_one_ne_top _ _)
                ENNReal.ofReal_ne_top), lintegral_add_left hm1,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK t]
              ring
      simp_rw [hin]
      have hne : cB * (2 + K₀) ≠ ⊤ := ENNReal.mul_ne_top (by rw [hcB]; exact ENNReal.ofReal_ne_top)
        (ENNReal.add_ne_top.mpr ⟨by simp, hK₀t⟩)
      rw [← lintegral_const_mul' (cB * (2 + K₀)) _ hne]
      refine lintegral_mono fun t ↦ ?_
      have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
      have hJt : ∫⁻ u, ENNReal.ofReal (SΔ t u) * ENNReal.ofReal (jumpKernel δ (t - u)) ≤
          2 * D t := by
        calc _ = 2 * (2⁻¹ * ∫⁻ u, ENNReal.ofReal (SΔ t u) *
              ENNReal.ofReal (jumpKernel δ (t - u))) := by rw [← mul_assoc, h2, one_mul]
          _ ≤ 2 * D t := by
              gcongr
              exact le_trans le_add_self (hD t)
      have hSt : ENNReal.ofReal (S t) ≤ D t := le_trans le_self_add (hD t)
      calc iA t * (cB * ((∫⁻ u, ENNReal.ofReal (SΔ t u) * ENNReal.ofReal (jumpKernel δ (t - u))) +
            ENNReal.ofReal (S t) * K₀))
          ≤ iA t * (cB * (2 * D t + D t * K₀)) := by gcongr
        _ = cB * (2 + K₀) * (iA t * D t) := by ring
    -- Assemble.
    have hloc : ∫⁻ t, ‖g t‖ₑ ^ 2 ≤ (∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2) + cB * ∫⁻ t, iA t * D t := by
      calc ∫⁻ t, ‖g t‖ₑ ^ 2 ≤ ∫⁻ t, (iN t * ‖ψk t‖ₑ ^ 2 + iA t * (cB * ENNReal.ofReal (S t))) :=
            lintegral_mono hlpt
        _ = (∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2) + ∫⁻ t, iA t * (cB * ENNReal.ofReal (S t)) :=
            lintegral_add_left (hiNm.mul hψkm) _
        _ ≤ _ := by
            refine add_le_add le_rfl ?_
            rw [← lintegral_const_mul' _ _ (by rw [hcB]; exact ENNReal.ofReal_ne_top)]
            refine lintegral_mono fun t ↦ ?_
            calc iA t * (cB * ENNReal.ofReal (S t)) ≤ iA t * (cB * D t) := by
                  gcongr
                  exact le_trans le_self_add (hD t)
              _ = cB * (iA t * D t) := by ring
    have hjm : Measurable fun t ↦ ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 *
        ENNReal.ofReal (jumpKernel δ (t - u)) := measurable_jumpIntegral hψkc.measurable δ
    have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    calc besselEnergy δ g = (∫⁻ t, ‖g t‖ₑ ^ 2) + 2⁻¹ *
          ∫⁻ t, ∫⁻ u, ‖g t - g u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u)) := rfl
      _ ≤ ((∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2) + cB * ∫⁻ t, iA t * D t) + 2⁻¹ *
          ((∫⁻ t, iN t * ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u))) +
            2 * (cB * (2 + K₀) * ∫⁻ t, iA t * D t) +
            2 * ∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2 * wF t) := by
          exact add_le_add hloc (mul_le_mul_right (hJ.trans (add_le_add (add_le_add le_rfl
            (mul_le_mul_right hGint 2)) le_rfl)) _)
      _ = ((∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2) + cB * ∫⁻ t, iA t * D t) + (2⁻¹ *
            (∫⁻ t, iN t * ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u))) +
            (2⁻¹ * 2) * (cB * (2 + K₀) * ∫⁻ t, iA t * D t) +
            (2⁻¹ * 2) * ∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2 * wF t) := by ring
      _ = ((∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2) + 2⁻¹ *
            ∫⁻ t, iN t * ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel δ (t - u))) +
          cB * (3 + K₀) * (∫⁻ t, iA t * D t) + ∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2 * wF t := by
          rw [h2, one_mul, one_mul]
          ring
      _ = _ := by
          congr 2
          symm
          calc ∫⁻ t, iN t * (‖ψk t‖ₑ ^ 2 + 2⁻¹ * ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 *
                ENNReal.ofReal (jumpKernel δ (t - u)))
              = ∫⁻ t, (iN t * ‖ψk t‖ₑ ^ 2 + 2⁻¹ * (iN t * ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 *
                ENNReal.ofReal (jumpKernel δ (t - u)))) := lintegral_congr fun t ↦ by ring
            _ = (∫⁻ t, iN t * ‖ψk t‖ₑ ^ 2) + ∫⁻ t, 2⁻¹ * (iN t * ∫⁻ u, ‖ψk t - ψk u‖ₑ ^ 2 *
                ENNReal.ofReal (jumpKernel δ (t - u))) := lintegral_add_left (hiNm.mul hψkm) _
            _ = _ := by rw [lintegral_const_mul' _ _ (by simp)]
  -- Sum over the orders.
  have hcontk (k : ℕ) (hk : k ∈ Finset.range (m + 1)) : Continuous (iteratedDeriv k ψ) :=
    hcont k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hDm : Measurable D := measurable_fracDensity hψ
  have hDsum (t : ℝ) : ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ≥0∞) * ‖iteratedDeriv k ψ t‖ₑ ^ 2 ≤ D t := by
    rw [hDdef, fracDensity]
    gcongr with k hk
    exact le_self_add
  have hP : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) *
      (∫⁻ t, iN t * (‖iteratedDeriv k ψ t‖ₑ ^ 2 + 2⁻¹ * ∫⁻ u,
        ‖iteratedDeriv k ψ t - iteratedDeriv k ψ u‖ₑ ^ 2 *
          ENNReal.ofReal (jumpKernel δ (t - u)))) = ∫⁻ t, iN t * D t := by
    simp_rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    rw [← lintegral_finsetSum _ fun k hk ↦ ?_]
    · refine lintegral_congr fun t ↦ ?_
      rw [hDdef, fracDensity, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · exact (hiNm.mul (((hcontk k hk).measurable.eNorm.pow_const 2).add
        ((measurable_jumpIntegral (hcontk k hk).measurable δ).const_mul _))).const_mul _
  have hH : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) *
      (∫⁻ t, iN t * ‖iteratedDeriv k ψ t‖ₑ ^ 2 * wF t) ≤ ∫⁻ t, iN t * D t * wF t := by
    simp_rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    rw [← lintegral_finsetSum _ fun k hk ↦ ?_]
    · refine lintegral_mono fun t ↦ ?_
      calc ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) *
            (iN t * ‖iteratedDeriv k ψ t‖ₑ ^ 2 * wF t)
          = iN t * (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) *
            ‖iteratedDeriv k ψ t‖ₑ ^ 2) * wF t := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ iN t * D t * wF t := by gcongr; exact hDsum t
    · exact (((hiNm.mul ((hcontk k hk).measurable.eNorm.pow_const 2)).mul hwFm)).const_mul _
  have hchoose : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  have hE : fracEnergy m δ (fun x ↦ η x * ψ x) ≤ (∫⁻ t, iN t * D t) +
      (2 ^ m : ℝ≥0∞) * (cB * (3 + K₀) * (∫⁻ t, iA t * D t)) + ∫⁻ t, iN t * D t * wF t := by
    calc fracEnergy m δ (fun x ↦ η x * ψ x)
        ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) *
            ((∫⁻ t, iN t * (‖iteratedDeriv k ψ t‖ₑ ^ 2 + 2⁻¹ * ∫⁻ u,
              ‖iteratedDeriv k ψ t - iteratedDeriv k ψ u‖ₑ ^ 2 *
                ENNReal.ofReal (jumpKernel δ (t - u)))) +
            cB * (3 + K₀) * (∫⁻ t, iA t * D t) +
            ∫⁻ t, iN t * ‖iteratedDeriv k ψ t‖ₑ ^ 2 * wF t) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_right
            (hk_bound k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) _
      _ = (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) *
            (∫⁻ t, iN t * (‖iteratedDeriv k ψ t‖ₑ ^ 2 + 2⁻¹ * ∫⁻ u,
              ‖iteratedDeriv k ψ t - iteratedDeriv k ψ u‖ₑ ^ 2 *
                ENNReal.ofReal (jumpKernel δ (t - u))))) +
          (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞)) *
            (cB * (3 + K₀) * (∫⁻ t, iA t * D t)) +
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ≥0∞) *
            (∫⁻ t, iN t * ‖iteratedDeriv k ψ t‖ₑ ^ 2 * wF t) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ _ := by
          rw [hP, hchoose]
          exact add_le_add le_rfl hH
  -- The near region against the far region, shell by shell.
  have hshm (n : ℕ) : MeasurableSet {t : ℝ | (n : ℝ) ≤ |t - γ| ∧ |t - γ| < n + 1} :=
    (measurableSet_le measurable_const hcontγ.measurable).inter
      (measurableSet_lt hcontγ.measurable measurable_const)
  have hNF : ∫⁻ t, iN t * D t * wF t ≤ ∑ n ∈ Finset.range R,
      ENNReal.ofReal (CJ * Real.exp (-1 / 2) ^ (R - n)) * fracShell m δ ψ γ n := by
    have hpt (t : ℝ) : iN t * D t * wF t ≤ ∑ n ∈ Finset.range R,
        ENNReal.ofReal (CJ * Real.exp (-1 / 2) ^ (R - n)) *
          ({t : ℝ | (n : ℝ) ≤ |t - γ| ∧ |t - γ| < n + 1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
            D t) := by
      by_cases ht : t ∈ Ns
      · have ht' : |t - γ| < R := ht
        set n₀ := ⌊|t - γ|⌋₊ with hn₀
        have hn₀R : n₀ < R := (Nat.floor_lt (abs_nonneg _)).mpr ht'
        have hlt : |t - γ| < n₀ + 1 := Nat.lt_floor_add_one _
        have hmem : t ∈ {t : ℝ | (n₀ : ℝ) ≤ |t - γ| ∧ |t - γ| < n₀ + 1} :=
          ⟨Nat.floor_le (abs_nonneg _), hlt⟩
        have hw : wF t ≤ ENNReal.ofReal (CJ * Real.exp (-1 / 2) ^ (R - n₀)) :=
          lintegral_far_jumpKernel_le htail hn₀R hlt
        calc iN t * D t * wF t = D t * wF t := by rw [hiN, indicator_of_mem ht, one_mul]
          _ ≤ D t * ENNReal.ofReal (CJ * Real.exp (-1 / 2) ^ (R - n₀)) := by gcongr
          _ = ENNReal.ofReal (CJ * Real.exp (-1 / 2) ^ (R - n₀)) *
              ({t : ℝ | (n₀ : ℝ) ≤ |t - γ| ∧ |t - γ| < n₀ + 1}.indicator
                (fun _ ↦ (1 : ℝ≥0∞)) t * D t) := by rw [indicator_of_mem hmem, one_mul, mul_comm]
          _ ≤ _ := Finset.single_le_sum (f := fun n ↦ ENNReal.ofReal
              (CJ * Real.exp (-1 / 2) ^ (R - n)) *
              ({t : ℝ | (n : ℝ) ≤ |t - γ| ∧ |t - γ| < n + 1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
                D t)) (fun n _ ↦ by simp) (Finset.mem_range.mpr hn₀R)
      · rw [hiN, indicator_of_notMem ht, zero_mul, zero_mul]
        simp
    calc _ ≤ ∫⁻ t, ∑ n ∈ Finset.range R, ENNReal.ofReal (CJ * Real.exp (-1 / 2) ^ (R - n)) *
          ({t : ℝ | (n : ℝ) ≤ |t - γ| ∧ |t - γ| < n + 1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
            D t) := lintegral_mono hpt
      _ = _ := by
          rw [lintegral_finsetSum _ fun n _ ↦ ?_]
          · refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_indicator_one_mul (hshm n), fracShell]
          · exact ((measurable_const.indicator (hshm n)).mul hDm).const_mul _
  -- The tail.
  have hT : (∫⁻ t, iN t * D t) + fracTail m δ ψ γ ((R : ℝ) + 1) ≤ fracEnergy m δ ψ := by
    have hdisj : Disjoint Ns Fs := Set.disjoint_left.mpr fun t htN htF ↦ by
      have h1' : |t - γ| < R := htN
      have h2' : (R : ℝ) + 1 ≤ |t - γ| := htF
      linarith
    rw [lintegral_indicator_one_mul hNm, fracTail, fracEnergy_eq_lintegral_fracDensity hψ,
      ← lintegral_union hFm hdisj]
    exact setLIntegral_le_lintegral _ _
  have hA : ∫⁻ t, iA t * D t = fracShell m δ ψ γ R := by
    rw [lintegral_indicator_one_mul hAm, fracShell]
  have hconst : (2 ^ m : ℝ≥0∞) * (cB * (3 + K₀)) = ENNReal.ofReal (2 ^ m * (cstLeib m * B ^ 2 *
      (3 + K₀.toReal))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK₀t,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, hcB, hc]
  calc fracEnergy m δ (fun x ↦ η x * ψ x) + fracTail m δ ψ γ ((R : ℝ) + 1)
      ≤ ((∫⁻ t, iN t * D t) + (2 ^ m : ℝ≥0∞) * (cB * (3 + K₀) * (∫⁻ t, iA t * D t)) +
          ∫⁻ t, iN t * D t * wF t) + fracTail m δ ψ γ ((R : ℝ) + 1) := add_le_add hE le_rfl
    _ = ((∫⁻ t, iN t * D t) + fracTail m δ ψ γ ((R : ℝ) + 1)) +
          ((2 ^ m : ℝ≥0∞) * (cB * (3 + K₀)) * (∫⁻ t, iA t * D t) +
          ∫⁻ t, iN t * D t * wF t) := by ring
    _ ≤ _ := by
        rw [hconst, hA]
        exact add_le_add hT (add_le_add le_rfl hNF)

/-- Hole filling for the energy of order `2(m + δ)`. Let `η` be a `C^{m+1}` cut-off, `1` on
`|t - γ| ≤ R` and `0` on `|t - γ| ≥ R + 1`, with derivatives of order `≤ m + 1` bounded by `B`.
Then `fracEnergy (η ψ) + T(R + 1) ≤ fracEnergy ψ + C ∑_{n ≤ R} q^{R-n} a_n`, where `T` is the
tail and `a_n` are the shells of `ψ` at `γ`, and `C`, `q < 1` depend on `m`, `δ`, `B` only. Pairs
`(t, u)` with a point in the annulus `R ≤ |t - γ| < R + 1` cost `C a_R` (Leibniz, with the factor
`min(1, |t - u|²)` from the increments of `η`); pairs with `|t - γ| < R` and `|u - γ| ≥ R + 1`
cost, on the shell `n < R`, its energy times the mass of the jump kernel beyond `R - n`, at most
`C q^{R-n}` with `q = e^{-1/2}` (`jumpKernel_tail_le`). At `δ = 0` there are no such pairs. -/
theorem fracEnergy_cutoff_hole {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (B : ℝ) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 1 ∧ ∀ (γ : ℝ) (R : ℕ) {η ψ : ℝ → ℂ},
      ContDiff ℝ (m + 1) η → (∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i η x‖ ≤ B) →
      (∀ x, |x - γ| ≤ R → η x = 1) → (∀ x, (R : ℝ) + 1 ≤ |x - γ| → η x = 0) →
      FracAdmissible m δ ψ →
      fracEnergy m δ (fun x ↦ η x * ψ x) + fracTail m δ ψ γ ((R : ℝ) + 1) ≤
        fracEnergy m δ ψ + ENNReal.ofReal C *
          ∑ n ∈ Finset.range (R + 1), ENNReal.ofReal (q ^ (R - n)) * fracShell m δ ψ γ n := by
  obtain ⟨CJ, hCJ, htail⟩ := exists_jumpKernel_tail_le' hδ0 hδ1
  set C₁ := 2 ^ m * (cstLeib m * B ^ 2 *
    (3 + (∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2) * jumpKernel δ x)).toReal)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by have := cstLeib_nonneg m; positivity
  refine ⟨max C₁ CJ, Real.exp (-1 / 2), hC₁0.trans (le_max_left _ _), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by norm_num), fun γ R η ψ hη hηB h1 h0 hψ ↦ ?_⟩
  refine (fracEnergy_cutoff_hole_core hδ0 hδ1 htail γ R hη hηB h1 h0 hψ.1).trans ?_
  refine add_le_add le_rfl ?_
  rw [Finset.sum_range_succ, mul_add (ENNReal.ofReal (max C₁ CJ))]
  refine (add_comm _ _).le.trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hC₁0.trans (le_max_left _ _))]
    gcongr
    exact le_max_right _ _
  · rw [Nat.sub_self, pow_zero, ENNReal.ofReal_one, one_mul]
    gcongr
    exact le_max_left _ _

/-! ## The discrete Lyapunov step -/

/-- The discrete Lyapunov step. If the tails `T(R) = ∑_{n ≥ R} a_n` of a summable nonnegative
sequence satisfy `T(R + 1) ≤ C ∑_{n ≤ R} q^{R-n} a_n + d_R`, then
`T(K) ≤ θ^K T(0) + ∑_{R < K} d_R` with `θ = 1 - (1 - q)/(1 + C) < 1`. Proof:
`Φ(R) = T(R) + ∑_{n < R} q^{R-n} a_n` satisfies `Φ(R) = T(R + 1) + b_R` and
`Φ(R + 1) = T(R + 1) + q b_R` with `b_R = ∑_{n ≤ R} q^{R-n} a_n`, so `Φ(R + 1) ≤ θ Φ(R) + d_R`. -/
theorem tail_iterate_nonlocal {a d : ℕ → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : ∀ n, 0 ≤ a n) (hd : ∀ n, 0 ≤ d n) (hs : Summable a)
    (hstep : ∀ R : ℕ, ∑' n, a (n + (R + 1)) ≤
      C * ∑ n ∈ Finset.range (R + 1), q ^ (R - n) * a n + d R) (K : ℕ) :
    ∑' n, a (n + K) ≤ (1 - (1 - q) / (1 + C)) ^ K * ∑' n, a n +
      ∑ R ∈ Finset.range K, d R := by
  set T : ℕ → ℝ := fun R ↦ ∑' n, a (n + R) with hT
  set P : ℕ → ℝ := fun R ↦ ∑ n ∈ Finset.range R, q ^ (R - n) * a n with hP
  set b : ℕ → ℝ := fun R ↦ ∑ n ∈ Finset.range (R + 1), q ^ (R - n) * a n with hb
  set ε : ℝ := (1 - q) / (1 + C) with hε
  set θ : ℝ := 1 - ε with hθ
  have h1C : 0 < 1 + C := by linarith
  have hε0 : 0 ≤ ε := div_nonneg (by linarith) h1C.le
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one h1C]; linarith
  have hεC : ε * C = 1 - q - ε := by
    rw [hε]; field_simp; ring
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  clear_value θ ε
  have hTs (R : ℕ) : T R = a R + T (R + 1) := by
    have hsR : Summable fun n ↦ a (n + R) := (summable_nat_add_iff R).mpr hs
    simp only [hT]
    rw [hsR.tsum_eq_zero_add, zero_add]
    congr 1
    exact tsum_congr fun n ↦ by rw [add_right_comm, add_assoc]
  have hbP (R : ℕ) : b R = P R + a R := by
    simp only [hb, hP, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  have hPb (R : ℕ) : P (R + 1) = q * b R := by
    simp only [hP, hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [show R + 1 - n = (R - n) + 1 by omega, pow_succ]
    ring
  have hP0 (R : ℕ) : 0 ≤ P R :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (pow_nonneg hq0 _) (ha n)
  have hb0 (R : ℕ) : 0 ≤ b R :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (pow_nonneg hq0 _) (ha n)
  set Φ : ℕ → ℝ := fun R ↦ T R + P R with hΦ
  have hstepΦ (R : ℕ) : Φ (R + 1) ≤ θ * Φ R + d R := by
    have e1 : Φ R = T (R + 1) + b R := by
      simp only [hΦ]; rw [hTs R, hbP R]; ring
    have e2 : Φ (R + 1) = T (R + 1) + q * b R := by
      simp only [hΦ]; rw [hPb R]
    have hs := hstep R
    have hTR : T (R + 1) = ∑' n, a (n + (R + 1)) := rfl
    rw [e1, e2]
    have key : T (R + 1) + q * b R - θ * (T (R + 1) + b R) = ε * (T (R + 1) - C * b R) := by
      rw [hθ]; linear_combination (b R) * hεC
    have h2 : ε * (T (R + 1) - C * b R) ≤ ε * d R :=
      mul_le_mul_of_nonneg_left (by rw [hTR]; linarith) hε0
    have h3 : ε * d R ≤ d R := mul_le_of_le_one_left (hd R) hε1
    linarith
  have hsum0 (K : ℕ) : 0 ≤ ∑ R ∈ Finset.range K, d R := Finset.sum_nonneg fun R _ ↦ hd R
  have hiter : ∀ K : ℕ, Φ K ≤ θ ^ K * Φ 0 + ∑ R ∈ Finset.range K, d R := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      calc Φ (K + 1) ≤ θ * Φ K + d K := hstepΦ K
        _ ≤ θ * (θ ^ K * Φ 0 + ∑ R ∈ Finset.range K, d R) + d K := by gcongr
        _ ≤ θ ^ (K + 1) * Φ 0 + ∑ R ∈ Finset.range (K + 1), d R := by
          rw [Finset.sum_range_succ, pow_succ]
          nlinarith [mul_le_of_le_one_left (hsum0 K) hθ1]
  have hΦ0 : Φ 0 = ∑' n, a n := by simp [hΦ, hT, hP]
  calc ∑' n, a (n + K) = T K := rfl
    _ ≤ Φ K := by simp only [hΦ]; linarith [hP0 K]
    _ ≤ θ ^ K * Φ 0 + ∑ R ∈ Finset.range K, d R := hiter K
    _ = _ := by rw [hΦ0]

/-! ## Scaled bumps -/

/-- The derivatives of a compactly supported function have compact support. -/
private theorem hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- The local energy of a profile with square-integrable derivatives is finite. -/
private theorem fracEnergy_zero_lt_top {n : ℕ} {f : ℝ → ℂ}
    (h2 : ∀ k ≤ n, MemLp (iteratedDeriv k f) 2) : fracEnergy n 0 f < ⊤ := by
  unfold fracEnergy
  refine ENNReal.sum_lt_top.mpr fun k hk ↦ ENNReal.mul_lt_top (by simp) ?_
  have hE : besselEnergy 0 (iteratedDeriv k f) = ∫⁻ ξ, ‖iteratedDeriv k f ξ‖ₑ ^ 2 := by
    simp [besselEnergy, jumpKernel_zero_left]
  rw [hE, lintegral_enorm_sq_eq_ofReal_integral
    (h2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]
  exact ENNReal.ofReal_lt_top

private theorem ofReal_two_pi_inv_ne_zero : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- The energy at order `2(m + δ)` is at most the local energy at order `2(m + 1)`. -/
private theorem fracEnergy_le_fracEnergy_succ_zero {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) (hi : ∀ k ≤ m + 1, Integrable (iteratedDeriv k f))
    (h2 : ∀ k ≤ m + 1, MemLp (iteratedDeriv k f) 2) :
    fracEnergy m δ f ≤ fracEnergy (m + 1) 0 f := by
  have hfm : ContDiff ℝ m f := hf.of_le (by exact_mod_cast Nat.le_succ m)
  have hf1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f := by exact_mod_cast hf
  have e1 := lintegral_weight_eq_fracEnergy hδ0 hδ1 hfm (fun k hk ↦ hi k (by omega))
    (fun k hk ↦ h2 k (by omega))
  have e2 := lintegral_weight_eq_fracEnergy le_rfl zero_lt_one hf1 hi h2
  have hle : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ ((m : ℝ) + δ)) * ‖angularInvFourier f τ‖ₑ ^ 2 ≤
      ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ (((m + 1 : ℕ) : ℝ) + 0)) *
        ‖angularInvFourier f τ‖ₑ ^ 2 := by
    refine lintegral_mono fun τ ↦ mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg τ))
        (by push_cast; linarith))) (by simp)
  rw [e1, e2] at hle
  exact (ENNReal.mul_le_mul_iff_right ofReal_two_pi_inv_ne_zero ENNReal.ofReal_ne_top).mp hle

/-- A compactly supported `C^{m+1}` function is admissible at order `2(m + δ)`. -/
private theorem fracAdmissible_of_hasCompactSupport {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) (hs : HasCompactSupport f) : FracAdmissible m δ f := by
  have hc (k : ℕ) (hk : k ≤ m + 1) : Continuous (iteratedDeriv k f) :=
    hf.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hi (k : ℕ) (hk : k ≤ m + 1) : Integrable (iteratedDeriv k f) :=
    (hc k hk).integrable_of_hasCompactSupport (hasCompactSupport_iteratedDeriv hs k)
  have h2 (k : ℕ) (hk : k ≤ m + 1) : MemLp (iteratedDeriv k f) 2 :=
    (hc k hk).memLp_of_hasCompactSupport (hasCompactSupport_iteratedDeriv hs k)
  refine ⟨hf.of_le (by exact_mod_cast Nat.le_succ m), fun k hk ↦ hi k (by omega),
    fun k hk ↦ h2 k (by omega), ?_⟩
  exact ((fracEnergy_le_fracEnergy_succ_zero hδ0 hδ1 hf hi h2).trans_lt
    (fracEnergy_zero_lt_top h2)).ne

/-- The angular inverse transform of `c g((ξ - γ)/h)` at `τ` has norm `|c| h |U_g(h τ)|`. -/
private theorem norm_angularInvFourier_scaled (c : ℂ) {h : ℝ} (hh : 0 < h) (γ : ℝ) (g : ℝ → ℂ)
    (τ : ℝ) :
    ‖angularInvFourier (fun ξ ↦ c * g ((ξ - γ) / h)) τ‖ =
      ‖c‖ * h * ‖angularInvFourier g (h * τ)‖ := by
  set F : ℝ → ℂ := fun s ↦ c * g s * Complex.exp (↑(-((h * s + γ) * τ)) * Complex.I) with hF
  have e1 : ∫ ξ, c * g ((ξ - γ) / h) * Complex.exp (↑(-(ξ * τ)) * Complex.I) =
      ∫ y, F (y / h) := by
    rw [← integral_sub_right_eq_self (fun y ↦ F (y / h)) γ]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [hF]
    rw [mul_div_cancel₀ _ hh.ne', sub_add_cancel]
  have e2 : ∫ s, F s = (c * Complex.exp (↑(-(γ * τ)) * Complex.I)) *
      ∫ s, g s * Complex.exp (↑(-(s * (h * τ))) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [hF]
    have : Complex.exp (↑(-((h * s + γ) * τ)) * Complex.I) =
        Complex.exp (↑(-(γ * τ)) * Complex.I) * Complex.exp (↑(-(s * (h * τ))) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  have hπ : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [angularInvFourier]
  rw [e1, Measure.integral_comp_div F h, e2, abs_of_pos hh, norm_mul, norm_smul, norm_mul, norm_mul,
    norm_mul, Complex.norm_exp_ofReal_mul_I, hπ, Real.norm_of_nonneg hh.le]
  ring

/-- The scaled bump: for `g ∈ C^{m+1}` vanishing off `[-1/2, 1/2]`, the profile
`ξ ↦ c g((ξ - γ)/h)`, `0 < h ≤ 1`, is admissible with energy at most
`|c|² D h^{1 - 2(m + δ)}`. On the transform side the profile is `c h e^{-iγτ} U_g(hτ)`, and
`(1 + s²/h²)^σ ≤ h^{-2σ} (1 + s²)^σ`. -/
theorem fracEnergy_scaled_bump {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {g : ℝ → ℂ}
    (hg : ContDiff ℝ (m + 1) g) (hz : ∀ x, 1 / 2 < |x| → g x = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (c : ℂ) (h γ : ℝ), 0 < h → h ≤ 1 →
      FracAdmissible m δ (fun ξ ↦ c * g ((ξ - γ) / h)) ∧
        (fracEnergy m δ (fun ξ ↦ c * g ((ξ - γ) / h))).toReal ≤
          ‖c‖ ^ 2 * D * h ^ (1 - 2 * ((m : ℝ) + δ)) := by
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (1 / 2)) fun x hx ↦ hz x ?_
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  obtain ⟨hgC, hgi, hg2, hgE⟩ := fracAdmissible_of_hasCompactSupport hδ0 hδ1 hg hgs
  refine ⟨(fracEnergy m δ g).toReal, ENNReal.toReal_nonneg, fun c h γ hh hh1 ↦ ?_⟩
  set σ : ℝ := (m : ℝ) + δ with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set ψ : ℝ → ℂ := fun ξ ↦ c * g ((ξ - γ) / h) with hψ
  have hψC : ContDiff ℝ (m + 1) ψ :=
    contDiff_const.mul (hg.comp ((contDiff_id.sub contDiff_const).div_const h))
  have hψs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall γ (h / 2)) fun ξ hξ ↦ ?_
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hξ
    simp only [hψ]
    rw [hz _ ?_, mul_zero]
    rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh]
    linarith
  have hψA := fracAdmissible_of_hasCompactSupport hδ0 hδ1 hψC hψs
  refine ⟨hψA, ?_⟩
  obtain ⟨hψC', hψi, hψ2, -⟩ := hψA
  have eψ := lintegral_weight_eq_fracEnergy hδ0 hδ1 hψC' hψi hψ2
  have eg := lintegral_weight_eq_fracEnergy hδ0 hδ1 hgC hgi hg2
  rw [← hσ] at eψ eg
  set Ug := angularInvFourier g with hUg
  have hUgm : Measurable Ug := measurable_angularInvFourier hgC.continuous.measurable
  set Fs : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((1 + (s / h) ^ 2) ^ σ) * ‖Ug s‖ₑ ^ 2 with hFs
  have hFm : Measurable Fs :=
    (by fun_prop : Measurable fun s : ℝ ↦ (1 + (s / h) ^ 2) ^ σ).ennreal_ofReal.mul
      (hUgm.eNorm.pow_const 2)
  have hsub : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖Ug (h * τ)‖ₑ ^ 2 =
      ENNReal.ofReal h⁻¹ * ∫⁻ s, Fs s := by
    rw [lintegral_eq_ofReal_mul_lintegral_comp_mul hFm hh, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le), inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one,
      one_mul]
    refine lintegral_congr fun τ ↦ ?_
    simp only [hFs]
    rw [mul_div_cancel_left₀ τ hh.ne']
  have hFle (s : ℝ) : Fs s ≤ ENNReal.ofReal (h ^ (-2 * σ)) *
      (ENNReal.ofReal ((1 + s ^ 2) ^ σ) * ‖Ug s‖ₑ ^ 2) := by
    simp only [hFs]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    have h1 : 1 + (s / h) ^ 2 ≤ (1 + s ^ 2) * (h ^ 2)⁻¹ := by
      have hh2 : h ^ 2 ≤ 1 := by nlinarith
      rw [div_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _
        (by positivity)]
      nlinarith [sq_nonneg s]
    calc (1 + (s / h) ^ 2) ^ σ ≤ ((1 + s ^ 2) * (h ^ 2)⁻¹) ^ σ :=
          Real.rpow_le_rpow (by positivity) h1 hσ0
      _ = (1 + s ^ 2) ^ σ * h ^ (-2 * σ) := by
          have hp : ((h ^ 2)⁻¹) ^ σ = h ^ (-2 * σ) := by
            rw [← Real.rpow_natCast h 2, ← Real.rpow_neg hh.le, ← Real.rpow_mul hh.le]
            push_cast
            ring_nf
          rw [Real.mul_rpow (by positivity) (by positivity), hp]
      _ = _ := by ring
  have hkey : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖angularInvFourier ψ τ‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖c‖ ^ 2 * h ^ (1 - 2 * σ)) *
        ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖Ug τ‖ₑ ^ 2 := by
    calc ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖angularInvFourier ψ τ‖ₑ ^ 2
        = ∫⁻ τ, ENNReal.ofReal (‖c‖ ^ 2 * h ^ 2) *
            (ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖Ug (h * τ)‖ₑ ^ 2) := by
          refine lintegral_congr fun τ ↦ ?_
          rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, norm_angularInvFourier_scaled c hh γ g τ,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ = ENNReal.ofReal (‖c‖ ^ 2 * h ^ 2) * (ENNReal.ofReal h⁻¹ * ∫⁻ s, Fs s) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsub]
      _ ≤ ENNReal.ofReal (‖c‖ ^ 2 * h ^ 2) * (ENNReal.ofReal h⁻¹ *
            (ENNReal.ofReal (h ^ (-2 * σ)) *
              ∫⁻ s, ENNReal.ofReal ((1 + s ^ 2) ^ σ) * ‖Ug s‖ₑ ^ 2)) := by
          exact mul_le_mul_right (mul_le_mul_right ((lintegral_mono hFle).trans
            (le_of_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))) _) _
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show (1 : ℝ) - 2 * σ = 1 + (-2 * σ) by ring, Real.rpow_add hh, Real.rpow_one]
          field_simp
  rw [eψ, eg, mul_left_comm] at hkey
  have hE : fracEnergy m δ ψ ≤ ENNReal.ofReal (‖c‖ ^ 2 * h ^ (1 - 2 * σ)) * fracEnergy m δ g :=
    (ENNReal.mul_le_mul_iff_right ofReal_two_pi_inv_ne_zero ENNReal.ofReal_ne_top).mp hkey
  calc (fracEnergy m δ ψ).toReal
      ≤ (ENNReal.ofReal (‖c‖ ^ 2 * h ^ (1 - 2 * σ)) * fracEnergy m δ g).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgE) hE
    _ = ‖c‖ ^ 2 * (fracEnergy m δ g).toReal * h ^ (1 - 2 * σ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        ring

/-! ## The Bessel kernel -/

/-- The derivatives of the Bessel kernel as Fourier integrals:
`K_j(x) = ∫ (iτ)^j (1 + τ²)^{-σ} e^{ixτ} dτ`. -/
private def besselFourierDeriv (σ : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  ∫ τ : ℝ, ((τ : ℂ) * Complex.I) ^ j * ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) *
    Complex.exp (↑(x * τ) * Complex.I)

private theorem continuous_besselFourierIntegrand (σ : ℝ) (j : ℕ) (x : ℝ) :
    Continuous fun τ : ℝ ↦ ((τ : ℂ) * Complex.I) ^ j * ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (↑(x * τ) * Complex.I) :=
  (((Complex.continuous_ofReal.mul continuous_const).pow j).mul
    (Complex.continuous_ofReal.comp (continuous_inv_one_add_sq_rpow σ))).mul (by fun_prop)

private theorem norm_besselFourierIntegrand (σ : ℝ) (j : ℕ) (x τ : ℝ) :
    ‖((τ : ℂ) * Complex.I) ^ j * ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (↑(x * τ) * Complex.I)‖ = |τ| ^ j * ((1 + τ ^ 2) ^ σ)⁻¹ := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)]

/-- `|τ|^j (1 + τ²)^{-σ}` is integrable when `j + 1 < 2σ`. -/
private theorem integrable_abs_pow_mul_inv_rpow {σ : ℝ} {j : ℕ} (hj : (j : ℝ) + 1 < 2 * σ) :
    Integrable fun τ : ℝ ↦ |τ| ^ j * ((1 + τ ^ 2) ^ σ)⁻¹ := by
  have hint := integrable_inv_one_add_sq_rpow (σ := σ - j / 2) (by linarith)
  refine hint.mono' ((continuous_abs.pow j).mul
    (continuous_inv_one_add_sq_rpow σ)).aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
  have hτ : 0 < 1 + τ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : |τ| ^ j ≤ (1 + τ ^ 2) ^ ((j : ℝ) / 2) := by
    have hs : |τ| ≤ (1 + τ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    calc |τ| ^ j ≤ ((1 + τ ^ 2) ^ ((1 : ℝ) / 2)) ^ j := pow_le_pow_left₀ (abs_nonneg _) hs j
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; ring_nf
  calc |τ| ^ j * ((1 + τ ^ 2) ^ σ)⁻¹ ≤ (1 + τ ^ 2) ^ ((j : ℝ) / 2) * ((1 + τ ^ 2) ^ σ)⁻¹ := by
        gcongr
    _ = ((1 + τ ^ 2) ^ (σ - j / 2))⁻¹ := by
        rw [Real.rpow_sub hτ, inv_div]
        ring

private theorem integrable_besselFourierIntegrand {σ : ℝ} {j : ℕ} (hj : (j : ℝ) + 1 < 2 * σ)
    (x : ℝ) : Integrable fun τ : ℝ ↦ ((τ : ℂ) * Complex.I) ^ j *
      ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(x * τ) * Complex.I) :=
  (integrable_abs_pow_mul_inv_rpow hj).mono'
    (continuous_besselFourierIntegrand σ j x).aestronglyMeasurable
    (ae_of_all _ fun τ ↦ (norm_besselFourierIntegrand σ j x τ).le)

private theorem norm_besselFourierDeriv_le (σ : ℝ) (j : ℕ) (x : ℝ) :
    ‖besselFourierDeriv σ j x‖ ≤ ∫ τ, |τ| ^ j * ((1 + τ ^ 2) ^ σ)⁻¹ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact integral_congr_ae (ae_of_all _ fun τ ↦ norm_besselFourierIntegrand σ j x τ)

private theorem continuous_besselFourierDeriv {σ : ℝ} {j : ℕ} (hj : (j : ℝ) + 1 < 2 * σ) :
    Continuous (besselFourierDeriv σ j) :=
  continuous_of_dominated (bound := fun τ ↦ |τ| ^ j * ((1 + τ ^ 2) ^ σ)⁻¹)
    (fun x ↦ (continuous_besselFourierIntegrand σ j x).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun τ ↦ (norm_besselFourierIntegrand σ j x τ).le)
    (integrable_abs_pow_mul_inv_rpow hj) (ae_of_all _ fun τ ↦ by fun_prop)

/-- Differentiation under the integral: `K_j' = K_{j+1}` when `j + 2 < 2σ`. -/
private theorem hasDerivAt_besselFourierDeriv {σ : ℝ} {j : ℕ} (hj : (j : ℝ) + 2 < 2 * σ)
    (x : ℝ) : HasDerivAt (besselFourierDeriv σ j) (besselFourierDeriv σ (j + 1) x) x := by
  have hb := integrable_abs_pow_mul_inv_rpow (σ := σ) (j := j + 1) (by push_cast; linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x)
    (F := fun y τ ↦ ((τ : ℂ) * Complex.I) ^ j * ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (↑(y * τ) * Complex.I))
    (F' := fun y τ ↦ ((τ : ℂ) * Complex.I) ^ (j + 1) * ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (↑(y * τ) * Complex.I))
    (bound := fun τ ↦ |τ| ^ (j + 1) * ((1 + τ ^ 2) ^ σ)⁻¹) Filter.univ_mem
    (Eventually.of_forall fun y ↦ (continuous_besselFourierIntegrand σ j y).aestronglyMeasurable)
    (integrable_besselFourierIntegrand (by linarith) x)
    (continuous_besselFourierIntegrand σ (j + 1) x).aestronglyMeasurable
    (ae_of_all _ fun τ y _ ↦ (norm_besselFourierIntegrand σ (j + 1) y τ).le) hb
    (ae_of_all _ fun τ y _ ↦ ?_)
  · exact key.2
  · have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (↑(y * τ) * Complex.I))
        (Complex.exp (↑(y * τ) * Complex.I) * ((τ : ℂ) * Complex.I)) y := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (↑(y * τ) : ℂ) * Complex.I) ((τ : ℂ) * Complex.I) y := by
        have := (((hasDerivAt_id y).mul_const τ).ofReal_comp).mul_const Complex.I
        simpa using this
      exact h1.cexp
    have := he.const_mul (((τ : ℂ) * Complex.I) ^ j * ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ))
    convert this using 1
    ring

/-- `K_0 = k_σ`. -/
private theorem besselFourierDeriv_zero {σ : ℝ} (hσ : 1 / 2 < σ) :
    besselFourierDeriv σ 0 = fun x ↦ (besselKernel σ x : ℂ) := by
  funext x
  simp only [besselFourierDeriv, pow_zero, one_mul]
  exact besselKernel_fourier hσ x

/-- The first derivative of the Bessel kernel is integrable for `σ > 1`. -/
private theorem integrable_besselFourierDeriv_one {σ : ℝ} (hσ : 1 < σ) :
    Integrable (besselFourierDeriv σ 1) := by
  have hσ' : (1 / 2 : ℝ) < σ := by linarith
  obtain ⟨κ, hκ⟩ := besselKernel_deriv_bounds hσ' zero_lt_one
  set M := ∫ τ : ℝ, |τ| ^ 1 * ((1 + τ ^ 2) ^ σ)⁻¹ with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun τ ↦ by positivity
  have hfar (x : ℝ) (hx : 1 ≤ |x|) : ‖besselFourierDeriv σ 1 x‖ ≤ κ * Real.exp (-|x| / 2) := by
    obtain ⟨hcd, hb⟩ := hκ x hx
    have hd : HasDerivAt (fun y ↦ (besselKernel σ y : ℂ)) ((deriv (besselKernel σ) x : ℝ) : ℂ) x :=
      (hcd.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp
    have hd' : HasDerivAt (fun y ↦ (besselKernel σ y : ℂ)) (besselFourierDeriv σ 1 x) x := by
      have := hasDerivAt_besselFourierDeriv (σ := σ) (j := 0) (by norm_num; linarith) x
      rwa [besselFourierDeriv_zero hσ'] at this
    rw [hd'.unique hd, Complex.norm_real, Real.norm_eq_abs]
    simpa [iteratedDeriv_one] using hb 1 (by norm_num)
  set C := max (M * Real.exp (1 / 2)) κ with hC
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hbound (x : ℝ) : ‖besselFourierDeriv σ 1 x‖ ≤ C * Real.exp (-|x| / 2) := by
    by_cases hx : 1 ≤ |x|
    · exact (hfar x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · push Not at hx
      calc ‖besselFourierDeriv σ 1 x‖ ≤ M := norm_besselFourierDeriv_le σ 1 x
        _ = M * Real.exp (1 / 2) * Real.exp (-1 / 2) := by
            rw [mul_assoc, ← Real.exp_add]; norm_num
        _ ≤ C * Real.exp (-|x| / 2) :=
            mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
              hC0
  refine (integrable_inv_one_add_sq.const_mul (8 * C)).mono'
    (continuous_besselFourierDeriv (by norm_num; linarith)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  calc ‖besselFourierDeriv σ 1 x‖ ≤ C * Real.exp (-|x| / 2) := hbound x
    _ ≤ C * (8 * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (exp_neg_abs_div_two_le x) hC0
    _ = 8 * C * (1 + x ^ 2)⁻¹ := by ring

/-- `K_{2p+e}^σ` is a combination of the `K_e^{σ-q}`, `q ≤ p`. -/
private theorem besselFourierDeriv_eq_sum {σ : ℝ} (p e : ℕ) (he : (e : ℝ) + 1 < 2 * (σ - p))
    (x : ℝ) : besselFourierDeriv σ (2 * p + e) x = ∑ q ∈ Finset.range (p + 1),
      ((-1) ^ p * (-1) ^ (p - q) * (p.choose q : ℂ)) * besselFourierDeriv (σ - q) e x := by
  have hint (q : ℕ) (hq : q ∈ Finset.range (p + 1)) : Integrable fun τ : ℝ ↦
      ((-1) ^ p * (-1) ^ (p - q) * (p.choose q : ℂ)) * (((τ : ℂ) * Complex.I) ^ e *
        ((((1 + τ ^ 2) ^ (σ - q))⁻¹ : ℝ) : ℂ) * Complex.exp (↑(x * τ) * Complex.I)) := by
    have hq' : (q : ℝ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    exact (integrable_besselFourierIntegrand (by linarith) x).const_mul _
  simp only [besselFourierDeriv]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  have hτ : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have hw (q : ℕ) : ((((1 + τ ^ 2) ^ (σ - q))⁻¹ : ℝ) : ℂ) =
      ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) * (1 + (τ : ℂ) ^ 2) ^ q := by
    rw [Real.rpow_sub hτ, Real.rpow_natCast, inv_div]
    push_cast
    field_simp
  have hpow : ((τ : ℂ) * Complex.I) ^ (2 * p) = ∑ q ∈ Finset.range (p + 1),
      (-1) ^ p * (-1) ^ (p - q) * (p.choose q : ℂ) * (1 + (τ : ℂ) ^ 2) ^ q := by
    rw [pow_mul, mul_pow, Complex.I_sq, show (τ : ℂ) ^ 2 * -1 = (-1) * ((1 + (τ : ℂ) ^ 2) + (-1))
      by ring, mul_pow, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hw]
  rw [pow_add, hpow, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- The derivatives `K_j`, `j + 1 < 2σ`, are integrable. -/
private theorem integrable_besselFourierDeriv {σ : ℝ} {j : ℕ} (hj : (j : ℝ) + 1 < 2 * σ) :
    Integrable (besselFourierDeriv σ j) := by
  obtain ⟨p, e, he, rfl⟩ : ∃ p e : ℕ, e ≤ 1 ∧ j = 2 * p + e :=
    ⟨j / 2, j % 2, by omega, (Nat.div_add_mod j 2).symm⟩
  have hj' : (e : ℝ) + 1 < 2 * (σ - p) := by push_cast at hj; linarith
  have heq : besselFourierDeriv σ (2 * p + e) = fun x ↦ ∑ q ∈ Finset.range (p + 1),
      ((-1) ^ p * (-1) ^ (p - q) * (p.choose q : ℂ)) * besselFourierDeriv (σ - q) e x :=
    funext (besselFourierDeriv_eq_sum p e hj')
  rw [heq]
  refine integrable_finsetSum _ fun q hq ↦ Integrable.const_mul ?_ _
  have hq' : (q : ℝ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  interval_cases e
  · rw [besselFourierDeriv_zero (by push_cast at hj'; linarith)]
    exact (integrable_besselKernel (by push_cast at hj'; linarith)).ofReal
  · exact integrable_besselFourierDeriv_one (by push_cast at hj'; linarith)

/-- The translates of the Bessel kernel `k_σ`, `σ = m + δ` with `1 < m + 2δ`, are admissible at
order `2(m + δ)`. For `j ≤ m`, `k_σ^(j)(x) = ∫ (iτ)^j (1 + τ²)^{-σ} e^{ixτ} dτ`, which is a
combination of `k_{σ'}` (`σ' > 1/2`) or of `k_{σ'}'` (`σ' > 1`), both exponentially decaying;
the energy is `2π ∫ (1 + τ²)^{-σ}` by `lintegral_weight_eq_fracEnergy`. -/
theorem besselKernel_fracAdmissible {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hmδ : 1 < (m : ℝ) + 2 * δ) (t : ℝ) :
    FracAdmissible m δ (fun ξ ↦ (besselKernel ((m : ℝ) + δ) (ξ - t) : ℂ)) := by
  set σ : ℝ := (m : ℝ) + δ with hσ
  have hσj : ∀ j ≤ m, (j : ℝ) + 1 < 2 * σ := fun j hj ↦ by
    have : (j : ℝ) ≤ m := by exact_mod_cast hj
    linarith
  have hσ2 : 1 / 2 < σ := by have := hσj 0 (Nat.zero_le _); push_cast at this; linarith
  set f : ℝ → ℂ := fun ξ ↦ (besselKernel σ (ξ - t) : ℂ) with hf
  have hiter : ∀ j ≤ m, iteratedDeriv j f = fun ξ ↦ besselFourierDeriv σ j (ξ - t) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [iteratedDeriv_zero, besselFourierDeriv_zero hσ2]
    | succ j ih =>
        intro hj
        rw [iteratedDeriv_succ, ih (by omega)]
        funext ξ
        have hj' : (j : ℝ) + 2 < 2 * σ := by have := hσj (j + 1) hj; push_cast at this; linarith
        exact ((hasDerivAt_besselFourierDeriv hj' (ξ - t)).comp_sub_const ξ t).deriv
  have hC : ContDiff ℝ m f := by
    rw [show ((m : ℕ) : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) by norm_cast,
      contDiff_iff_iteratedDeriv]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hj' : j ≤ m := by exact_mod_cast hj
      rw [hiter j hj']
      exact (continuous_besselFourierDeriv (hσj j hj')).comp (continuous_sub_right t)
    · have hj' : j < m := by exact_mod_cast hj
      rw [hiter j hj'.le]
      have hj2 : (j : ℝ) + 2 < 2 * σ := by have := hσj (j + 1) hj'; push_cast at this; linarith
      exact fun ξ ↦
        ((hasDerivAt_besselFourierDeriv hj2 (ξ - t)).comp_sub_const ξ t).differentiableAt
  have hi : ∀ j ≤ m, Integrable (iteratedDeriv j f) := fun j hj ↦ by
    rw [hiter j hj]
    exact (integrable_besselFourierDeriv (hσj j hj)).comp_sub_right t
  have h2 : ∀ j ≤ m, MemLp (iteratedDeriv j f) 2 := fun j hj ↦ by
    rw [hiter j hj]
    exact memLp_two_of_integrable_of_bound
      ((integrable_besselFourierDeriv (hσj j hj)).comp_sub_right t)
      (fun ξ ↦ norm_besselFourierDeriv_le σ j (ξ - t))
  refine ⟨hC, hi, h2, ?_⟩
  have e := lintegral_weight_eq_fracEnergy hδ0 hδ1 hC hi h2
  rw [← hσ] at e
  have hU : angularInvFourier f = besselInterpProfile σ {t} (fun _ ↦ 1) := by
    have h := angularInvFourier_besselInterp (σ := σ) (T := {t}) (c := fun _ ↦ 1) hσ2
    have hfi : besselInterp σ {t} (fun _ ↦ 1) = f := by
      funext ξ
      simp [besselInterp, hf]
    rwa [hfi] at h
  have hfin : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖angularInvFourier f τ‖ₑ ^ 2 < ⊤ := by
    rw [hU]
    refine lt_of_le_of_lt (lintegral_mono fun τ ↦ ?_)
      (integrable_inv_one_add_sq_rpow hσ2).lintegral_lt_top
    have hwpos : 0 < (1 + τ ^ 2) ^ σ := Real.rpow_pos_of_pos (by positivity) _
    rw [enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul hwpos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := pow_le_pow_left₀ (norm_nonneg _)
      (norm_besselInterpProfile_le (σ := σ) (T := {t}) (c := fun _ ↦ 1) τ) 2
    simp only [Finset.sum_singleton, norm_one, one_mul] at hb
    calc (1 + τ ^ 2) ^ σ * ‖besselInterpProfile σ {t} (fun _ ↦ 1) τ‖ ^ 2 ≤
        (1 + τ ^ 2) ^ σ * (((1 + τ ^ 2) ^ σ)⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hb hwpos.le
      _ = ((1 + τ ^ 2) ^ σ)⁻¹ := by field_simp
  rw [e] at hfin
  exact (ENNReal.lt_top_of_mul_ne_top_right hfin.ne ofReal_two_pi_inv_ne_zero).ne

end RiemannMasullo
