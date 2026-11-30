module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselCutoff
public import RiemannMasullo.ForMathlib.Analysis.Fourier.LogGagliardo
public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselEnergy
public import RiemannMasullo.ForMathlib.Analysis.Fourier.SecondOrderPlancherel
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxSynthPendingDepth 3

/-! # The `H^{3/2}` bound on a logarithmically cut-off Bessel dipole

At `s = 3` the competitor of `Sec4b_LineMid` (`lineMid_lift_of_cutoff`) costs the weighted norm
`2π ∫ |U|² (1 + τ²)^{3/2}` of the tail `ψ = besselCutoffTail (3/2) w h A B γ` outside the outer
cutoff `w`, where `U = angularInvFourier ψ`. For the near-constancy at `s = 3` with a polynomial
window (#7406) its dipole part must be `O(|A| |h| (1 + log ρ⁻¹)^{1/2})`, where `ρ` is the isolation
radius. The cutoff `lineMidBump` of radius `ρ` does not give that: `ψ'` then jumps by about
`2 log ρ⁻¹` within distance `ρ`, which costs `(log ρ⁻¹)²` in `Ḣ^{1/2}` (numerically the constant
grows like `105 (log ρ⁻¹)²`).

* `lineThreeCutoff ρ`: the cutoff `smoothTransition (log((x² + r²)/(4r²)) / log(4/ρ²))`,
  `r = ρ²/8`. It is `0` on `|x| ≤ √3 r` and `1` on `|x| ≥ ρ/2`, and it spreads the transition over
  the scales between. Its derivatives are `O(1/(|x| log ρ⁻¹))` and `O(1/(x² log ρ⁻¹))`.
* `lineThreeTail_bounds`: for `|h| ≤ ρ²/8` the tail outside `lineThreeCutoff ρ` satisfies
  `2π ∫ |U|² (1 + τ²)^{3/2} ≤ (|A| C₀ (1 + log ρ⁻¹)^{1/2} |h| + |B| C₁ ρ^{-m})²`.

The proof splits `ψ` into its dipole part `ψ_A` and its pair part `ψ_B`. The pair part is bounded
in `H²` (`besselCutoffTail_bounds`). For the dipole part
`2π ∫ |U_A|² (1 + τ²)^{3/2} ≤ ‖ψ_A‖² + ‖ψ_A'‖² + 𝓔_{1/2}(ψ_A')` by the key identity
`integral_weight_mul_norm_sq_eq_besselEnergy` at `σ = 1/2`, whose jump kernel is at most
`3/(π x²)` (`jumpKernel_one_half_le`). The Gagliardo integral of `g = ψ_A'` is
`O(|A|² |h|² (1 + log ρ⁻¹))` by `lintegral_sq_sub_div_sq_le_of_log`: `g` is even about the
midpoint of the pair, vanishes near it, and has `|g'(x)| ≲ |A| |h| / x`, by the bounds
`besselKernel_three_halves_deriv_le` on the kernel near the origin.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RiemannMasullo

/-! ## The logarithmic cutoff -/

section LogCutoff

/-- The logarithmic cutoff at radius `ρ` (#7406, `s = 3`): with `r = ρ²/8`,
`x ↦ smoothTransition (log((x² + r²)/(4r²)) / log(4/ρ²))`. For `0 < ρ ≤ 1` it is `0` on
`|x| ≤ √3 r` (`lineThreeCutoff_eq_zero`), `1` on `|x| ≥ ρ/2` (`lineThreeCutoff_eq_one`), smooth,
and spreads the transition over the scales from `r` to `ρ`. -/
def lineThreeCutoff (ρ : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition
    (Real.log ((x ^ 2 + (ρ ^ 2 / 8) ^ 2) / (4 * (ρ ^ 2 / 8) ^ 2)) / Real.log (4 / ρ ^ 2))

/-- The phase `log((x² + r²)/(4r²)) / log(4/ρ²)` of the cutoff. -/
private def lcPhase (ρ x : ℝ) : ℝ :=
  Real.log ((x ^ 2 + (ρ ^ 2 / 8) ^ 2) / (4 * (ρ ^ 2 / 8) ^ 2)) / Real.log (4 / ρ ^ 2)

/-- Its derivative. -/
private def lcPhase1 (ρ x : ℝ) : ℝ :=
  2 * x / ((x ^ 2 + (ρ ^ 2 / 8) ^ 2) * Real.log (4 / ρ ^ 2))

/-- Its second derivative. -/
private def lcPhase2 (ρ x : ℝ) : ℝ :=
  2 * ((ρ ^ 2 / 8) ^ 2 - x ^ 2) / ((x ^ 2 + (ρ ^ 2 / 8) ^ 2) ^ 2 * Real.log (4 / ρ ^ 2))

/-- `log (4/ρ²) ≥ 1` for `0 < ρ ≤ 1`. -/
theorem one_le_log_four_div_sq {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : 1 ≤ Real.log (4 / ρ ^ 2) := by
  have h4 : 4 ≤ 4 / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_one₀ hρ.le hρ1 (n := 2)]
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9]

private theorem lcPhase_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (lcPhase ρ) (lcPhase1 ρ x) x := by
  set r := ρ ^ 2 / 8 with hr
  have hr0 : 0 < r := by positivity
  have hq : HasDerivAt (fun y : ℝ ↦ (y ^ 2 + r ^ 2) / (4 * r ^ 2)) (2 * x / (4 * r ^ 2)) x := by
    have := ((hasDerivAt_pow 2 x).add_const (r ^ 2)).div_const (4 * r ^ 2)
    simpa using this
  have hq0 : (x ^ 2 + r ^ 2) / (4 * r ^ 2) ≠ 0 := by positivity
  have h := (hq.log hq0).div_const (Real.log (4 / ρ ^ 2))
  have e : lcPhase ρ = fun y ↦ Real.log ((y ^ 2 + r ^ 2) / (4 * r ^ 2)) / Real.log (4 / ρ ^ 2) :=
    rfl
  rw [e]
  refine h.congr_deriv ?_
  rw [lcPhase1, ← hr]
  field_simp

private theorem lcPhase1_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (lcPhase1 ρ) (lcPhase2 ρ x) x := by
  set r := ρ ^ 2 / 8 with hr
  have hr0 : 0 < r := by positivity
  set Λ := Real.log (4 / ρ ^ 2) with hΛ
  have hd : HasDerivAt (fun y : ℝ ↦ (y ^ 2 + r ^ 2) * Λ) (2 * x * Λ) x := by
    have := ((hasDerivAt_pow 2 x).add_const (r ^ 2)).mul_const Λ
    simpa using this
  by_cases hΛ0 : Λ = 0
  · have e : lcPhase1 ρ = fun _ ↦ 0 := by
      funext y; simp only [lcPhase1, ← hr, ← hΛ, hΛ0, mul_zero, div_zero]
    rw [e]
    have : lcPhase2 ρ x = 0 := by simp only [lcPhase2, ← hr, ← hΛ, hΛ0, mul_zero, div_zero]
    rw [this]
    exact hasDerivAt_const x 0
  have hne : (x ^ 2 + r ^ 2) * Λ ≠ 0 := mul_ne_zero (by positivity) hΛ0
  have h := ((hasDerivAt_id x).const_mul 2).div hd hne
  have e : lcPhase1 ρ = fun y ↦ 2 * id y / ((y ^ 2 + r ^ 2) * Λ) := rfl
  rw [e]
  refine h.congr_deriv ?_
  rw [lcPhase2, ← hr, ← hΛ, id]
  field_simp
  ring

/-- The derivatives of `smoothTransition` vanish off `[0, 1]`. -/
private theorem smoothTransition_deriv_eq_zero {y : ℝ} (hy : y < 0 ∨ 1 < y) :
    deriv Real.smoothTransition y = 0 ∧ deriv (deriv Real.smoothTransition) y = 0 := by
  have hloc : ∀ z : ℝ, z < 0 ∨ 1 < z → ∃ c : ℝ,
      Real.smoothTransition =ᶠ[𝓝 z] fun _ ↦ c := by
    intro z hz
    rcases hz with hz | hz
    · exact ⟨0, eventually_of_mem (Iio_mem_nhds hz) fun u hu ↦
        Real.smoothTransition.zero_of_nonpos (le_of_lt hu)⟩
    · exact ⟨1, eventually_of_mem (Ioi_mem_nhds hz) fun u hu ↦
        Real.smoothTransition.one_of_one_le (le_of_lt hu)⟩
  have hd : ∀ z : ℝ, z < 0 ∨ 1 < z → deriv Real.smoothTransition z = 0 := fun z hz ↦ by
    obtain ⟨c, hc⟩ := hloc z hz
    rw [hc.deriv_eq]; exact deriv_const z c
  refine ⟨hd y hy, ?_⟩
  have hU : IsOpen {z : ℝ | z < 0 ∨ 1 < z} :=
    (isOpen_lt continuous_id continuous_const).union (isOpen_lt continuous_const continuous_id)
  have : deriv Real.smoothTransition =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hd z hz
  rw [this.deriv_eq]; exact deriv_const y 0

/-- `smoothTransition` is `C²` with bounded derivatives. -/
private theorem smoothTransition_deriv_facts :
    (∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y) ∧
    (∀ y, HasDerivAt (deriv Real.smoothTransition) (deriv (deriv Real.smoothTransition) y) y) ∧
    ∃ s : ℝ, 0 ≤ s ∧ ∀ y, |deriv Real.smoothTransition y| ≤ s ∧
      |deriv (deriv Real.smoothTransition) y| ≤ s := by
  have hC : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hC1 : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) Real.smoothTransition from hC)).2.2
  have hd0 : Differentiable ℝ Real.smoothTransition := hC.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv Real.smoothTransition) := hC1.differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    (contDiff_one_iff_deriv.mp hC1).2
  obtain ⟨s₁, hs₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hC1.continuous.continuousOn
  obtain ⟨s₂, hs₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc2.continuousOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun y ↦ (hd0 y).hasDerivAt, fun y ↦ (hd1 y).hasDerivAt, max s₁ s₂,
    (norm_nonneg _).trans ((hs₁ 0 h0).trans (le_max_left _ _)), fun y ↦ ?_⟩
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · exact ⟨(Real.norm_eq_abs _ ▸ hs₁ y hy).trans (le_max_left _ _),
      (Real.norm_eq_abs _ ▸ hs₂ y hy).trans (le_max_right _ _)⟩
  · have hy' : y < 0 ∨ 1 < y := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      exact hy
    obtain ⟨e1, e2⟩ := smoothTransition_deriv_eq_zero hy'
    have hm : 0 ≤ max s₁ s₂ := (norm_nonneg _).trans ((hs₁ 0 h0).trans (le_max_left _ _))
    rw [e1, e2, abs_zero]
    exact ⟨hm, hm⟩

/-- The first two derivatives of `lineThreeCutoff ρ`. -/
private def lcDeriv1 (ρ x : ℝ) : ℝ := deriv Real.smoothTransition (lcPhase ρ x) * lcPhase1 ρ x

private def lcDeriv2 (ρ x : ℝ) : ℝ :=
  deriv (deriv Real.smoothTransition) (lcPhase ρ x) * lcPhase1 ρ x * lcPhase1 ρ x +
    deriv Real.smoothTransition (lcPhase ρ x) * lcPhase2 ρ x

private theorem lineThreeCutoff_eq_comp (ρ : ℝ) :
    lineThreeCutoff ρ = fun x ↦ Real.smoothTransition (lcPhase ρ x) := rfl

private theorem lineThreeCutoff_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (lineThreeCutoff ρ) (lcDeriv1 ρ x) x := by
  rw [lineThreeCutoff_eq_comp]
  exact (smoothTransition_deriv_facts.1 _).comp x (lcPhase_hasDerivAt hρ x)

private theorem lcDeriv1_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (lcDeriv1 ρ) (lcDeriv2 ρ x) x := by
  have h1 := (smoothTransition_deriv_facts.2.1 _).comp x (lcPhase_hasDerivAt hρ x)
  have h := h1.mul (lcPhase1_hasDerivAt hρ x)
  refine h.congr_deriv ?_
  simp only [lcDeriv2, Function.comp_apply]

/-- The cutoff vanishes where the phase is negative, i.e. on `|x| < √3 ρ²/8`; in particular on
`|x| ≤ ρ²/8`. -/
private theorem lcPhase_neg {ρ x : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hx : |x| < ρ ^ 2 / 8 * 3 / 2) :
    lcPhase ρ x < 0 := by
  rw [lcPhase]
  set r := ρ ^ 2 / 8 with hr
  have hr0 : 0 < r := by positivity
  have hΛ := one_le_log_four_div_sq hρ hρ1
  have hx2 : x ^ 2 < 3 * r ^ 2 := by
    have : |x| ^ 2 < (r * 3 / 2) ^ 2 := pow_lt_pow_left₀ hx (abs_nonneg _) two_ne_zero
    rw [sq_abs] at this
    nlinarith
  refine div_neg_of_neg_of_pos (Real.log_neg (by positivity) ?_) (by linarith)
  rw [div_lt_one (by positivity)]
  linarith

private theorem one_lt_lcPhase {ρ x : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hx : ρ / 2 ≤ |x|) :
    1 < lcPhase ρ x := by
  set r := ρ ^ 2 / 8 with hr
  have hr0 : 0 < r := by positivity
  have hΛ := one_le_log_four_div_sq hρ hρ1
  have hx2 : ρ ^ 2 / 4 ≤ x ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hx 2
    rw [sq_abs] at this
    nlinarith
  rw [lcPhase, ← hr, one_lt_div (by linarith)]
  refine Real.log_lt_log (by positivity) ?_
  rw [lt_div_iff₀ (by positivity), hr]
  field_simp
  nlinarith [pow_pos hρ 4, pow_pos hρ 6, pow_pos hρ 8]

/-- `lineThreeCutoff ρ` is `0` on `|x| ≤ ρ²/8`. -/
theorem lineThreeCutoff_eq_zero {ρ x : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hx : |x| ≤ ρ ^ 2 / 8) : lineThreeCutoff ρ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (lcPhase_neg hρ hρ1 (by
    have : 0 < ρ ^ 2 / 8 := by positivity
    linarith)).le

/-- `lineThreeCutoff ρ` is `1` on `|x| ≥ ρ/2`. -/
theorem lineThreeCutoff_eq_one {ρ x : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hx : ρ / 2 ≤ |x|) : lineThreeCutoff ρ x = 1 :=
  Real.smoothTransition.one_of_one_le (one_lt_lcPhase hρ hρ1 hx).le

/-- The facts about `lineThreeCutoff ρ` used for the tail: it is `C²`, even, with values in
`[0, 1]`; it and its first two derivatives vanish on `|x| < ρ²/8 · 3/2`; its first two derivatives
vanish on `|x| ≥ ρ/2`; they are at most `s/(|x| Λ)` and `s/(x² Λ)` with `Λ = log(4/ρ²) ≥ 1`, and
at most `s/r` and `s/r²` everywhere, `r = ρ²/8`. -/
theorem lineThreeCutoff_facts :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ContDiff ℝ 2 (lineThreeCutoff ρ) ∧
      (∀ x, lineThreeCutoff ρ (-x) = lineThreeCutoff ρ x) ∧
      (∀ x, deriv (lineThreeCutoff ρ) (-x) = -deriv (lineThreeCutoff ρ) x) ∧
      (∀ x, 0 ≤ lineThreeCutoff ρ x ∧ lineThreeCutoff ρ x ≤ 1) ∧
      (∀ x, HasDerivAt (lineThreeCutoff ρ) (deriv (lineThreeCutoff ρ) x) x) ∧
      (∀ x, HasDerivAt (deriv (lineThreeCutoff ρ)) (deriv (deriv (lineThreeCutoff ρ)) x) x) ∧
      (∀ x, |x| < ρ ^ 2 / 8 * 3 / 2 → lineThreeCutoff ρ x = 0 ∧
        deriv (lineThreeCutoff ρ) x = 0 ∧ deriv (deriv (lineThreeCutoff ρ)) x = 0) ∧
      (∀ x, ρ / 2 ≤ |x| → lineThreeCutoff ρ x = 1 ∧
        deriv (lineThreeCutoff ρ) x = 0 ∧ deriv (deriv (lineThreeCutoff ρ)) x = 0) ∧
      (∀ x, x ≠ 0 → |deriv (lineThreeCutoff ρ) x| ≤ s / (|x| * Real.log (4 / ρ ^ 2)) ∧
        |deriv (deriv (lineThreeCutoff ρ)) x| ≤ s / (x ^ 2 * Real.log (4 / ρ ^ 2))) ∧
      (∀ x, |deriv (lineThreeCutoff ρ) x| ≤ s / (ρ ^ 2 / 8) ^ 2 ∧
        |deriv (deriv (lineThreeCutoff ρ)) x| ≤ s / (ρ ^ 2 / 8) ^ 2) := by
  obtain ⟨-, -, s₀, hs₀, hsb⟩ := smoothTransition_deriv_facts
  refine ⟨6 * s₀ + 1, by linarith, fun ρ hρ hρ1 ↦ ?_⟩
  set r := ρ ^ 2 / 8 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr]; nlinarith [pow_le_one₀ hρ.le hρ1 (n := 2)]
  set Λ := Real.log (4 / ρ ^ 2) with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_log_four_div_sq hρ hρ1
  have hd1 : deriv (lineThreeCutoff ρ) = lcDeriv1 ρ :=
    funext fun x ↦ (lineThreeCutoff_hasDerivAt hρ x).deriv
  have hd2 : deriv (deriv (lineThreeCutoff ρ)) = lcDeriv2 ρ := by
    rw [hd1]; exact funext fun x ↦ (lcDeriv1_hasDerivAt hρ x).deriv
  have hphase_even (x : ℝ) : lcPhase ρ (-x) = lcPhase ρ x := by simp [lcPhase]
  -- `|φ'| ≤ 2/(|x| Λ)`, `≤ 1/(r Λ)`; `|φ''| ≤ 2/(x² Λ)`, `≤ 2/(r² Λ)`.
  have hq (x : ℝ) : 0 < x ^ 2 + r ^ 2 := by positivity
  have hp1 (x : ℝ) : |lcPhase1 ρ x| ≤ 1 / (r * Λ) := by
    rw [lcPhase1, ← hr, ← hΛ, abs_div, abs_of_pos (mul_pos (hq x) (by linarith)), abs_mul,
      abs_two, div_le_div_iff₀ (mul_pos (hq x) (by linarith)) (by positivity)]
    nlinarith [sq_nonneg (|x| - r), sq_abs x, abs_nonneg x]
  have hp1' (x : ℝ) (hx : x ≠ 0) : |lcPhase1 ρ x| ≤ 2 / (|x| * Λ) := by
    have hax : 0 < |x| := abs_pos.mpr hx
    rw [lcPhase1, ← hr, ← hΛ, abs_div, abs_of_pos (mul_pos (hq x) (by linarith)), abs_mul,
      abs_two, div_le_div_iff₀ (mul_pos (hq x) (by linarith)) (by positivity)]
    have : |x| * |x| ≤ x ^ 2 + r ^ 2 := by nlinarith [sq_abs x]
    nlinarith
  have hp2 (x : ℝ) : |lcPhase2 ρ x| ≤ 2 / ((x ^ 2 + r ^ 2) * Λ) := by
    rw [lcPhase2, ← hr, ← hΛ, abs_div, abs_of_pos (mul_pos (pow_pos (hq x) 2) (by linarith)),
      abs_mul, abs_two, div_le_div_iff₀ (mul_pos (pow_pos (hq x) 2) (by linarith))
        (mul_pos (hq x) (by linarith))]
    have : |r ^ 2 - x ^ 2| ≤ x ^ 2 + r ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg r]
    have hΛ0 : 0 < Λ := by linarith
    calc 2 * |r ^ 2 - x ^ 2| * ((x ^ 2 + r ^ 2) * Λ) ≤ 2 * (x ^ 2 + r ^ 2) * ((x ^ 2 + r ^ 2) * Λ) := by
          gcongr
      _ = 2 * ((x ^ 2 + r ^ 2) ^ 2 * Λ) := by ring
  have hS (y : ℝ) := hsb y
  refine ⟨Real.smoothTransition.contDiff.comp ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x ↦ by rw [hd1]; exact lineThreeCutoff_hasDerivAt hρ x,
    fun x ↦ by rw [hd2, hd1]; exact lcDeriv1_hasDerivAt hρ x, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x ↦ ?_⟩
  · -- smoothness of the phase
    have hc : ContDiff ℝ 2 fun x : ℝ ↦ (x ^ 2 + r ^ 2) / (4 * r ^ 2) := by fun_prop
    exact (hc.log fun x ↦ (by positivity)).div_const _
  · simp [lineThreeCutoff]
  · rw [hd1]
    simp only [lcDeriv1, hphase_even, lcPhase1]
    ring
  · have hneg := lcPhase_neg hρ hρ1 hx
    obtain ⟨e1, e2⟩ := smoothTransition_deriv_eq_zero (Or.inl hneg)
    refine ⟨Real.smoothTransition.zero_of_nonpos hneg.le, ?_, ?_⟩
    · rw [hd1, lcDeriv1, e1, zero_mul]
    · rw [hd2, lcDeriv2, e1, e2]; ring
  · have hgt := one_lt_lcPhase hρ hρ1 hx
    obtain ⟨e1, e2⟩ := smoothTransition_deriv_eq_zero (Or.inr hgt)
    refine ⟨Real.smoothTransition.one_of_one_le hgt.le, ?_, ?_⟩
    · rw [hd1, lcDeriv1, e1, zero_mul]
    · rw [hd2, lcDeriv2, e1, e2]; ring
  · have hax : 0 < |x| := abs_pos.mpr hx
    have hΛ0 : 0 < Λ := by linarith
    obtain ⟨b1, b2⟩ := hS (lcPhase ρ x)
    constructor
    · rw [hd1, lcDeriv1, abs_mul]
      calc |deriv Real.smoothTransition (lcPhase ρ x)| * |lcPhase1 ρ x| ≤ s₀ * (2 / (|x| * Λ)) :=
            mul_le_mul b1 (hp1' x hx) (abs_nonneg _) hs₀
        _ ≤ (6 * s₀ + 1) / (|x| * Λ) := by
            rw [mul_div_assoc']; gcongr; linarith
    · rw [hd2, lcDeriv2]
      have hp1x := hp1' x hx
      have hp2x : |lcPhase2 ρ x| ≤ 2 / (x ^ 2 * Λ) := (hp2 x).trans (by
        gcongr; nlinarith [sq_nonneg r])
      have hsq : |lcPhase1 ρ x| * |lcPhase1 ρ x| ≤ 4 / (x ^ 2 * Λ) := by
        calc |lcPhase1 ρ x| * |lcPhase1 ρ x| ≤ 2 / (|x| * Λ) * (2 / (|x| * Λ)) :=
              mul_le_mul hp1x hp1x (abs_nonneg _) (by positivity)
          _ = 4 / (x ^ 2 * Λ) / Λ := by rw [← sq_abs x]; field_simp; ring
          _ ≤ 4 / (x ^ 2 * Λ) := div_le_self (by positivity) hΛ1
      calc |deriv (deriv Real.smoothTransition) (lcPhase ρ x) * lcPhase1 ρ x * lcPhase1 ρ x +
            deriv Real.smoothTransition (lcPhase ρ x) * lcPhase2 ρ x|
          ≤ |deriv (deriv Real.smoothTransition) (lcPhase ρ x)| *
              (|lcPhase1 ρ x| * |lcPhase1 ρ x|) +
            |deriv Real.smoothTransition (lcPhase ρ x)| * |lcPhase2 ρ x| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_mul, mul_assoc]
        _ ≤ s₀ * (4 / (x ^ 2 * Λ)) + s₀ * (2 / (x ^ 2 * Λ)) := by
            gcongr
        _ ≤ (6 * s₀ + 1) / (x ^ 2 * Λ) := by
            rw [mul_div_assoc', mul_div_assoc', ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b1, b2⟩ := hS (lcPhase ρ x)
    have hΛ0 : 0 < Λ := by linarith
    have hp1r : |lcPhase1 ρ x| ≤ 1 / r := (hp1 x).trans (by
      gcongr; nlinarith)
    have hp1r2 : |lcPhase1 ρ x| ≤ 1 / r ^ 2 := hp1r.trans (by
      gcongr; nlinarith)
    have hp2r : |lcPhase2 ρ x| ≤ 2 / r ^ 2 := (hp2 x).trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show (0 : ℝ) ≤ Λ by linarith)])
    constructor
    · rw [hd1, lcDeriv1, abs_mul]
      calc |deriv Real.smoothTransition (lcPhase ρ x)| * |lcPhase1 ρ x| ≤ s₀ * (1 / r ^ 2) :=
            mul_le_mul b1 hp1r2 (abs_nonneg _) hs₀
        _ ≤ (6 * s₀ + 1) / r ^ 2 := by rw [mul_div_assoc']; gcongr; linarith
    · rw [hd2, lcDeriv2]
      have hsq : |lcPhase1 ρ x| * |lcPhase1 ρ x| ≤ 1 / r ^ 2 := by
        calc |lcPhase1 ρ x| * |lcPhase1 ρ x| ≤ 1 / r * (1 / r) :=
              mul_le_mul hp1r hp1r (abs_nonneg _) (by positivity)
          _ = 1 / r ^ 2 := by ring
      calc |deriv (deriv Real.smoothTransition) (lcPhase ρ x) * lcPhase1 ρ x * lcPhase1 ρ x +
            deriv Real.smoothTransition (lcPhase ρ x) * lcPhase2 ρ x|
          ≤ |deriv (deriv Real.smoothTransition) (lcPhase ρ x)| *
              (|lcPhase1 ρ x| * |lcPhase1 ρ x|) +
            |deriv Real.smoothTransition (lcPhase ρ x)| * |lcPhase2 ρ x| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_mul, mul_assoc]
        _ ≤ s₀ * (1 / r ^ 2) + s₀ * (2 / r ^ 2) := by gcongr
        _ ≤ (6 * s₀ + 1) / r ^ 2 := by
            rw [mul_div_assoc', mul_div_assoc', ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end LogCutoff

/-! ## The dipole part of the tail -/

section Dipole

/-- The jump kernel at `σ = 1/2` is at most `3/(π x²)`. -/
theorem jumpKernel_one_half_le {x : ℝ} (hx : x ≠ 0) :
    jumpKernel (1 / 2) x ≤ 3 / (Real.pi * x ^ 2) := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  set a := x ^ 2 / 4 with ha
  have ha0 : 0 < a := by positivity
  have hG : Real.Gamma (1 - 1 / 2) = Real.sqrt Real.pi := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  -- the integrand is `√π e^{-r} r⁻² e^{-a/r}`
  have hint (r : ℝ) (hr : 0 < r) : Real.exp (-r) * r ^ (-1 - 1 / 2 : ℝ) * heatKernel r x =
      Real.sqrt Real.pi * (Real.exp (-r) * (r⁻¹ ^ 2 * Real.exp (-(a / r)))) := by
    rw [heatKernel, ← mul_assoc, mul_assoc (Real.exp (-r)), rpow_mul_sqrt_pi_div hr,
      show (-1 - 1 / 2 : ℝ) - 1 / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
      Real.rpow_natCast, inv_pow, ha, show -x ^ 2 / (4 * r) = -(x ^ 2 / 4 / r) by ring]
    ring
  have hle : |∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (-1 - 1 / 2 : ℝ) * heatKernel r x| ≤
      Real.sqrt Real.pi * (3 / a) := by
    have h1 := norm_integral_le_lintegral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun r ↦ Real.exp (-r) * r ^ (-1 - 1 / 2 : ℝ) * heatKernel r x)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
    calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ‖Real.exp (-r) * r ^ (-1 - 1 / 2 : ℝ) * heatKernel r x‖
        ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.sqrt Real.pi) *
            ENNReal.ofReal (r⁻¹ ^ 2 * Real.exp (-(a / r))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
          have hr0 : 0 < r := hr
          rw [hint r hr0, ← ENNReal.ofReal_mul hsp.le, Real.norm_eq_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have e2 : 0 ≤ r⁻¹ ^ 2 * Real.exp (-(a / r)) := by positivity
          calc |Real.sqrt Real.pi * (Real.exp (-r) * (r⁻¹ ^ 2 * Real.exp (-(a / r))))|
              = Real.sqrt Real.pi * (Real.exp (-r) * (r⁻¹ ^ 2 * Real.exp (-(a / r)))) :=
                abs_of_nonneg (by positivity)
            _ ≤ Real.sqrt Real.pi * (1 * (r⁻¹ ^ 2 * Real.exp (-(a / r)))) := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (Real.sqrt Real.pi) * ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r⁻¹ ^ 2 * Real.exp (-(a / r))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.sqrt Real.pi) * ENNReal.ofReal (3 / a) := by
          gcongr; exact lintegral_inv_sq_mul_exp_neg_div_le ha0
      _ = ENNReal.ofReal (Real.sqrt Real.pi * (3 / a)) := (ENNReal.ofReal_mul hsp.le).symm
  rw [jumpKernel, hG]
  calc 1 / 2 / (2 * Real.pi * Real.sqrt Real.pi) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (-1 - 1 / 2 : ℝ) * heatKernel r x
      ≤ 1 / 2 / (2 * Real.pi * Real.sqrt Real.pi) * (Real.sqrt Real.pi * (3 / a)) := by
        gcongr; exact (le_abs_self _).trans hle
    _ = 3 / (Real.pi * x ^ 2) := by rw [ha]; field_simp; ring

/-- `|f(u + h/2) - f(u - h/2)| ≤ B |h|` when `|f'| ≤ B` within `|h|/2` of `u`. -/
private theorem abs_shift_sub_le {f f' : ℝ → ℝ} {u h B : ℝ}
    (hd : ∀ v, |v - u| ≤ |h| / 2 → HasDerivAt f (f' v) v)
    (hb : ∀ v, |v - u| ≤ |h| / 2 → |f' v| ≤ B) :
    |f (u + h / 2) - f (u - h / 2)| ≤ B * |h| := by
  have hm1 : u - h / 2 ∈ Metric.closedBall u (|h| / 2) := by
    rw [Metric.mem_closedBall, Real.dist_eq, show u - h / 2 - u = -(h / 2) by ring, abs_neg,
      abs_div, abs_two]
  have hm2 : u + h / 2 ∈ Metric.closedBall u (|h| / 2) := by
    rw [Metric.mem_closedBall, Real.dist_eq, show u + h / 2 - u = h / 2 by ring, abs_div, abs_two]
  have hc := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := f) (f' := f')
    (s := Metric.closedBall u (|h| / 2)) (C := B)
    (fun v hv ↦ (hd v (by rwa [Metric.mem_closedBall, Real.dist_eq] at hv)).hasDerivWithinAt)
    (fun v hv ↦ by
      rw [Real.norm_eq_abs]; exact hb v (by rwa [Metric.mem_closedBall, Real.dist_eq] at hv))
    (convex_closedBall u _) hm1 hm2
  simpa only [Real.norm_eq_abs, show u + h / 2 - (u - h / 2) = h by ring] using hc

set_option maxHeartbeats 400000 in
/-- The dipole part of the tail outside `lineThreeCutoff ρ`, centred at the midpoint of the pair:
`φ(u) = w(u) A (k(u + h/2) - k(u - h/2))`, `w = lineThreeCutoff ρ`, `k = besselKernel (3/2)`.
For `|h| ≤ ρ²/8` its derivative `g` is even, vanishes on `|u| ≤ ρ²/8`, and with
`M = C |A| |h|` satisfies `|g'(x)| ≤ M/x`, `|g(x)| ≤ M x^{-1/4}` on `(0, 1]`, and
`|g(x)|, |g'(x)| ≤ M e^{-x/2}` for `x ≥ 1`; and `|φ(u)| ≤ M e^{-|u|/2}`. The constant `C` does not
depend on `ρ`: the factor `log(4/ρ²)⁻¹` of the derivatives of the cutoff absorbs the logarithms of
the kernel derivatives (`besselKernel_three_halves_deriv_le`). -/
theorem lineThree_dipole_facts :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ h A : ℝ, 0 < ρ → ρ ≤ 1 → |h| ≤ ρ ^ 2 / 8 →
      ∃ g g' : ℝ → ℝ,
        (∀ u, HasDerivAt (fun u ↦ lineThreeCutoff ρ u *
          (A * (besselKernel (3 / 2) (u + h / 2) - besselKernel (3 / 2) (u - h / 2)))) (g u) u) ∧
        (∀ u, HasDerivAt g (g' u) u) ∧ (∀ u, g (-u) = g u) ∧
        (∀ u, |u| ≤ ρ ^ 2 / 8 → g u = 0) ∧
        (∀ x, 0 < x → |g' x| ≤ C * |A| * |h| / x) ∧
        (∀ x, 1 ≤ x → |g' x| ≤ C * |A| * |h| * Real.exp (-x / 2)) ∧
        (∀ x, 0 < x → x ≤ 1 → |g x| ≤ C * |A| * |h| * x ^ (-(1 / 4) : ℝ)) ∧
        (∀ x, 1 ≤ x → |g x| ≤ C * |A| * |h| * Real.exp (-x / 2)) ∧
        (∀ u, |lineThreeCutoff ρ u *
          (A * (besselKernel (3 / 2) (u + h / 2) - besselKernel (3 / 2) (u - h / 2)))| ≤
            C * |A| * |h| * Real.exp (-|u| / 2)) := by
  have h0 : (1 : ℝ) / 2 < 3 / 2 := by norm_num
  set k := besselKernel (3 / 2) with hkdef
  set k₁ := iteratedDeriv 1 k with hk₁
  set k₂ := iteratedDeriv 2 k with hk₂
  set k₃ := iteratedDeriv 3 k with hk₃
  obtain ⟨s, hs1, hwf⟩ := lineThreeCutoff_facts
  have hkneg (x : ℝ) : k (-x) = k x := besselKernel_neg _ x
  obtain ⟨Kk, hKk, hsharp⟩ := besselKernel_three_halves_deriv_le
  obtain ⟨κ, hκ⟩ := besselKernel_deriv_bounds h0 (x₀ := 1 / 2) (by norm_num)
  set κ' := |κ| with hκ'
  have hκ0 : 0 ≤ κ' := abs_nonneg _
  have hdecay (l : ℕ) (hl : l ≤ 3) (y : ℝ) (hy : 1 / 2 ≤ |y|) :
      |iteratedDeriv l k y| ≤ κ' * Real.exp (-|y| / 2) :=
    ((hκ y hy).2 l hl).trans (mul_le_mul_of_nonneg_right (le_abs_self κ) (Real.exp_pos _).le)
  -- derivatives of the kernel off the origin
  have hkd (y : ℝ) (hy : y ≠ 0) : HasDerivAt k (k₁ y) y ∧ HasDerivAt k₁ (k₂ y) y ∧
      HasDerivAt k₂ (k₃ y) y := by
    obtain ⟨-, -, -, hD, -⟩ := besselKernel_cutoff_facts h0 (δ := 8 * |y|) (by positivity)
    have hy8 : 8 * |y| / 8 ≤ |y| := by linarith
    refine ⟨?_, hD 1 (by norm_num) y hy8, hD 2 (by norm_num) y hy8⟩
    have := hD 0 (by norm_num) y hy8
    rwa [iteratedDeriv_zero] at this
  -- parity of the kernel derivatives
  have hkev : (fun x ↦ k (-x)) = k := funext fun x ↦ besselKernel_neg _ x
  have hk1odd (y : ℝ) : k₁ (-y) = -k₁ y := by
    have := iteratedDeriv_comp_neg 1 k y
    rw [hkev] at this
    rw [hk₁, this]; simp
  -- `x e^{-x/2} ≤ 1`
  have hxe (x : ℝ) (hx : 0 ≤ x) : x * Real.exp (-x / 2) ≤ 1 := by
    have h := Real.quadratic_le_exp_of_nonneg (x := x / 2) (by positivity)
    rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos _)]
    nlinarith
  set C₁ := Kk * (3 * s / 2 + 1) * 6 with hC₁
  set C₂ := Kk * (14 * s + 2) with hC₂
  set C₃ := Kk * 9 / 2 * Real.exp (1 / 2) with hC₃
  set C₄ := κ' * Real.exp (1 / 4) with hC₄
  refine ⟨max (max C₁ C₂) (max C₃ C₄), by positivity, fun ρ h A hρ hρ1 hh ↦ ?_⟩
  set C := max (max C₁ C₂) (max C₃ C₄) with hC
  obtain ⟨hwC, hwev, hw1odd, hw01, hwd1, hwd2, hwz, hwone, hwb, -⟩ := hwf ρ hρ hρ1
  set w := lineThreeCutoff ρ with hw
  set r := ρ ^ 2 / 8 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 8 := by rw [hr]; nlinarith [pow_le_one₀ hρ.le hρ1 (n := 2)]
  set Λ := Real.log (4 / ρ ^ 2) with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_log_four_div_sq hρ hρ1
  set w₁ := deriv w with hw₁
  set w₂ := deriv (deriv w) with hw₂
  -- the shifted differences
  set D : ℝ → ℝ := fun u ↦ k (u + h / 2) - k (u - h / 2) with hD
  set D₁ : ℝ → ℝ := fun u ↦ k₁ (u + h / 2) - k₁ (u - h / 2) with hD₁
  set D₂ : ℝ → ℝ := fun u ↦ k₂ (u + h / 2) - k₂ (u - h / 2) with hD₂
  set g : ℝ → ℝ := fun u ↦ A * (w₁ u * D u + w u * D₁ u) with hg
  set g' : ℝ → ℝ := fun u ↦ A * (w₂ u * D u + 2 * (w₁ u * D₁ u) + w u * D₂ u) with hg'
  have hr3 : r < r * 3 / 2 := by linarith
  have hfar (u : ℝ) (hu : r * 3 / 2 ≤ |u|) (v : ℝ) (hv : |v - u| ≤ |h| / 2) :
      |u| / 2 ≤ |v| ∧ |v| ≤ 3 * |u| / 2 ∧ v ≠ 0 := by
    have h1 : |h| / 2 ≤ |u| / 2 := by linarith
    have h2 := abs_sub_abs_le_abs_sub v u
    have h3 := abs_sub_abs_le_abs_sub u v
    rw [abs_sub_comm] at h3
    have hu0 : 0 < |u| := by linarith
    exact ⟨by linarith, by linarith, abs_pos.mp (by linarith)⟩
  -- derivatives of the differences away from the pair
  have hDd (u : ℝ) (hu : r * 3 / 2 ≤ |u|) :
      HasDerivAt D (D₁ u) u ∧ HasDerivAt D₁ (D₂ u) u := by
    have hp := (hfar u hu (u + h / 2) (by
      rw [show u + h / 2 - u = h / 2 by ring, abs_div, abs_two])).2.2
    have hm := (hfar u hu (u - h / 2) (by
      rw [show u - h / 2 - u = -(h / 2) by ring, abs_neg, abs_div, abs_two])).2.2
    obtain ⟨p0, p1, -⟩ := hkd _ hp
    obtain ⟨m0, m1, -⟩ := hkd _ hm
    exact ⟨(p0.comp_add_const u (h / 2)).sub (m0.comp_sub_const u (h / 2)),
      (p1.comp_add_const u (h / 2)).sub (m1.comp_sub_const u (h / 2))⟩
  -- near the pair everything vanishes
  have hU : IsOpen {y : ℝ | |y| < r * 3 / 2} := isOpen_lt continuous_abs continuous_const
  have hnear (u : ℝ) (hu : |u| < r * 3 / 2) :
      (fun y ↦ w y * (A * D y)) =ᶠ[𝓝 u] (fun _ ↦ 0) ∧ g =ᶠ[𝓝 u] (fun _ ↦ 0) ∧
        g u = 0 ∧ g' u = 0 := by
    have hz (y : ℝ) (hy : |y| < r * 3 / 2) := hwz y hy
    refine ⟨eventually_of_mem (hU.mem_nhds hu) fun y hy ↦ by
        simp only [(hz y hy).1, zero_mul],
      eventually_of_mem (hU.mem_nhds hu) fun y hy ↦ by
        simp only [hg, (hz y hy).1, (hz y hy).2.1, zero_mul, add_zero, mul_zero],
      by simp only [hg, (hz u hu).1, (hz u hu).2.1, zero_mul, add_zero, mul_zero],
      by simp only [hg', (hz u hu).1, (hz u hu).2.1, (hz u hu).2.2, zero_mul, add_zero,
        mul_zero]⟩
  have hφd (u : ℝ) : HasDerivAt (fun y ↦ w y * (A * D y)) (g u) u := by
    rcases lt_or_ge |u| (r * 3 / 2) with hu | hu
    · obtain ⟨e1, -, e3, -⟩ := hnear u hu
      rw [e3]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq e1
    · have h1 := (hwd1 u).mul ((hDd u hu).1.const_mul A)
      refine h1.congr_deriv ?_
      simp only [hg, hw₁]; ring
  have hgd (u : ℝ) : HasDerivAt g (g' u) u := by
    rcases lt_or_ge |u| (r * 3 / 2) with hu | hu
    · obtain ⟨-, e2, -, e4⟩ := hnear u hu
      rw [e4]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq e2
    · obtain ⟨d0, d1⟩ := hDd u hu
      have h1 := (((hwd2 u).mul d0).add ((hwd1 u).mul d1)).const_mul A
      refine h1.congr_deriv ?_
      simp only [hg', hw₁, hw₂]; ring
  have hgev (u : ℝ) : g (-u) = g u := by
    have e1 : D (-u) = -D u := by
      simp only [hD]
      rw [show -u + h / 2 = -(u - h / 2) by ring, show -u - h / 2 = -(u + h / 2) by ring,
        hkneg, hkneg]
      ring
    have e2 : D₁ (-u) = D₁ u := by
      simp only [hD₁]
      rw [show -u + h / 2 = -(u - h / 2) by ring, show -u - h / 2 = -(u + h / 2) by ring,
        hk1odd, hk1odd]
      ring
    simp only [hg]
    rw [e1, e2, hwev, hw1odd]
    ring
  -- the kernel bounds along the segment, for `|u| ≥ 3r/2`
  set ℓ : ℝ → ℝ := fun u ↦ 1 + Real.log 2 + |Real.log (|u|)| with hℓ
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hseg (u : ℝ) (hu : r * 3 / 2 ≤ |u|) (hu1 : |u| ≤ 1) (v : ℝ) (hv : |v - u| ≤ |h| / 2) :
      |k₁ v| ≤ Kk * (3 * |u| / 2) * ℓ u ∧ |k₂ v| ≤ Kk * ℓ u ∧ |k₃ v| ≤ Kk * 2 / |u| := by
    obtain ⟨a1, a2, a3⟩ := hfar u hu v hv
    have hu0 : 0 < |u| := by linarith
    have hv0 : 0 < |v| := abs_pos.mpr a3
    obtain ⟨s1, s2, s3⟩ := hsharp v a3 (by linarith)
    have hlv : |Real.log (|v|)| ≤ |Real.log (|u|)| + Real.log 2 := by
      have hq : Real.log |v| - Real.log |u| = Real.log (|v| / |u|) := (Real.log_div hv0.ne'
        hu0.ne').symm
      have hq1 : |Real.log (|v| / |u|)| ≤ Real.log 2 := by
        rw [abs_le]
        constructor
        · rw [neg_le, ← Real.log_inv, inv_div]
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ hv0]; linarith
        · refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ hu0]; linarith
      have := abs_sub_abs_le_abs_sub (Real.log |v|) (Real.log |u|)
      rw [hq] at this
      linarith
    have hlv' : 1 + |Real.log (|v|)| ≤ ℓ u := by simp only [hℓ]; linarith
    refine ⟨s1.trans ?_, s2.trans (mul_le_mul_of_nonneg_left hlv' hKk), s3.trans ?_⟩
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hKk) hlv' (by positivity)
        (by positivity)
    · rw [div_eq_mul_one_div Kk, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ hv0 hu0]; linarith) hKk
  -- `ℓ / Λ ≤ 4` on `3r/2 ≤ |u| ≤ 1`, and `ℓ ≤ 6 |u|^{-1/4}` on `0 < |u| ≤ 1`.
  have hℓΛ (u : ℝ) (hu : r * 3 / 2 ≤ |u|) (hu1 : |u| ≤ 1) : ℓ u ≤ 4 * Λ := by
    have hu0 : 0 < |u| := by linarith
    have h1 : |Real.log (|u|)| = Real.log |u|⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1), Real.log_inv]
    have h2 : Real.log |u|⁻¹ ≤ Real.log r⁻¹ :=
      Real.log_le_log (by positivity) (inv_anti₀ hr0 (by linarith))
    have h3 : Real.log r⁻¹ = Real.log 2 + Λ := by
      rw [hr, hΛ, inv_div, ← Real.log_mul two_ne_zero (by positivity)]
      congr 1; field_simp; norm_num
    simp only [hℓ]
    linarith
  have hℓpow (u : ℝ) (hu0 : 0 < |u|) (hu1 : |u| ≤ 1) : ℓ u ≤ 6 * |u| ^ (-(1 / 4) : ℝ) := by
    have h1 : |Real.log (|u|)| = Real.log |u|⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1), Real.log_inv]
    have h2 := Real.log_le_rpow_div (x := |u|⁻¹) (ε := 1 / 4) (by positivity) (by norm_num)
    have h3 : |u|⁻¹ ^ (1 / 4 : ℝ) = |u| ^ (-(1 / 4) : ℝ) := by
      rw [Real.inv_rpow hu0.le, Real.rpow_neg hu0.le]
    have h4 : 1 ≤ |u| ^ (-(1 / 4) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by norm_num)
    simp only [hℓ]
    rw [h1]
    rw [h3] at h2
    linarith
  have hulog (u : ℝ) (hu0 : 0 < |u|) (hu1 : |u| ≤ 1) : 3 * |u| / 2 * ℓ u ≤ 9 / 2 := by
    have h1 : |Real.log (|u|)| * |u| ≤ 1 := by
      have := Real.abs_log_mul_self_lt |u| hu0 hu1
      rw [abs_mul, abs_of_pos hu0] at this
      linarith
    simp only [hℓ]
    nlinarith
  -- far from the origin
  have hseg' (u : ℝ) (hu : 1 ≤ |u|) (v : ℝ) (hv : |v - u| ≤ |h| / 2) (l : ℕ) (hl : l ≤ 3) :
      |iteratedDeriv l k v| ≤ κ' * Real.exp (1 / 4) * Real.exp (-|u| / 2) := by
    have hh8 : |h| / 2 ≤ 1 / 4 := by linarith
    have h1 : |u| - 1 / 4 ≤ |v| := by
      have := abs_sub_abs_le_abs_sub u v
      rw [abs_sub_comm] at this
      linarith
    refine (hdecay l hl v (by linarith)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    linarith
  have hwone' (u : ℝ) (hu : 1 ≤ |u|) := hwone u (by linarith)
  refine ⟨g, g', hφd, hgd, hgev, fun u hu ↦ (hnear u (by linarith)).2.2.1, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx hx1 ↦ ?_, fun x hx ↦ ?_, fun u ↦ ?_⟩
  · -- `|g'(x)| ≤ M/x`
    rcases lt_or_ge |x| (r * 3 / 2) with hu | hu
    · rw [(hnear x hu).2.2.2, abs_zero]; positivity
    rcases le_or_gt x 1 with hx1 | hx1
    · have hax : |x| = x := abs_of_pos hx
      have hx1' : |x| ≤ 1 := by rw [hax]; exact hx1
      have b0 := abs_shift_sub_le (f := k) (f' := k₁) (u := x) (h := h)
        (fun v hv ↦ (hkd v (hfar x hu v hv).2.2).1) (fun v hv ↦ (hseg x hu hx1' v hv).1)
      have b1 := abs_shift_sub_le (f := k₁) (f' := k₂) (u := x) (h := h)
        (fun v hv ↦ (hkd v (hfar x hu v hv).2.2).2.1) (fun v hv ↦ (hseg x hu hx1' v hv).2.1)
      have b2 := abs_shift_sub_le (f := k₂) (f' := k₃) (u := x) (h := h)
        (fun v hv ↦ (hkd v (hfar x hu v hv).2.2).2.2) (fun v hv ↦ (hseg x hu hx1' v hv).2.2)
      obtain ⟨wb1, wb2⟩ := hwb x hx.ne'
      have hℓx := hℓΛ x hu hx1'
      rw [hax] at b0 b2 wb1
      have hw' : |w x| ≤ 1 := by rw [abs_of_nonneg (hw01 x).1]; exact (hw01 x).2
      have hΛ0 : 0 < Λ := by linarith
      have hℓ0 : 0 ≤ ℓ x := by simp only [hℓ]; positivity
      have e : |g' x| ≤ |A| * (|w₂ x| * |D x| + 2 * (|w₁ x| * |D₁ x|) + |w x| * |D₂ x|) := by
        simp only [hg']
        rw [abs_mul]
        gcongr
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) ?_)
        · rw [abs_mul, abs_mul, abs_mul, abs_two]
        · rw [abs_mul]
      refine e.trans ?_
      have t1 : |w₂ x| * |D x| ≤ Kk * (3 * s / 2) * 4 * |h| / x := by
        calc |w₂ x| * |D x| ≤ s / (x ^ 2 * Λ) * (Kk * (3 * x / 2) * ℓ x * |h|) :=
              mul_le_mul wb2 b0 (abs_nonneg _) (by positivity)
          _ = Kk * (3 * s / 2) * (ℓ x / Λ) * |h| / x := by field_simp
          _ ≤ Kk * (3 * s / 2) * 4 * |h| / x := by
              gcongr; rw [div_le_iff₀ hΛ0]; linarith
      have t2 : |w₁ x| * |D₁ x| ≤ Kk * s * 4 * |h| / x := by
        calc |w₁ x| * |D₁ x| ≤ s / (x * Λ) * (Kk * ℓ x * |h|) :=
              mul_le_mul wb1 b1 (abs_nonneg _) (by positivity)
          _ = Kk * s * (ℓ x / Λ) * |h| / x := by field_simp
          _ ≤ Kk * s * 4 * |h| / x := by
              gcongr; rw [div_le_iff₀ hΛ0]; linarith
      have t3 : |w x| * |D₂ x| ≤ Kk * 2 * |h| / x := by
        calc |w x| * |D₂ x| ≤ 1 * (Kk * 2 / x * |h|) := mul_le_mul hw' b2 (abs_nonneg _) zero_le_one
          _ = Kk * 2 * |h| / x := by ring
      have hCC : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      calc |A| * (|w₂ x| * |D x| + 2 * (|w₁ x| * |D₁ x|) + |w x| * |D₂ x|)
          ≤ |A| * (Kk * (3 * s / 2) * 4 * |h| / x + 2 * (Kk * s * 4 * |h| / x) +
              Kk * 2 * |h| / x) := by gcongr
        _ = C₂ * |A| * |h| / x := by rw [hC₂]; ring
        _ ≤ C * |A| * |h| / x := by gcongr
    · have hx1' : 1 ≤ |x| := by rw [abs_of_pos hx]; exact hx1.le
      obtain ⟨e0, e1, e2⟩ := hwone' x hx1'
      have b2 := abs_shift_sub_le (f := k₂) (f' := k₃) (u := x) (h := h)
        (fun v hv ↦ (hkd v (by
          intro hv0; rw [hv0, zero_sub, abs_neg] at hv; linarith [abs_nonneg h])).2.2)
        (fun v hv ↦ hseg' x hx1' v hv 3 le_rfl)
      have hg'x : g' x = A * D₂ x := by simp only [hg', e0, e1, e2]; ring
      rw [hg'x, abs_mul, abs_of_pos hx] at *
      have hxe' := hxe x hx.le
      have hCC : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc |A| * |D₂ x| ≤ |A| * (κ' * Real.exp (1 / 4) * Real.exp (-x / 2) * |h|) := by gcongr
        _ = C₄ * |A| * |h| * Real.exp (-x / 2) := by rw [hC₄]; ring
        _ ≤ C₄ * |A| * |h| / x := by
            rw [le_div_iff₀ hx]
            have : 0 ≤ C₄ * |A| * |h| := by positivity
            nlinarith
        _ ≤ C * |A| * |h| / x := by gcongr
  · -- `|g'(x)| ≤ M e^{-x/2}` for `x ≥ 1`
    have hx0 : 0 < x := by linarith
    have hx1' : 1 ≤ |x| := by rw [abs_of_pos hx0]; exact hx
    obtain ⟨e0, e1, e2⟩ := hwone' x hx1'
    have b2 := abs_shift_sub_le (f := k₂) (f' := k₃) (u := x) (h := h)
      (fun v hv ↦ (hkd v (by
        intro hv0; rw [hv0, zero_sub, abs_neg] at hv; linarith [abs_nonneg h])).2.2)
      (fun v hv ↦ hseg' x hx1' v hv 3 le_rfl)
    have hg'x : g' x = A * D₂ x := by simp only [hg', e0, e1, e2]; ring
    rw [hg'x, abs_mul, abs_of_pos hx0] at *
    have hCC : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc |A| * |D₂ x| ≤ |A| * (κ' * Real.exp (1 / 4) * Real.exp (-x / 2) * |h|) := by gcongr
      _ = C₄ * |A| * |h| * Real.exp (-x / 2) := by rw [hC₄]; ring
      _ ≤ C * |A| * |h| * Real.exp (-x / 2) := by gcongr
  · -- `|g(x)| ≤ M x^{-1/4}` on `(0, 1]`
    have hax : |x| = x := abs_of_pos hx
    rcases lt_or_ge |x| (r * 3 / 2) with hu | hu
    · rw [(hnear x hu).2.2.1, abs_zero]; positivity
    have hx1' : |x| ≤ 1 := by rw [hax]; exact hx1
    have b0 := abs_shift_sub_le (f := k) (f' := k₁) (u := x) (h := h)
      (fun v hv ↦ (hkd v (hfar x hu v hv).2.2).1) (fun v hv ↦ (hseg x hu hx1' v hv).1)
    have b1 := abs_shift_sub_le (f := k₁) (f' := k₂) (u := x) (h := h)
      (fun v hv ↦ (hkd v (hfar x hu v hv).2.2).2.1) (fun v hv ↦ (hseg x hu hx1' v hv).2.1)
    obtain ⟨wb1, -⟩ := hwb x hx.ne'
    have hℓx := hℓpow x (by rw [hax]; exact hx) hx1'
    rw [hax] at b0 wb1 hℓx
    have hw' : |w x| ≤ 1 := by rw [abs_of_nonneg (hw01 x).1]; exact (hw01 x).2
    have hΛ0 : 0 < Λ := by linarith
    have hℓ0 : 0 ≤ ℓ x := by simp only [hℓ]; positivity
    have e : |g x| ≤ |A| * (|w₁ x| * |D x| + |w x| * |D₁ x|) := by
      simp only [hg]
      rw [abs_mul]
      gcongr
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    refine e.trans ?_
    have t1 : |w₁ x| * |D x| ≤ Kk * (3 * s / 2) * ℓ x * |h| := by
      calc |w₁ x| * |D x| ≤ s / (x * Λ) * (Kk * (3 * x / 2) * ℓ x * |h|) :=
            mul_le_mul wb1 b0 (abs_nonneg _) (by positivity)
        _ = Kk * (3 * s / 2) * ℓ x * |h| / Λ := by field_simp
        _ ≤ Kk * (3 * s / 2) * ℓ x * |h| := div_le_self (by positivity) hΛ1
    have t2 : |w x| * |D₁ x| ≤ Kk * ℓ x * |h| := by
      calc |w x| * |D₁ x| ≤ 1 * (Kk * ℓ x * |h|) := mul_le_mul hw' b1 (abs_nonneg _) zero_le_one
        _ = _ := by ring
    have hCC : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    calc |A| * (|w₁ x| * |D x| + |w x| * |D₁ x|)
        ≤ |A| * (Kk * (3 * s / 2) * ℓ x * |h| + Kk * ℓ x * |h|) := by gcongr
      _ = Kk * (3 * s / 2 + 1) * |A| * |h| * ℓ x := by ring
      _ ≤ Kk * (3 * s / 2 + 1) * |A| * |h| * (6 * x ^ (-(1 / 4) : ℝ)) := by gcongr
      _ = C₁ * |A| * |h| * x ^ (-(1 / 4) : ℝ) := by rw [hC₁]; ring
      _ ≤ C * |A| * |h| * x ^ (-(1 / 4) : ℝ) := by gcongr
  · -- `|g(x)| ≤ M e^{-x/2}` for `x ≥ 1`
    have hx0 : 0 < x := by linarith
    have hx1' : 1 ≤ |x| := by rw [abs_of_pos hx0]; exact hx
    obtain ⟨e0, e1, -⟩ := hwone' x hx1'
    have b1 := abs_shift_sub_le (f := k₁) (f' := k₂) (u := x) (h := h)
      (fun v hv ↦ (hkd v (by
        intro hv0; rw [hv0, zero_sub, abs_neg] at hv; linarith [abs_nonneg h])).2.1)
      (fun v hv ↦ hseg' x hx1' v hv 2 (by norm_num))
    have hgx : g x = A * D₁ x := by simp only [hg, e0, e1]; ring
    rw [hgx, abs_mul, abs_of_pos hx0] at *
    have hCC : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc |A| * |D₁ x| ≤ |A| * (κ' * Real.exp (1 / 4) * Real.exp (-x / 2) * |h|) := by gcongr
      _ = C₄ * |A| * |h| * Real.exp (-x / 2) := by rw [hC₄]; ring
      _ ≤ C * |A| * |h| * Real.exp (-x / 2) := by gcongr
  · -- `|φ(u)| ≤ M e^{-|u|/2}`
    rcases lt_or_ge |u| (r * 3 / 2) with hu | hu
    · rw [(hwz u hu).1, zero_mul, abs_zero]; positivity
    have hw' : |w u| ≤ 1 := by rw [abs_of_nonneg (hw01 u).1]; exact (hw01 u).2
    rcases le_or_gt |u| 1 with hu1 | hu1
    · have hu0 : 0 < |u| := by linarith
      have b0 := abs_shift_sub_le (f := k) (f' := k₁) (u := u) (h := h)
        (fun v hv ↦ (hkd v (hfar u hu v hv).2.2).1) (fun v hv ↦ (hseg u hu hu1 v hv).1)
      have hb := hulog u hu0 hu1
      have he : 1 ≤ Real.exp (1 / 2) * Real.exp (-|u| / 2) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hCC : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc |w u * (A * D u)| = |w u| * (|A| * |D u|) := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (|A| * (Kk * (3 * |u| / 2) * ℓ u * |h|)) :=
            mul_le_mul hw' (mul_le_mul_of_nonneg_left b0 (abs_nonneg _)) (by positivity)
              zero_le_one
        _ = Kk * (3 * |u| / 2 * ℓ u) * |A| * |h| := by ring
        _ ≤ Kk * (9 / 2) * |A| * |h| * (Real.exp (1 / 2) * Real.exp (-|u| / 2)) := by
            have : 0 ≤ Kk * |A| * |h| := by positivity
            nlinarith
        _ = C₃ * |A| * |h| * Real.exp (-|u| / 2) := by rw [hC₃]; ring
        _ ≤ C * |A| * |h| * Real.exp (-|u| / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC
              (abs_nonneg _)) (abs_nonneg _)) (Real.exp_pos _).le
    · have b0 := abs_shift_sub_le (f := k) (f' := k₁) (u := u) (h := h)
        (fun v hv ↦ (hkd v (by
          intro hv0; rw [hv0, zero_sub, abs_neg] at hv; linarith [abs_nonneg h,
            abs_nonneg u])).1)
        (fun v hv ↦ hseg' u hu1.le v hv 1 (by norm_num))
      have hCC : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc |w u * (A * D u)| = |w u| * (|A| * |D u|) := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (|A| * (κ' * Real.exp (1 / 4) * Real.exp (-|u| / 2) * |h|)) :=
            mul_le_mul hw' (mul_le_mul_of_nonneg_left b0 (abs_nonneg _)) (by positivity)
              zero_le_one
        _ = C₄ * |A| * |h| * Real.exp (-|u| / 2) := by rw [hC₄]; ring
        _ ≤ C * |A| * |h| * Real.exp (-|u| / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC
              (abs_nonneg _)) (abs_nonneg _)) (Real.exp_pos _).le

end Dipole

/-! ## The `H^{3/2}` bound -/

section Bound

/-- The `H^{3/2}` weight through the key identity at `σ = 1/2`: for `ψ ∈ C²` with derivatives of
order `≤ 2` in `L¹ ∩ L²`, `|U|² (1 + τ²)^{3/2}` is integrable and
`2π ∫ |U|² (1 + τ²)^{3/2} ≤ ‖ψ‖² + ‖ψ'‖² + 𝓔_{1/2}(ψ')`, where `U = angularInvFourier ψ`. -/
theorem two_pi_mul_integral_weight_three_halves_le {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (hi : ∀ l ≤ 2, Integrable (iteratedDeriv l ψ)) (h2 : ∀ l ≤ 2, MemLp (iteratedDeriv l ψ) 2) :
    Integrable (fun τ : ℝ ↦ ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ ((3 : ℝ) / 2)) ∧
    2 * Real.pi * ∫ τ, ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ ((3 : ℝ) / 2) ≤
      (∫ t, ‖ψ t‖ ^ 2) + (∫ t, ‖deriv ψ t‖ ^ 2) +
        (besselEnergy (1 / 2) (deriv ψ)).toReal := by
  obtain ⟨-, -, hUw, -⟩ := weighted_plancherel_two hψ hi h2
  have hd0 : Differentiable ℝ ψ := by
    simpa using hψ.differentiable_iteratedDeriv 0 (by norm_num)
  have hi0 : Integrable ψ := by simpa using hi 0 (by norm_num)
  have hi1 : Integrable (deriv ψ) := by simpa [iteratedDeriv_one] using hi 1 (by norm_num)
  have hm0 : MemLp ψ 2 := by simpa using h2 0 (by norm_num)
  have hm1 : MemLp (deriv ψ) 2 := by simpa [iteratedDeriv_one] using h2 1 (by norm_num)
  set U := angularInvFourier ψ with hU
  set V := angularInvFourier (deriv ψ) with hV
  have hUc : Continuous U := continuous_const.mul (continuous_integral_mul_cexp_neg hi0)
  have hVc : Continuous V := continuous_const.mul (continuous_integral_mul_cexp_neg hi1)
  have hnV (τ : ℝ) : ‖V τ‖ ^ 2 = τ ^ 2 * ‖U τ‖ ^ 2 := by
    rw [hV, angularInvFourier_deriv hd0 hi0 hi1 τ, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
  have hw0 (τ : ℝ) : 0 < 1 + τ ^ 2 := by positivity
  have hsplit (τ : ℝ) : ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ ((3 : ℝ) / 2) =
      (1 + τ ^ 2) ^ ((1 : ℝ) / 2) * ‖U τ‖ ^ 2 + (1 + τ ^ 2) ^ ((1 : ℝ) / 2) * ‖V τ‖ ^ 2 := by
    rw [hnV, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add (hw0 τ), Real.rpow_one]
    ring
  have hle1 (τ : ℝ) : (1 + τ ^ 2) ^ ((1 : ℝ) / 2) ≤ 1 + τ ^ 2 :=
    Real.rpow_le_self_of_one_le (by nlinarith [sq_nonneg τ]) (by norm_num)
  have hle2 (τ : ℝ) : 1 + τ ^ 2 ≤ (1 + τ ^ 2) ^ 2 := by nlinarith [sq_nonneg τ]
  have iU : Integrable fun τ ↦ ‖U τ‖ ^ 2 := integrable_norm_angularInvFourier_sq hi0 hm0
  have iV : Integrable fun τ ↦ ‖V τ‖ ^ 2 := integrable_norm_angularInvFourier_sq hi1 hm1
  have hcw : Continuous fun τ : ℝ ↦ (1 + τ ^ 2) ^ ((1 : ℝ) / 2) :=
    continuous_one_add_sq_rpow _
  have I1 : Integrable fun τ ↦ (1 + τ ^ 2) ^ ((1 : ℝ) / 2) * ‖U τ‖ ^ 2 := by
    refine hUw.mono' (hcw.mul (hUc.norm.pow 2)).aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left ((hle1 τ).trans (hle2 τ)) (by positivity)
  have I2 : Integrable fun τ ↦ (1 + τ ^ 2) ^ ((1 : ℝ) / 2) * ‖V τ‖ ^ 2 := by
    refine hUw.mono' (hcw.mul (hVc.norm.pow 2)).aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), hnV]
    have h1 : τ ^ 2 ≤ 1 + τ ^ 2 := by linarith
    calc (1 + τ ^ 2) ^ ((1 : ℝ) / 2) * (τ ^ 2 * ‖U τ‖ ^ 2) ≤
          (1 + τ ^ 2) * ((1 + τ ^ 2) * ‖U τ‖ ^ 2) := by gcongr; exact hle1 τ
      _ = ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 := by ring
  have hint : Integrable fun τ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ ((3 : ℝ) / 2) :=
    (I1.add I2).congr (ae_of_all _ fun τ ↦ (hsplit τ).symm)
  refine ⟨hint, ?_⟩
  have e1 : ∫ τ, (1 + τ ^ 2) ^ ((1 : ℝ) / 2) * ‖U τ‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * (∫ t, ‖ψ t‖ ^ 2) + (2 * Real.pi)⁻¹ * ∫ t, ‖deriv ψ t‖ ^ 2 := by
    rw [← integral_norm_angularInvFourier_sq hi0 hm0, ← integral_norm_angularInvFourier_sq hi1 hm1,
      ← integral_add iU iV]
    refine integral_mono I1 (iU.add iV) fun τ ↦ ?_
    rw [hnV]
    calc (1 + τ ^ 2) ^ ((1 : ℝ) / 2) * ‖U τ‖ ^ 2 ≤ (1 + τ ^ 2) * ‖U τ‖ ^ 2 := by
          gcongr; exact hle1 τ
      _ = _ := by ring
  have e2 : ∫ τ, (1 + τ ^ 2) ^ ((1 : ℝ) / 2) * ‖V τ‖ ^ 2 =
      (2 * Real.pi)⁻¹ * (besselEnergy (1 / 2) (deriv ψ)).toReal :=
    integral_weight_mul_norm_sq_eq_besselEnergy (by norm_num) (by norm_num) hi1 hm1
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add I1 I2, e2]
  calc 2 * Real.pi * ((∫ τ, (1 + τ ^ 2) ^ ((1 : ℝ) / 2) * ‖U τ‖ ^ 2) +
        (2 * Real.pi)⁻¹ * (besselEnergy (1 / 2) (deriv ψ)).toReal)
      ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * (∫ t, ‖ψ t‖ ^ 2) + (2 * Real.pi)⁻¹ *
          (∫ t, ‖deriv ψ t‖ ^ 2) + (2 * Real.pi)⁻¹ * (besselEnergy (1 / 2) (deriv ψ)).toReal) := by
        gcongr
    _ = _ := by field_simp

/-- The Bessel energy at `σ = 1/2` of a translate `G = g(· - c)` of an even real function `g` of
logarithmic size (the hypotheses of `lintegral_sq_sub_div_sq_le_of_log`) is
`O(M² (1 + log r⁻¹))`. -/
theorem besselEnergy_one_half_le_of_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r M c : ℝ) (G : ℝ → ℂ) (g g' : ℝ → ℝ), 0 < r → r ≤ 1 → 0 ≤ M →
      (∀ t, G t = ((g (t - c) : ℝ) : ℂ)) → Continuous g →
      (∀ x, g (-x) = g x) → (∀ x, |x| ≤ r → g x = 0) →
      (∀ x, 0 < x → HasDerivAt g (g' x) x) → (∀ x, 0 < x → |g' x| ≤ M / x) →
      (∀ x, 1 ≤ x → |g' x| ≤ M * Real.exp (-x / 2)) →
      (∀ x, 0 < x → x ≤ 1 → |g x| ≤ M * x ^ (-(1 / 4) : ℝ)) →
      (∀ x, 1 ≤ x → |g x| ≤ M * Real.exp (-x / 2)) →
      besselEnergy (1 / 2) G ≤ ENNReal.ofReal (C * M ^ 2 * (1 + Real.log r⁻¹)) := by
  obtain ⟨CG, hCG, hgag⟩ := lintegral_sq_sub_div_sq_le_of_log
  obtain ⟨CL, hCL, hL2⟩ := lintegral_sq_le_of_log_bounds
  refine ⟨CL + 3 / (2 * Real.pi) * CG, by positivity, fun r M c G g g' hr hr1 hM hG hgc hev hzero
    hd hdb hd1 hgs hg1 ↦ ?_⟩
  have hL0 : 0 ≤ Real.log r⁻¹ := Real.log_nonneg (one_le_inv₀ hr |>.mpr hr1)
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the square integral
  have t1 : ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (CL * M ^ 2) := by
    have e : (fun ξ ↦ ‖G ξ‖ₑ ^ 2) = fun ξ ↦ ENNReal.ofReal (g (ξ - c) ^ 2) := by
      funext ξ
      rw [hG, enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e, lintegral_sub_right_eq_self (fun ξ ↦ ENNReal.ofReal (g ξ ^ 2)) c]
    exact hL2 M g hev hgs hg1
  -- the jump part
  set F : ℝ → ℝ → ℝ≥0∞ := fun t u ↦ ENNReal.ofReal ((g t - g u) ^ 2 / (t - u) ^ 2) with hF
  have hpt (t u : ℝ) : ‖G t - G u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel (1 / 2) (t - u)) ≤
      ENNReal.ofReal (3 / Real.pi) * F (t - c) (u - c) := by
    rw [hG, hG, enorm_ofReal_sub_sq, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne t u with rfl | htu
    · simp
    · have hJ := jumpKernel_one_half_le (sub_ne_zero.mpr htu)
      have hd0 : 0 < (t - u) ^ 2 := by
        have : t - u ≠ 0 := sub_ne_zero.mpr htu
        positivity
      rw [show t - c - (u - c) = t - u by ring]
      calc (g (t - c) - g (u - c)) ^ 2 * jumpKernel (1 / 2) (t - u)
          ≤ (g (t - c) - g (u - c)) ^ 2 * (3 / (Real.pi * (t - u) ^ 2)) := by gcongr
        _ = 3 / Real.pi * ((g (t - c) - g (u - c)) ^ 2 / (t - u) ^ 2) := by field_simp
  have t2 : ∫⁻ t, ∫⁻ u, ‖G t - G u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel (1 / 2) (t - u)) ≤
      ENNReal.ofReal (3 / Real.pi) * ENNReal.ofReal (CG * M ^ 2 * (1 + Real.log r⁻¹)) := by
    calc ∫⁻ t, ∫⁻ u, ‖G t - G u‖ₑ ^ 2 * ENNReal.ofReal (jumpKernel (1 / 2) (t - u))
        ≤ ∫⁻ t, ∫⁻ u, ENNReal.ofReal (3 / Real.pi) * F (t - c) (u - c) :=
          lintegral_mono fun t ↦ lintegral_mono fun u ↦ hpt t u
      _ = ENNReal.ofReal (3 / Real.pi) * ∫⁻ t, ∫⁻ u, F t u := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have hin (t : ℝ) : ∫⁻ u, F (t - c) (u - c) = ∫⁻ u, F (t - c) u :=
            lintegral_sub_right_eq_self (fun u ↦ F (t - c) u) c
          simp_rw [hin]
          exact lintegral_sub_right_eq_self (fun t ↦ ∫⁻ u, F t u) c
      _ ≤ _ := by
          gcongr
          exact hgag r M g g' hr hr1 hM hgc hev hzero hd hdb hd1 hgs hg1
  rw [besselEnergy]
  calc (∫⁻ ξ, ‖G ξ‖ₑ ^ 2) + 2⁻¹ * ∫⁻ t, ∫⁻ u, ‖G t - G u‖ₑ ^ 2 *
        ENNReal.ofReal (jumpKernel (1 / 2) (t - u))
      ≤ ENNReal.ofReal (CL * M ^ 2) + 2⁻¹ * (ENNReal.ofReal (3 / Real.pi) *
          ENNReal.ofReal (CG * M ^ 2 * (1 + Real.log r⁻¹))) := by gcongr
    _ = ENNReal.ofReal (CL * M ^ 2 + 3 / (2 * Real.pi) * CG * M ^ 2 * (1 + Real.log r⁻¹)) := by
        rw [← ENNReal.ofReal_mul (by positivity), show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1
        field_simp
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : CL * M ^ 2 ≤ CL * M ^ 2 * (1 + Real.log r⁻¹) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        nlinarith

/-- The angular inverse transform is additive on integrable functions. -/
private theorem angularInvFourier_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (τ : ℝ) : angularInvFourier (fun t ↦ f t + g t) τ =
      angularInvFourier f τ + angularInvFourier g τ := by
  have hem : AEStronglyMeasurable fun ξ : ℝ ↦ Complex.exp (↑(-(ξ * τ)) * Complex.I) := by
    fun_prop
  have heb : ∀ᵐ ξ : ℝ, ‖Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ≤ 1 :=
    ae_of_all _ fun ξ ↦ by rw [Complex.norm_exp_ofReal_mul_I]
  rw [angularInvFourier, angularInvFourier, angularInvFourier, ← mul_add,
    ← integral_add (hf.mul_bdd hem heb) (hg.mul_bdd hem heb)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only
  ring

/-- The regularity of the tails outside `lineThreeCutoff ρ` and the `H²` bound of their pair
part, from `besselCutoffTail_bounds` with inner radius `ρ²/2`. -/
private theorem lineThreeTail_regular :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ h A B γ : ℝ, |h| ≤ ρ ^ 2 / 8 →
      ContDiff ℝ 2 (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ) ∧
      (∀ l ≤ 2, Integrable (iteratedDeriv l
        (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ))) ∧
      (∀ l ≤ 2, MemLp (iteratedDeriv l
        (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ)) 2) ∧
      (∫ t, ‖besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ t‖ ^ 2) +
          2 * (∫ t, ‖deriv (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ) t‖ ^ 2) +
          (∫ t, ‖iteratedDeriv 2 (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ) t‖ ^ 2) ≤
        (K / ρ ^ 10 * (|A| * |h| + 2 * |B|)) ^ 2 := by
  have h0 : (1 : ℝ) / 2 < 3 / 2 := by norm_num
  obtain ⟨s, hs1, hwf⟩ := lineThreeCutoff_facts
  obtain ⟨KB, hKB, hKBf⟩ := besselCutoffTail_bounds h0
  refine ⟨512 * KB * s, by positivity, fun ρ hρ hρ1 h A B γ hh ↦ ?_⟩
  obtain ⟨hwC, -, -, hw01, -, -, hwz, -, -, hwX⟩ := hwf ρ hρ hρ1
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hr0 : 0 < ρ ^ 2 / 8 := by positivity
  have hX1 : 1 ≤ s / (ρ ^ 2 / 8) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (ρ ^ 2 / 8) ^ 2 ≤ 1 := pow_le_one₀ hr0.le (by linarith)
    nlinarith
  obtain ⟨hC, hI, hM, hH⟩ := hKBf (ρ ^ 2 / 2) (s / (ρ ^ 2 / 8) ^ 2) (lineThreeCutoff ρ)
    (show 0 < ρ ^ 2 / 2 by positivity) (show ρ ^ 2 / 2 ≤ 1 by linarith) hX1 hwC hw01 hwX
    (fun x (hx : |x| < ρ ^ 2 / 2 / 4) ↦ hwz x (by linarith)) h A B γ
    (show |h| ≤ ρ ^ 2 / 2 / 4 by linarith)
  refine ⟨hC, hI, hM, hH.trans (le_of_eq ?_)⟩
  congr 1
  field_simp
  ring

/-- The dipole part: `2π ∫ |U_A|² (1 + τ²)^{3/2} ≤ C (|A| |h|)² (1 + log ρ⁻¹)` for the tail
`besselCutoffTail (3/2) (lineThreeCutoff ρ) h A 0 γ`, `|h| ≤ ρ²/8`, with `C` independent of `ρ`. -/
private theorem lineThreeTail_dipole_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ h A γ : ℝ, 0 < ρ → ρ ≤ 1 → |h| ≤ ρ ^ 2 / 8 →
      2 * Real.pi * ∫ τ, ‖angularInvFourier
          (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A 0 γ) τ‖ ^ 2 *
          (1 + τ ^ 2) ^ ((3 : ℝ) / 2) ≤
        C * (|A| * |h|) ^ 2 * (1 + Real.log ρ⁻¹) := by
  obtain ⟨K, -, hreg⟩ := lineThreeTail_regular
  obtain ⟨Cd, hCd, hdip⟩ := lineThree_dipole_facts
  obtain ⟨CE, hCE, hEn⟩ := besselEnergy_one_half_le_of_log
  refine ⟨Cd ^ 2 * (2 * Real.pi + 8 * CE), by positivity, fun ρ h A γ hρ hρ1 hh ↦ ?_⟩
  obtain ⟨hCA, hIA, hMA, -⟩ := hreg ρ hρ hρ1 h A 0 γ hh
  obtain ⟨-, hbndA⟩ := two_pi_mul_integral_weight_three_halves_le hCA hIA hMA
  set ψA := besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A 0 γ with hψA
  have hr0 : 0 < ρ ^ 2 / 8 := by positivity
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
  obtain ⟨g, g', hφd, hgd, hgev, hgz, hgd1, hgd2, hgs, hg1, hφb⟩ := hdip ρ h A hρ hρ1 hh
  set c := γ + h / 2 with hc
  set φA : ℝ → ℝ := fun u ↦ lineThreeCutoff ρ u *
    (A * (besselKernel (3 / 2) (u + h / 2) - besselKernel (3 / 2) (u - h / 2))) with hφA
  have hψAφ : ψA = fun t ↦ ((φA (t - c) : ℝ) : ℂ) := by
    funext t
    simp only [hψA, hφA, hc, besselCutoffTail]
    rw [show t - (γ + h / 2) + h / 2 = t - γ by ring,
      show t - (γ + h / 2) - h / 2 = t - γ - h by ring, show t - (γ + h / 2) = t - γ - h / 2 by ring]
    push_cast; ring
  have hψAd : deriv ψA = fun t ↦ ((g (t - c) : ℝ) : ℂ) := by
    funext t
    rw [hψAφ]
    exact (((hφd (t - c)).comp_sub_const t c).ofReal_comp).deriv
  set M := Cd * |A| * |h| with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun u ↦ (hgd u).continuousAt
  have hE := hEn (ρ ^ 2 / 8) M c (deriv ψA) g g' hr0 (by linarith) hM0
    (fun t ↦ by rw [hψAd]) hgc hgev hgz (fun x _ ↦ hgd x) hgd1 hgd2 hgs hg1
  set E := CE * M ^ 2 * (1 + Real.log (ρ ^ 2 / 8)⁻¹) with hEdef
  have hlr0 : 0 ≤ Real.log (ρ ^ 2 / 8)⁻¹ :=
    Real.log_nonneg (one_le_inv₀ hr0 |>.mpr (by linarith))
  have hE0 : 0 ≤ E := by positivity
  have hmA1 : MemLp (deriv ψA) 2 := by simpa [iteratedDeriv_one] using hMA 1 (by norm_num)
  have hmA0 : MemLp ψA 2 := by simpa using hMA 0 (by norm_num)
  have hd1 : ∫ t, ‖deriv ψA t‖ ^ 2 ≤ E := by
    have h1 : ENNReal.ofReal (∫ t, ‖deriv ψA t‖ ^ 2) ≤ ENNReal.ofReal E := by
      rw [← lintegral_enorm_sq_eq_ofReal_integral hmA1]
      exact le_trans (le_add_right le_rfl) hE
    exact (ENNReal.ofReal_le_ofReal_iff hE0).mp h1
  have hd2 : (besselEnergy (1 / 2) (deriv ψA)).toReal ≤ E :=
    ENNReal.toReal_le_of_le_ofReal hE0 hE
  have hd0 : ∫ t, ‖ψA t‖ ^ 2 ≤ 2 * Real.pi * M ^ 2 := by
    have hmaj : Integrable fun t : ℝ ↦ 2 * M ^ 2 * (1 + (t - c) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq.comp_sub_right c).const_mul _
    calc ∫ t, ‖ψA t‖ ^ 2 ≤ ∫ t : ℝ, 2 * M ^ 2 * (1 + (t - c) ^ 2)⁻¹ := by
          refine integral_mono (hmA0.integrable_norm_pow two_ne_zero) hmaj fun t ↦ ?_
          simp only
          rw [hψAφ, Complex.norm_real, Real.norm_eq_abs]
          have hb := hφb (t - c)
          have hq := Real.quadratic_le_exp_of_nonneg (abs_nonneg (t - c))
          have he : Real.exp (-|t - c| / 2) ^ 2 = Real.exp (-|t - c|) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have he2 : Real.exp (-|t - c|) ≤ 2 * (1 + (t - c) ^ 2)⁻¹ := by
            rw [Real.exp_neg, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (Real.exp_pos _)
              (by positivity), one_mul]
            nlinarith [sq_abs (t - c), abs_nonneg (t - c)]
          calc |φA (t - c)| ^ 2 ≤ (M * Real.exp (-|t - c| / 2)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hb 2
            _ = M ^ 2 * Real.exp (-|t - c|) := by rw [mul_pow, he]
            _ ≤ M ^ 2 * (2 * (1 + (t - c) ^ 2)⁻¹) := by gcongr
            _ = _ := by ring
      _ = 2 * M ^ 2 * Real.pi := by
          rw [integral_const_mul, integral_sub_right_eq_self (fun t ↦ (1 + t ^ 2)⁻¹) c,
            integral_univ_inv_one_add_sq]
      _ = _ := by ring
  have hL0 : 0 ≤ Real.log ρ⁻¹ := Real.log_nonneg (one_le_inv₀ hρ |>.mpr hρ1)
  have hlogr : 1 + Real.log (ρ ^ 2 / 8)⁻¹ ≤ 4 * (1 + Real.log ρ⁻¹) := by
    have e : Real.log (ρ ^ 2 / 8)⁻¹ = Real.log 8 + 2 * Real.log ρ⁻¹ := by
      rw [inv_div, div_eq_mul_inv, Real.log_mul (by norm_num) (by positivity), ← inv_pow,
        Real.log_pow]
      push_cast; ring
    have h8 : Real.log 8 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (x := 3) (by norm_num)
      linarith
    rw [e]; linarith
  have hEle : E ≤ 4 * CE * M ^ 2 * (1 + Real.log ρ⁻¹) := by
    rw [hEdef]
    calc CE * M ^ 2 * (1 + Real.log (ρ ^ 2 / 8)⁻¹) ≤ CE * M ^ 2 * (4 * (1 + Real.log ρ⁻¹)) := by
          gcongr
      _ = _ := by ring
  have hM1 : 2 * Real.pi * M ^ 2 ≤ 2 * Real.pi * M ^ 2 * (1 + Real.log ρ⁻¹) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  calc 2 * Real.pi * ∫ τ, ‖angularInvFourier ψA τ‖ ^ 2 * (1 + τ ^ 2) ^ ((3 : ℝ) / 2)
      ≤ (∫ t, ‖ψA t‖ ^ 2) + (∫ t, ‖deriv ψA t‖ ^ 2) +
          (besselEnergy (1 / 2) (deriv ψA)).toReal := hbndA
    _ ≤ 2 * Real.pi * M ^ 2 * (1 + Real.log ρ⁻¹) + 4 * CE * M ^ 2 * (1 + Real.log ρ⁻¹) +
          4 * CE * M ^ 2 * (1 + Real.log ρ⁻¹) := by linarith
    _ = Cd ^ 2 * (2 * Real.pi + 8 * CE) * (|A| * |h|) ^ 2 * (1 + Real.log ρ⁻¹) := by
        rw [hMdef]; ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cut-off tails of the proof of the bound at width zero
and `s = 3`). The `H^{3/2}` bound on the tail outside the logarithmic cutoff `lineThreeCutoff ρ`:
there are `C₀, C₁` and `m`, independent of `ρ ∈ (0, 1]`, such that for `0 < |h| ≤ ρ²/8`, every `γ`
and all real `A, B`, the tail `ψ = besselCutoffTail (3/2) (lineThreeCutoff ρ) h A B γ` is `C²`
with derivatives of order `≤ 2` in `L¹ ∩ L²`, and
`2π ∫ |U|² (1 + τ²)^{3/2} ≤ (|A| C₀ (1 + log ρ⁻¹)^{1/2} |h| + |B| C₁ ρ^{-m})²`,
`U = angularInvFourier ψ`. This is the norm that the competitor `lineMid_lift_of_cutoff` costs at
`s = 3`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The bound is
the input that the near-constancy at `s = 3` with a polynomial window needs (chunk R₃ of the
scope note on #7406). With the cutoff `lineMidBump` of `lineMidTail_bounds_uniform` the dipole
constant is of order `log ρ⁻¹` (numerically about `10 log ρ⁻¹`), which gives only the window
`exp(-Y (log ρ⁻¹)²)`; the logarithmic cutoff gives `(1 + log ρ⁻¹)^{1/2}`. -/
theorem lineThreeTail_bounds :
    ∃ C₀ C₁ : ℝ, ∃ m : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ h A B γ : ℝ, 0 < |h| → |h| ≤ ρ ^ 2 / 8 →
      ContDiff ℝ 2 (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ) ∧
      (∀ l ≤ 2, Integrable (iteratedDeriv l
        (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ))) ∧
      (∀ l ≤ 2, MemLp (iteratedDeriv l
        (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ)) 2) ∧
      2 * Real.pi * ∫ τ, ‖angularInvFourier
          (besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ) τ‖ ^ 2 *
          (1 + τ ^ 2) ^ ((3 : ℝ) / 2) ≤
        (|A| * (C₀ * Real.sqrt (1 + Real.log ρ⁻¹)) * |h| + |B| * (C₁ / ρ ^ m)) ^ 2 := by
  obtain ⟨K, hK, hreg⟩ := lineThreeTail_regular
  obtain ⟨CA, hCA, hdipole⟩ := lineThreeTail_dipole_le
  refine ⟨Real.sqrt (2 * CA), Real.sqrt 2 * (2 * K), 10, by positivity, by positivity,
    fun ρ hρ hρ1 h A B γ hh0 hh ↦ ?_⟩
  obtain ⟨hC, hI, hM, -⟩ := hreg ρ hρ hρ1 h A B γ hh
  obtain ⟨hCA', hIA, hMA, -⟩ := hreg ρ hρ hρ1 h A 0 γ hh
  obtain ⟨hCB, hIB, hMB, hH2B⟩ := hreg ρ hρ hρ1 h 0 B γ hh
  refine ⟨hC, hI, hM, ?_⟩
  set ψ := besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A B γ with hψ
  set ψA := besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h A 0 γ with hψA
  set ψB := besselCutoffTail (3 / 2) (lineThreeCutoff ρ) h 0 B γ with hψB
  have hsum : ψ = fun t ↦ ψA t + ψB t := by
    funext t; simp only [hψ, hψA, hψB, besselCutoffTail]; push_cast; ring
  have hiA : Integrable ψA := by simpa using hIA 0 (by norm_num)
  have hiB : Integrable ψB := by simpa using hIB 0 (by norm_num)
  have hU (τ : ℝ) : angularInvFourier ψ τ = angularInvFourier ψA τ + angularInvFourier ψB τ := by
    rw [hsum]; exact angularInvFourier_add hiA hiB τ
  obtain ⟨hintW, -⟩ := two_pi_mul_integral_weight_three_halves_le hC hI hM
  obtain ⟨hintA, -⟩ := two_pi_mul_integral_weight_three_halves_le hCA' hIA hMA
  obtain ⟨-, -, hintB2, heqB2⟩ := weighted_plancherel_two hCB hIB hMB
  set wt : ℝ → ℝ := fun τ ↦ (1 + τ ^ 2) ^ ((3 : ℝ) / 2) with hwt
  have hwt2 (τ : ℝ) : wt τ ≤ (1 + τ ^ 2) ^ 2 := by
    have h1 : (1 + τ ^ 2) ^ ((3 : ℝ) / 2) ≤ (1 + τ ^ 2) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg τ]) (by norm_num)
    rwa [Real.rpow_natCast] at h1
  have hwt0 (τ : ℝ) : 0 ≤ wt τ := by positivity
  have hintB : Integrable fun τ ↦ ‖angularInvFourier ψB τ‖ ^ 2 * wt τ := by
    refine hintB2.mono' ?_ (ae_of_all _ fun τ ↦ ?_)
    · exact (((continuous_const.mul (continuous_integral_mul_cexp_neg hiB)).norm.pow 2).mul
        (continuous_one_add_sq_rpow _)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hwt2 τ) (by positivity)
  -- the pair part
  have hBpart : 2 * Real.pi * ∫ τ, ‖angularInvFourier ψB τ‖ ^ 2 * wt τ ≤
      (K / ρ ^ 10 * (|(0 : ℝ)| * |h| + 2 * |B|)) ^ 2 := by
    have h1 : ∫ τ, ‖angularInvFourier ψB τ‖ ^ 2 * wt τ ≤
        ∫ τ, ‖angularInvFourier ψB τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 :=
      integral_mono hintB hintB2 fun τ ↦ mul_le_mul_of_nonneg_left (hwt2 τ) (by positivity)
    rw [heqB2] at h1
    calc 2 * Real.pi * ∫ τ, ‖angularInvFourier ψB τ‖ ^ 2 * wt τ
        ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * ((∫ ξ, ‖ψB ξ‖ ^ 2) + 2 * (∫ ξ, ‖deriv ψB ξ‖ ^ 2) +
            ∫ ξ, ‖iteratedDeriv 2 ψB ξ‖ ^ 2)) := by gcongr
      _ = (∫ ξ, ‖ψB ξ‖ ^ 2) + 2 * (∫ ξ, ‖deriv ψB ξ‖ ^ 2) + ∫ ξ, ‖iteratedDeriv 2 ψB ξ‖ ^ 2 := by
          field_simp
      _ ≤ _ := hH2B
  have hApart := hdipole ρ h A γ hρ hρ1 hh
  -- assembly
  have hsplit (τ : ℝ) : ‖angularInvFourier ψ τ‖ ^ 2 * wt τ ≤
      2 * (‖angularInvFourier ψA τ‖ ^ 2 * wt τ) + 2 * (‖angularInvFourier ψB τ‖ ^ 2 * wt τ) := by
    rw [hU]
    have h1 := norm_add_le (angularInvFourier ψA τ) (angularInvFourier ψB τ)
    have h2 : ‖angularInvFourier ψA τ + angularInvFourier ψB τ‖ ^ 2 ≤
        2 * ‖angularInvFourier ψA τ‖ ^ 2 + 2 * ‖angularInvFourier ψB τ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖angularInvFourier ψA τ‖ - ‖angularInvFourier ψB τ‖),
        norm_nonneg (angularInvFourier ψA τ + angularInvFourier ψB τ)]
    calc ‖angularInvFourier ψA τ + angularInvFourier ψB τ‖ ^ 2 * wt τ
        ≤ (2 * ‖angularInvFourier ψA τ‖ ^ 2 + 2 * ‖angularInvFourier ψB τ‖ ^ 2) * wt τ :=
          mul_le_mul_of_nonneg_right h2 (hwt0 τ)
      _ = _ := by ring
  have h1 : ∫ τ, ‖angularInvFourier ψ τ‖ ^ 2 * wt τ ≤
      2 * (∫ τ, ‖angularInvFourier ψA τ‖ ^ 2 * wt τ) +
        2 * ∫ τ, ‖angularInvFourier ψB τ‖ ^ 2 * wt τ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hintA.const_mul _)
      (hintB.const_mul _)]
    exact integral_mono hintW ((hintA.const_mul _).add (hintB.const_mul _)) hsplit
  have hL : 0 ≤ 1 + Real.log ρ⁻¹ := by
    linarith [Real.log_nonneg (one_le_inv₀ hρ |>.mpr hρ1)]
  set a := |A| * (Real.sqrt (2 * CA) * Real.sqrt (1 + Real.log ρ⁻¹)) * |h| with ha
  set b := |B| * (Real.sqrt 2 * (2 * K) / ρ ^ 10) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ea : a ^ 2 = 2 * (CA * (|A| * |h|) ^ 2 * (1 + Real.log ρ⁻¹)) := by
    rw [ha, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hL]; ring
  have eb : b ^ 2 = 2 * (K / ρ ^ 10 * (|(0 : ℝ)| * |h| + 2 * |B|)) ^ 2 := by
    rw [hb, abs_zero, zero_mul, zero_add, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hfin : 2 * Real.pi * ∫ τ, ‖angularInvFourier ψ τ‖ ^ 2 * wt τ ≤ a ^ 2 + b ^ 2 := by
    rw [ea, eb]
    have hpi : 0 < 2 * Real.pi := by positivity
    calc 2 * Real.pi * ∫ τ, ‖angularInvFourier ψ τ‖ ^ 2 * wt τ
        ≤ 2 * Real.pi * (2 * (∫ τ, ‖angularInvFourier ψA τ‖ ^ 2 * wt τ) +
          2 * ∫ τ, ‖angularInvFourier ψB τ‖ ^ 2 * wt τ) := mul_le_mul_of_nonneg_left h1 hpi.le
      _ = 2 * (2 * Real.pi * ∫ τ, ‖angularInvFourier ψA τ‖ ^ 2 * wt τ) +
          2 * (2 * Real.pi * ∫ τ, ‖angularInvFourier ψB τ‖ ^ 2 * wt τ) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hApart (by norm_num))
          (mul_le_mul_of_nonneg_left hBpart (by norm_num))
  calc 2 * Real.pi * ∫ τ, ‖angularInvFourier ψ τ‖ ^ 2 * wt τ ≤ a ^ 2 + b ^ 2 := hfin
    _ ≤ (a + b) ^ 2 := by nlinarith

end Bound

end RiemannMasullo
