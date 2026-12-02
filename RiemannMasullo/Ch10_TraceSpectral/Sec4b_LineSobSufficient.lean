module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineFracSufficient
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec3
import RiemannMasullo.Ch10_TraceSpectral.Sec3_TraceClass
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Polynomial separation of the zeros gives the geometric bound at width zero and every `s > 1`
other than `2`

Theorem 10.4.3.5(2), p. 472 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove`), at width
`α = 0` and every Sobolev order `s > 1` other than `2`: polynomial separation of the zeros on the
line (`LinePolySep`) implies the conclusion of the open statement for every test and every
Markushevich basis realizing the strip jets (`lineSob_blocks_bddAbove_of_linePolySep`). This is
target (c) of the scope note of #7406; it contains the order-four theorem
`lineFour_blocks_bddAbove_of_linePolySep` and the theorem `lineFrac_blocks_bddAbove_of_linePolySep`
at `2 < s ≤ 3`. This file does not import `Sec4b_Isolated`.

Write `s/2 = m + δ` with `m = sobM s = ⌊s/2⌋` and `δ = sobD s ∈ [0, 1)`. On the frequency line
the norm of order `s` is the Gagliardo energy `fracEnergy m δ` (`ForMathlib/Analysis/Fourier/
FracEnergy`). A zero of order `N` keeps the jets of the orders `k < min(N, ⌈(s - 1)/2⌉)`, that is
the `k < N` with `2k + 1 < s`; the coordinate of a vector with profile `ψ` at such a jet is
`(-i)^k ψ^(k)` at the ordinate (`lineSob_coord`). The proof is that of the order-four theorem
(`Sec4b_LineFourSufficient`) with the non-local hole filling of `Sec4b_LineFracSufficient`:
- B0: a vector with admissible profile `ψ` has squared norm `(2π c)⁻¹ fracEnergy m δ ψ`
  (`lineSob_profile_norm_sq`).
- B1: the bump `ξ ↦ h^p g_p((ξ - γ)/h)`, `g_p(x) = (ix)^p/p! β(x)`, has the coordinates of the
  basis vector of a jet of order `p`, so the lift has squared norm `O(h^{1-s})`
  (`lineSob_lift_norm_sq_le`).
- B2: the lift lies in the closed span of the Riesz vectors of order zero of its type
  (`lineSob_lift_mem_closure`: a vector orthogonal to them pairs to zero with every jet, by
  differentiation under the integral). Cutting their profiles off at distance `R` keeps the
  vanishing of the coordinates of the lift (Leibniz's rule; the retained orders at a zero form an
  initial segment), so the cut-off defects tend to zero, and the non-local hole filling with the
  discrete Lyapunov step gives one decay rate `θ < 1` (`lineSob_localized`).
- B3: the row is `O((1 + |γ| + κ)^{-N})` times the norm of the lift (`lineSob_row_le`), with
  `m + 1` Cauchy estimates for the Mellin multiplier (`lineSob_mellin_multiplier`).
- B4: polynomial separation and the zero counts make the rows summable, with at most
  `⌈(s - 1)/2⌉` jets per zero.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set UniformSpace
open scoped NNReal ENNReal NumberField.AdeleRing TensorProduct Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## The half order and the real-variable tools -/

section SobReal

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Sobolev order on the line, #7406). The integer part
`m = ⌊s/2⌋` of the half order: the norm of order `s` on the frequency line is
`fracEnergy (sobM s) (sobD s)` (`lineSob_profile_norm_sq`).
Reconstruction: The paper does not use it; scope note of #7406, target (c). -/
def sobM (s : ℝ) : ℕ := ⌊s / 2⌋₊

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Sobolev order on the line, #7406). The fractional
part `δ = s/2 - ⌊s/2⌋ ∈ [0, 1)` of the half order.
Reconstruction: The paper does not use it; scope note of #7406, target (c). -/
def sobD (s : ℝ) : ℝ := s / 2 - ⌊s / 2⌋₊

/-- The two parts of the half order add up to it. -/
theorem sobM_add_sobD (s : ℝ) : (sobM s : ℝ) + sobD s = s / 2 := by
  rw [sobM, sobD]
  ring

/-- The fractional part of the half order is nonnegative. -/
theorem sobD_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ sobD s := by
  rw [sobD, sub_nonneg]
  exact Nat.floor_le (by linarith)

/-- The fractional part of the half order is less than one. -/
theorem sobD_lt_one (s : ℝ) : sobD s < 1 := by
  rw [sobD, sub_lt_iff_lt_add, add_comm]
  exact Nat.lt_floor_add_one _

/-- For `s > 2` the Bessel kernel `k_{s/2}` is `C^m` (`besselKernel_fracAdmissible`):
`1 < m + 2δ`. -/
theorem one_lt_sobM_add_two_mul_sobD {s : ℝ} (hs2 : 2 < s) : 1 < (sobM s : ℝ) + 2 * sobD s := by
  have h1 := sobM_add_sobD s
  have h2 := sobD_nonneg (by linarith : (0 : ℝ) ≤ s)
  linarith

/-- The hypothesis `1 < m + 2δ` of the Bessel step implies `1 < s`, since `s = 2m + 2δ`. -/
theorem one_lt_of_one_lt_sobM_add_two_mul_sobD {s : ℝ} (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s) :
    1 < s := by
  have h1 := sobM_add_sobD s
  have h2 : (0 : ℝ) ≤ sobM s := Nat.cast_nonneg _
  linarith

/-- The hypothesis `1 < m + 2δ` of the Bessel step holds at every order `s > 1` other than `2`:
below `2` it is `m = 0` and `2δ = s`. -/
theorem one_lt_sobM_add_two_mul_sobD_of_ne_two {s : ℝ} (hs1 : 1 < s) (hs2 : s ≠ 2) :
    1 < (sobM s : ℝ) + 2 * sobD s := by
  rcases lt_or_gt_of_ne hs2 with h | h
  · have hm : sobM s = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have h1 := sobM_add_sobD s
    rw [hm, Nat.cast_zero] at h1 ⊢
    linarith
  · exact one_lt_sobM_add_two_mul_sobD h

/-- A jet order `k` with `2k + 1 < s` is at most `m = sobM s`. -/
theorem le_sobM_of_two_mul_add_one_lt {s : ℝ} {k : ℕ} (hk : 2 * (k : ℝ) + 1 < s) : k ≤ sobM s :=
  Nat.le_floor (by linarith)

/-- `x a ≤ ½ (a² p + x² / p)` for `p > 0`. -/
private theorem lineSob_mul_le_half (a x : ℝ) {p : ℝ} (hp : 0 < p) :
    x * a ≤ 2⁻¹ * (a ^ 2 * p + x ^ 2 * p⁻¹) := by
  have e : 2⁻¹ * (a ^ 2 * p + x ^ 2 * p⁻¹) - x * a = (a * p - x) ^ 2 / (2 * p) := by
    field_simp
    ring
  have : 0 ≤ (a * p - x) ^ 2 / (2 * p) := by positivity
  linarith

/-- The moment weight `τ^{2k} (1 + τ²)^{-s/2}` is integrable for `2k + 1 < s`. -/
theorem lineSob_integrable_moment {s : ℝ} {k : ℕ} (hk : 2 * (k : ℝ) + 1 < s) :
    Integrable (fun τ : ℝ ↦ τ ^ (2 * k) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := s - 2 * k)
    (by simp; linarith)
  refine h.mono' (by fun_prop) (ae_of_all _ fun τ ↦ ?_)
  have hp : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have hq : (0 : ℝ) ≤ ((1 + τ ^ 2) ^ (s / 2))⁻¹ := inv_nonneg.mpr (by positivity)
  have h2k : 0 ≤ τ ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg τ) k
  rw [Real.norm_of_nonneg (mul_nonneg h2k hq), Real.norm_eq_abs, sq_abs,
    show -(s - 2 * (k : ℝ)) / 2 = (k : ℝ) + -(s / 2) by ring, Real.rpow_add hp,
    Real.rpow_natCast, Real.rpow_neg hp.le]
  refine mul_le_mul_of_nonneg_right ?_ hq
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg τ) (by linarith) k

/-- The step `lineFourStep` is smooth. -/
theorem lineSobStep_contDiff (n : ℕ) : ContDiff ℝ n lineFourStep :=
  Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff (n := n)).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The derivatives of every order `≤ n` of the step `lineFourStep` are bounded. -/
theorem lineSobStep_bound (n : ℕ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ i ≤ n, ∀ y, ‖iteratedDeriv i lineFourStep y‖ ≤ B₀ := by
  have hc := lineSobStep_contDiff n
  have hloc (y : ℝ) (hy : 1 < |y|) : lineFourStep =ᶠ[𝓝 y] fun _ ↦ lineFourStep y := by
    rcases lt_abs.mp hy with hy | hy
    · have h := lineFourStep_eventually_zero (by linarith : 1 / 4 < y)
      rw [h.eq_of_nhds]
      exact h
    · have h := lineFourStep_eventually_one (by linarith : y < 0)
      rw [h.eq_of_nhds]
      exact h
  have hone (y : ℝ) : ‖lineFourStep y‖ ≤ 1 := by
    rw [lineFourStep, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hb (i : ℕ) (hi : i ≤ n) : ∃ b : ℝ, 0 ≤ b ∧ ∀ y, ‖iteratedDeriv i lineFourStep y‖ ≤ b := by
    obtain ⟨b, hb⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hc.continuous_iteratedDeriv i (by exact_mod_cast hi)).continuousOn
    refine ⟨max b 1, by positivity, fun y ↦ ?_⟩
    by_cases hy : |y| ≤ 1
    · exact (hb y (mem_Icc.mpr (abs_le.mp hy))).trans (le_max_left _ _)
    · rw [(hloc y (not_le.mp hy)).iteratedDeriv_eq i, iteratedDeriv_const]
      split_ifs
      · exact (hone y).trans (le_max_right _ _)
      · rw [norm_zero]
        positivity
  choose! b hb0 hb using hb
  refine ⟨∑ i ∈ Finset.range (n + 1), b i, Finset.sum_nonneg fun i hi ↦
    hb0 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), fun i hi y ↦ (hb i hi y).trans ?_⟩
  exact Finset.single_le_sum (f := b) (fun i hi ↦ hb0 i (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hi))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cut-offs of the hole-filling argument at every
order, #7406). For every `m` there is `B` such that for every centre `γ` and radius `R ≥ 0` some
`C^{m+1}` function `η` is one on `|x - γ| ≤ R`, zero on `|x - γ| ≥ R + 1/4`, and has derivatives of
order `≤ m + 1` bounded by `B`, and those of `1 - η` bounded by `B + 1`.
Reconstruction: The paper does not use it; `lineFrac_cutoff` at every order, with
`η(x) = h(x - γ - R) + h(γ - R - x) - 1` for the smooth step `h = lineFourStep`. -/
theorem lineSob_cutoff (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ γ R : ℝ, 0 ≤ R → ∃ η : ℝ → ℂ,
    ContDiff ℝ (m + 1) η ∧ (∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i η x‖ ≤ B) ∧
    (∀ i ≤ m + 1, ∀ x, ‖iteratedDeriv i (fun x ↦ 1 - η x) x‖ ≤ B + 1) ∧
    (∀ x, |x - γ| ≤ R → η x = 1) ∧ (∀ x, R + 1 / 4 ≤ |x - γ| → η x = 0) := by
  obtain ⟨B₀, hB₀, hstep⟩ := lineSobStep_bound (m + 1)
  have hsc : ContDiff ℝ (m + 1) lineFourStep := by exact_mod_cast lineSobStep_contDiff (m + 1)
  have hone {y : ℝ} (hy : y ≤ 0) : lineFourStep y = 1 := by
    rw [lineFourStep, Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  have hzero {y : ℝ} (hy : 1 / 4 ≤ y) : lineFourStep y = 0 := by
    rw [lineFourStep, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  have hconst (i : ℕ) (x : ℝ) : ‖iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x‖ ≤ 1 := by
    rw [iteratedDeriv_const]
    split_ifs <;> simp
  refine ⟨2 * B₀ + 1, by positivity, fun γ R hR ↦ ?_⟩
  set f₁ : ℝ → ℂ := fun x ↦ lineFourStep (x - (γ + R)) with hf₁
  set f₂ : ℝ → ℂ := fun x ↦ lineFourStep ((γ - R) - x) with hf₂
  have c1 : ContDiff ℝ (m + 1) f₁ := hsc.comp (contDiff_id.sub contDiff_const)
  have c2 : ContDiff ℝ (m + 1) f₂ := hsc.comp (contDiff_const.sub contDiff_id)
  have d1 (i : ℕ) (hi : i ≤ m + 1) (x : ℝ) : ‖iteratedDeriv i f₁ x‖ ≤ B₀ := by
    rw [hf₁, congrFun (iteratedDeriv_comp_sub_const i lineFourStep (γ + R)) x]
    exact hstep i hi _
  have d2 (i : ℕ) (hi : i ≤ m + 1) (x : ℝ) : ‖iteratedDeriv i f₂ x‖ ≤ B₀ := by
    rw [hf₂, congrFun (iteratedDeriv_comp_const_sub i lineFourStep (γ - R)) x, norm_smul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hstep i hi _
  set η : ℝ → ℂ := fun x ↦ f₁ x + f₂ x - 1 with hη
  have hc : ContDiff ℝ (m + 1) η := (c1.add c2).sub contDiff_const
  have hit (i : ℕ) (hi : i ≤ m + 1) (x : ℝ) : ‖iteratedDeriv i η x‖ ≤ 2 * B₀ + 1 := by
    have h1 : ContDiffAt ℝ i f₁ x := (c1.of_le (by exact_mod_cast hi)).contDiffAt
    have h2 : ContDiffAt ℝ i f₂ x := (c2.of_le (by exact_mod_cast hi)).contDiffAt
    have e : iteratedDeriv i η x = iteratedDeriv i f₁ x + iteratedDeriv i f₂ x -
        iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x := by
      rw [hη, iteratedDeriv_fun_sub (h1.add h2) contDiffAt_const, iteratedDeriv_fun_add h1 h2]
    rw [e]
    calc ‖iteratedDeriv i f₁ x + iteratedDeriv i f₂ x - iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x‖
        ≤ ‖iteratedDeriv i f₁ x‖ + ‖iteratedDeriv i f₂ x‖ +
          ‖iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 2 * B₀ + 1 := by linarith [hconst i x, d1 i hi x, d2 i hi x]
  refine ⟨η, hc, hit, fun i hi x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : ContDiffAt ℝ i η x := (hc.of_le (by exact_mod_cast hi)).contDiffAt
    rw [iteratedDeriv_fun_sub contDiffAt_const h1]
    calc ‖iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x - iteratedDeriv i η x‖
        ≤ ‖iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x‖ + ‖iteratedDeriv i η x‖ := norm_sub_le _ _
      _ ≤ 2 * B₀ + 1 + 1 := by linarith [hconst i x, hit i hi x]
  · have ha : x - (γ + R) ≤ 0 := by linarith [le_abs_self (x - γ)]
    have hb : (γ - R) - x ≤ 0 := by linarith [neg_abs_le (x - γ)]
    simp only [hη, hf₁, hf₂, hone ha, hone hb]
    norm_num
  · rcases le_abs'.mp hx with h | h
    · have ha : x - (γ + R) ≤ 0 := by linarith
      have hb : 1 / 4 ≤ (γ - R) - x := by linarith
      simp only [hη, hf₁, hf₂, hone ha, hzero hb]
      norm_num
    · have ha : 1 / 4 ≤ x - (γ + R) := by linarith
      have hb : (γ - R) - x ≤ 0 := by linarith
      simp only [hη, hf₁, hf₂, hzero ha, hone hb]
      norm_num

/-- The iterated derivatives of a real function, read in `ℂ`. -/
private theorem lineSob_iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiff ℝ n f) (k : ℕ) :
    iteratedDeriv k (fun x ↦ (f x : ℂ)) = fun x ↦ ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact (((hf (k + 1)).differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
      x).hasDerivAt.ofReal_comp).deriv

/-- The derivatives of a rescaled translate: `(c g((· - γ)/h))^(k) = c h^{-k} g^(k)((· - γ)/h)`. -/
private theorem lineSob_iteratedDeriv_scaled {g : ℝ → ℂ} {k : ℕ} (hg : ContDiff ℝ k g) (c : ℂ)
    (h γ ξ : ℝ) : iteratedDeriv k (fun ξ ↦ c * g ((ξ - γ) / h)) ξ =
      c * ((h⁻¹ ^ k : ℝ) : ℂ) * iteratedDeriv k g ((ξ - γ) / h) := by
  have h1 : iteratedDeriv k (fun ξ ↦ g ((ξ - γ) / h)) ξ =
      iteratedDeriv k (fun y ↦ g (h⁻¹ * y)) (ξ - γ) := by
    have := congrFun (iteratedDeriv_comp_sub_const k (fun y ↦ g (h⁻¹ * y)) γ) ξ
    rw [← this]
    congr 1
    funext x
    rw [div_eq_inv_mul]
  rw [iteratedDeriv_const_mul_field, h1, iteratedDeriv_comp_const_smul hg]
  simp only
  rw [Complex.real_smul, div_eq_inv_mul]
  push_cast
  ring

/-- The bumps of the competitors of order `p`: `g_p(x) = i^p x^p/p! β(x)` is smooth, vanishes off
`[-1/2, 1/2]`, and its derivatives at the origin are `g_p^(k)(0) = i^p` for `k = p` and `0`
otherwise. -/
private theorem lineSob_bump_facts (p : ℕ) :
    (∀ n : ℕ, ContDiff ℝ n (fun x : ℝ ↦ Complex.I ^ p / (p.factorial : ℂ) *
      ((x ^ p * lineFourBump x : ℝ) : ℂ))) ∧
    (∀ x : ℝ, 1 / 2 < |x| → Complex.I ^ p / (p.factorial : ℂ) *
      ((x ^ p * lineFourBump x : ℝ) : ℂ) = 0) ∧
    (∀ k : ℕ, iteratedDeriv k (fun x : ℝ ↦ Complex.I ^ p / (p.factorial : ℂ) *
      ((x ^ p * lineFourBump x : ℝ) : ℂ)) 0 = if k = p then Complex.I ^ p else 0) := by
  have hr (n : ℕ) : ContDiff ℝ n (fun x : ℝ ↦ x ^ p * lineFourBump x) :=
    (contDiff_id.pow p).mul lineFourBump.contDiff
  refine ⟨fun n ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hr n)), fun x hx ↦ ?_,
    fun k ↦ ?_⟩
  · rw [lineFourBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx.le)]
    simp
  · have hev : (fun x : ℝ ↦ Complex.I ^ p / (p.factorial : ℂ) * ((x ^ p * lineFourBump x : ℝ) : ℂ))
        =ᶠ[𝓝 0] fun x ↦ Complex.I ^ p / (p.factorial : ℂ) * ((x ^ p : ℝ) : ℂ) := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
      rw [lineFourBump.one_of_mem_closedBall hx, mul_one]
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
      lineSob_iteratedDeriv_ofReal (f := fun x : ℝ ↦ x ^ p) (fun n ↦ contDiff_id.pow p) k]
    beta_reduce
    rw [iteratedDeriv_fun_pow_zero]
    split_ifs with hk
    · subst hk
      have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      push_cast
      field_simp
    · simp

end SobReal

/-! ## B3, real part: the Mellin multiplier at every order -/

section Multiplier

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Mellin multiplier of the row bounds of #7406, every
order). The Mellin multiplier `μ = M - M(γ)` on the line, `M = lineMellin η φ`: it is `C^n`, its
derivatives of order `≤ n` are bounded, and if the Mellin transform decays like
`K₀ (1 + |w| + κ)^{-N}` on the strip `|Re w| ≤ n`, then
`|μ^(i)(ξ)|² ≤ 4 (2^{nN} K₀)² (1 + |γ| + κ)^{-2N} (1 + |ξ - γ|)^{2N}` for `i ≤ n`.
Reconstruction: The paper does not state this; `lineFour_mellin_multiplier` with `n` Cauchy
estimates on circles of radius one (`lineFour_cauchy_strip`) and Peetre's inequality. -/
theorem lineSob_mellin_multiplier (η : PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽)
    (γ : ℝ) (n : ℕ) {κ K₀ : ℝ} {N : ℕ} (hκ : 0 ≤ κ)
    (hK : ∀ w : ℂ, |w.re| ≤ n →
      (1 + ‖w‖ + κ) ^ N * ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist η w g ∂μ𝔽‖ ≤ K₀) :
    ContDiff ℝ n (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ∧
    (∃ Binf, ∀ i ≤ n, ∀ ξ,
      ‖iteratedDeriv i (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ξ‖ ≤ Binf) ∧
    ∀ i ≤ n, ∀ ξ, ‖iteratedDeriv i (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) ξ‖ ^ 2 ≤
      4 * (2 ^ (n * N) * K₀) ^ 2 / (1 + |γ| + κ) ^ (2 * N) * (1 + |ξ - γ|) ^ (2 * N) := by
  obtain ⟨hd, hq⟩ := spectralStripTest_mellin_iteratedDeriv η φ
  set f : ℂ → ℂ := fun w ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist η w g ∂μ𝔽 with hf
  have hdi (i : ℕ) : Differentiable ℂ (iteratedDeriv i f) :=
    (hd.contDiff (n := (i + 1 : ℕ))).differentiable_iteratedDeriv i
      (by exact_mod_cast Nat.lt_succ_self i)
  have hM (u : ℝ) : lineMellin η φ u = f ((u : ℂ) * Complex.I) := rfl
  set g : ℝ → ℂ := fun u ↦ f ((u : ℂ) * Complex.I) with hg
  have hgM : (fun ξ ↦ lineMellin η φ ξ - lineMellin η φ γ) = fun ξ ↦ g ξ - g γ := rfl
  have hit (i : ℕ) :
      iteratedDeriv i g = fun u : ℝ ↦ Complex.I ^ i * iteratedDeriv i f ((u : ℂ) * Complex.I) := by
    induction i with
    | zero => funext u; simp [hg]
    | succ i ih =>
      funext u
      rw [iteratedDeriv_succ, ih]
      have h2 : HasDerivAt (fun w : ℂ ↦ w * Complex.I) Complex.I (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).mul_const Complex.I
      have h1 : HasDerivAt (fun w : ℂ ↦ iteratedDeriv i f (w * Complex.I))
          (iteratedDeriv (i + 1) f ((u : ℂ) * Complex.I) * Complex.I) (u : ℂ) := by
        rw [iteratedDeriv_succ]
        exact (hdi i ((u : ℂ) * Complex.I)).hasDerivAt.comp (u : ℂ) h2
      rw [(h1.comp_ofReal.const_mul (Complex.I ^ i)).deriv]
      ring
  have hgc : ContDiff ℝ n g :=
    ((hd.contDiff (n := n)).restrict_scalars ℝ).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hμc : ContDiff ℝ n (fun ξ ↦ g ξ - g γ) := hgc.sub contDiff_const
  have hμit (i : ℕ) (hi : i ≤ n) (ξ : ℝ) : iteratedDeriv i (fun ξ ↦ g ξ - g γ) ξ =
      (if i = 0 then g ξ - g γ else Complex.I ^ i * iteratedDeriv i f ((ξ : ℂ) * Complex.I)) := by
    rw [iteratedDeriv_fun_sub ((hgc.of_le (by exact_mod_cast hi)).contDiffAt) contDiffAt_const,
      iteratedDeriv_const, hit]
    split_ifs with h0
    · subst h0
      simp [hg]
    · rw [sub_zero]
  -- Uniform bounds on the line.
  have hiq (q : ℕ) (u : ℝ) : ‖iteratedDeriv q f ((u : ℂ) * Complex.I)‖ ≤
      ∫ g, ‖φ.val g‖ * |L g| ^ q ∂μ𝔽 := by
    rw [hq q]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (ae_of_all _ fun g ↦ ?_)))
    simp only [norm_mul, lineTwo_twist_line, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I,
      mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  set Bq : ℕ → ℝ := fun q ↦ ∫ g, ‖φ.val g‖ * |L g| ^ q ∂μ𝔽 with hBq
  have hBq0 (q : ℕ) : 0 ≤ Bq q := integral_nonneg fun g ↦ by positivity
  set Bs : ℝ := ∑ q ∈ Finset.range (n + 1), Bq q with hBs
  have hBqs (q : ℕ) (hq : q ≤ n) : Bq q ≤ Bs :=
    Finset.single_le_sum (f := Bq) (fun q _ ↦ hBq0 q) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  have hf0 (u : ℝ) : ‖g u‖ ≤ Bq 0 := by
    have := hiq 0 u
    rwa [iteratedDeriv_zero] at this
  rw [hgM]
  refine ⟨hμc, ⟨2 * Bs, fun i hi ξ ↦ ?_⟩, fun i hi ξ ↦ ?_⟩
  · rw [hμit i hi ξ]
    split_ifs with h0
    · have := hBqs 0 (Nat.zero_le _)
      linarith [norm_sub_le (g ξ) (g γ), hf0 ξ, hf0 γ]
    · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      linarith [hiq i ξ, hBqs i hi, (hBq0 0).trans (hBqs 0 (Nat.zero_le _))]
  -- Decay through the Cauchy estimates.
  have hcau : ∀ i ≤ n, ∀ w : ℂ, |w.re| ≤ (n : ℝ) - i →
      (1 + ‖w‖ + κ) ^ N * ‖iteratedDeriv i f w‖ ≤ 2 ^ (i * N) * K₀ := by
    intro i
    induction i with
    | zero =>
      intro _ w hw
      simpa using hK w (by simpa using hw)
    | succ i ih =>
      intro hi w hw
      have h := lineFour_cauchy_strip (hdi i) hκ (W := (n : ℝ) - (i + 1 : ℕ)) (N := N)
        (K := 2 ^ (i * N) * K₀) (fun w' hw' ↦ ih (by omega) w' (by push_cast at hw' ⊢; linarith))
        w hw
      rw [iteratedDeriv_succ]
      calc _ ≤ 2 ^ N * (2 ^ (i * N) * K₀) := h
        _ = 2 ^ ((i + 1) * N) * K₀ := by rw [add_mul, one_mul, pow_add]; ring
  have hK0 : 0 ≤ K₀ := (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)).trans
    (hK 0 (by simp))
  set K' := 2 ^ (n * N) * K₀ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set D : ℝ → ℝ := fun u ↦ K' / (1 + |u| + κ) ^ N with hD
  have hdec (i : ℕ) (hi : i ≤ n) (u : ℝ) : ‖iteratedDeriv i f ((u : ℂ) * Complex.I)‖ ≤ D u := by
    have h := hcau i hi ((u : ℂ) * Complex.I) (by simp; exact_mod_cast hi)
    have hline_norm : ‖(u : ℂ) * Complex.I‖ = |u| := by simp
    rw [hline_norm] at h
    have hp : 0 < (1 + |u| + κ) ^ N := by positivity
    have hKi : 2 ^ (i * N) * K₀ ≤ K' :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right N hi)) hK0
    rw [hD, le_div_iff₀ hp, mul_comm]
    linarith
  -- Peetre's inequality.
  set E := K' / (1 + |γ| + κ) ^ N * (1 + |ξ - γ|) ^ N with hE
  have hPu : D ξ ≤ E := by
    have hY : 0 < 1 + |γ| + κ := by positivity
    have hX : 0 < 1 + |ξ| + κ := by positivity
    have hp : 1 + |γ| + κ ≤ (1 + |ξ| + κ) * (1 + |ξ - γ|) := by
      have : |γ| ≤ |ξ| + |ξ - γ| := by
        calc |γ| = |ξ - (ξ - γ)| := by ring_nf
          _ ≤ |ξ| + |ξ - γ| := abs_sub _ _
      nlinarith [abs_nonneg (ξ - γ), abs_nonneg ξ]
    rw [hD, hE, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hX _) (pow_pos hY _)]
    calc K' * (1 + |γ| + κ) ^ N ≤ K' * ((1 + |ξ| + κ) * (1 + |ξ - γ|)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY.le hp _) hK'0
      _ = K' * (1 + |ξ - γ|) ^ N * (1 + |ξ| + κ) ^ N := by rw [mul_pow]; ring
  have hPγ : D γ ≤ E := by
    rw [hD, hE]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg (ξ - γ)]))
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hle : ‖iteratedDeriv i (fun ξ ↦ g ξ - g γ) ξ‖ ≤ 2 * E := by
    rw [hμit i hi ξ]
    split_ifs with h0
    · have h0' := hdec 0 (Nat.zero_le _)
      simp only [iteratedDeriv_zero] at h0'
      linarith [norm_sub_le (g ξ) (g γ), h0' ξ, h0' γ]
    · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      linarith [hdec i hi ξ]
  have hsq : E ^ 2 = K' ^ 2 / (1 + |γ| + κ) ^ (2 * N) * (1 + |ξ - γ|) ^ (2 * N) := by
    rw [hE, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm N 2]
  calc _ ≤ (2 * E) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = _ := by rw [mul_pow, hsq]; ring

end Multiplier

/-! ## B0 and B1: profile vectors, coordinates and the bump competitor at every order -/

section Line

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets retained at width zero, every order). Every
index of `SpectralStripJetIndex χ a 0 s` has offset zero and a jet order `k` with `2k + 1 < s`.
Reconstruction: The paper does not state this; it reads off `spectralStripMultiplicity` at the
boundary of the strip (`lineFour_jetIndex_data` at every order). -/
theorem lineSob_jetIndex_data {a s : ℝ} (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a 0 s) : l.val.2.1 = 0 ∧ 2 * (l.val.2.2.2 : ℝ) + 1 < s := by
  have hb : l.val.2.1 = 0 := by simpa using (l.mem_strip_order_pos (le_refl (0 : ℝ))).1
  have hi := l.property
  rw [spectralStripMultiplicity_boundary le_rfl (Or.inr hb)] at hi
  obtain ⟨-, hk⟩ := (lt_spectralBoundaryMultiplicity _ _ _).mp hi
  exact ⟨hb, by linarith⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the frequency-side profiles at width zero, every order
`s > 1` other than `2`). For an admissible profile `ψ` at order `s`, its inverse transform `U` is
integrable, its transform is `ψ` again, and `∫ |U|² (1 + τ²)^{s/2} = (2π)⁻¹ fracEnergy (sobM s)
(sobD s) ψ`.
Reconstruction: The paper does not state this; it is `lintegral_weight_eq_fracEnergy`
with `m = sobM s`, `δ = sobD s`, and Fourier inversion (`lineFrac_angularInvFourier_facts` at every
order). -/
theorem lineSob_angularInvFourier_facts {s : ℝ} (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s) {ψ : ℝ → ℂ}
    (hψ : FracAdmissible (sobM s) (sobD s) ψ) :
    Measurable (angularInvFourier ψ) ∧ Integrable (angularInvFourier ψ) ∧
    (∀ t : ℝ, ∫ τ, angularInvFourier ψ τ * Complex.exp (↑(t * τ) * Complex.I) = ψ t) ∧
    Integrable (fun τ : ℝ ↦ ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) ∧
    ∫ τ, ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) =
      (2 * Real.pi)⁻¹ * (fracEnergy (sobM s) (sobD s) ψ).toReal := by
  obtain ⟨hc, hi, hl, hE⟩ := hψ
  have hψc : Continuous ψ := hc.continuous
  have hψi : Integrable ψ := by simpa using hi 0 (Nat.zero_le _)
  have hU : Measurable (angularInvFourier ψ) := measurable_angularInvFourier hψc.measurable
  have hG := lintegral_weight_eq_fracEnergy
    (sobD_nonneg (by linarith [one_lt_of_one_lt_sobM_add_two_mul_sobD hs2])) (sobD_lt_one s) hc hi
    hl
  rw [sobM_add_sobD] at hG
  have hw : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ (s / 2)) * ‖angularInvFourier ψ τ‖ₑ ^ 2 < ⊤ := by
    rw [hG]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE.lt_top
  have hUi : Integrable (angularInvFourier ψ) :=
    integrable_of_lintegral_weight_lt_top (σ := s / 2)
      (by linarith [one_lt_of_one_lt_sobM_add_two_mul_sobD hs2]) hU hw
  have hpt (τ : ℝ) : ENNReal.ofReal (‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) =
      ENNReal.ofReal ((1 + τ ^ 2) ^ (s / 2)) * ‖angularInvFourier ψ τ‖ₑ ^ 2 := by
    rw [mul_comm, ENNReal.ofReal_mul (by positivity), ofReal_norm_sq_eq_enorm_sq]
  have hmeas : Measurable (fun τ : ℝ ↦ ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) :=
    (hU.norm.pow_const 2).mul (by fun_prop)
  refine ⟨hU, hUi, fun t ↦ integral_angularInvFourier_mul_cexp hψi hψc hUi t, ?_, ?_⟩
  · refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun τ ↦ by positivity)]
    simp_rw [hpt]
    exact hw
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun τ ↦ by positivity)
      hmeas.aestronglyMeasurable]
    simp_rw [hpt]
    rw [hG, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The log-line profile of an admissible function is measurable, and its weighted square is
integrable with integral `c⁻² (2π)⁻¹ fracEnergy ψ`. -/
private theorem lineSob_logProfile_facts {s : ℝ} (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s) {ψ : ℝ → ℂ}
    (hψ : FracAdmissible (sobM s) (sobD s) ψ) :
    Measurable (lineFourLogProfile F ψ) ∧
    Integrable (fun τ ↦ ‖lineFourLogProfile F ψ τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ) ∧
    ∫ τ, ‖lineFourLogProfile F ψ τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ =
      ((lineTwoScalar F : ℝ)⁻¹) ^ 2 *
        ((2 * Real.pi)⁻¹ * (fracEnergy (sobM s) (sobD s) ψ).toReal) := by
  obtain ⟨hm, -, -, hwi, hw⟩ := lineSob_angularInvFourier_facts hs2 hψ
  have hpt (τ : ℝ) : ‖lineFourLogProfile F ψ τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ =
      ((lineTwoScalar F : ℝ)⁻¹) ^ 2 *
        (‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) := by
    rw [lineSob_density, lineFourLogProfile, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr lineTwoScalar_pos.le)]
    ring
  refine ⟨measurable_const.mul hm, ?_, ?_⟩
  · simp_rw [hpt]
    exact hwi.const_mul _
  · simp_rw [hpt]
    rw [integral_const_mul, hw]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (profile vectors at width zero, every order `s > 1` other
than `2`). Every admissible function is the profile of a vector of `W(s)`, for every character.
Reconstruction: The paper does not state this; `stripVec` with the facts of
`lineSob_angularInvFourier_facts`. -/
theorem lineSob_exists_profile {s : ℝ} (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (η : PontryaginDual C𝔽) {ψ : ℝ → ℂ}
    (hψ : FracAdmissible (sobM s) (sobD s) ψ) : ∃ v : W(s), LineSobHasProfile s η v ψ := by
  obtain ⟨hm, hi, -⟩ := lineSob_logProfile_facts (F := F) hs2 hψ
  exact ⟨stripVec (α := 0) η (lineFourLogProfile F ψ) hm hi, stripVec_ae η _ hm hi⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B0 of #7406, the norm at width zero and every
order `s > 1` other than `2`). The squared norm of a vector with admissible profile `ψ` is
`(2π c)⁻¹ fracEnergy (sobM s) (sobD s) ψ` (`lineSob_norm_sq` and
`lintegral_weight_eq_fracEnergy`).
Reconstruction: The paper does not state this; it is the Gagliardo form of the Sobolev norm on
the frequency line, `lineFrac_profile_norm_sq` at every order. -/
theorem lineSob_profile_norm_sq {s : ℝ} (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    {η : PontryaginDual C𝔽} {v : W(s)}
    {ψ : ℝ → ℂ} (hψ : FracAdmissible (sobM s) (sobD s) ψ) (hv : LineSobHasProfile s η v ψ) :
    ‖v‖ ^ 2 = (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
      (fracEnergy (sobM s) (sobD s) ψ).toReal := by
  obtain ⟨hm, -, hI⟩ := lineSob_logProfile_facts (F := F) hs2 hψ
  rw [lineSob_norm_sq s v (fun y ↦ star (η y : ℂ)) (fun y ↦ by simp) _ hm hv]
  simp_rw [← lineSob_density]
  rw [hI]
  have hc : (lineTwoScalar F : ℝ) ≠ 0 := lineTwoScalar_pos.ne'
  field_simp

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line, every order `s > 1` other than `2`).
The pairing of a vector with admissible profile `ψ` with the jet of order `k` of its character at
`t`, `2k + 1 < s`, is `(-i)^k ψ^(k)(t)`.
Reconstruction: The paper does not state this; `lineFour_jet_pairing`,
`angularInvFourier_iteratedDeriv` and Fourier inversion for `ψ^(k)`. -/
theorem lineSob_profile_jet {s : ℝ} (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    {η : PontryaginDual C𝔽} {v : W(s)}
    {ψ : ℝ → ℂ} (hψ : FracAdmissible (sobM s) (sobD s) ψ) (hv : LineSobHasProfile s η v ψ)
    (t : ℝ) {k : ℕ} (hk : 2 * (k : ℝ) + 1 < s) :
    ∫ y, v y * spectralZeroJet η 0 t k y ∂μ𝔽 = (-Complex.I) ^ k * iteratedDeriv k ψ t := by
  obtain ⟨hm, -, -, hwi, -⟩ := lineSob_angularInvFourier_facts hs2 hψ
  have hkm : k ≤ sobM s := le_sobM_of_two_mul_add_one_lt hk
  have hder := angularInvFourier_iteratedDeriv hψ.1 hψ.2.1 k hkm
  have hck : Continuous (iteratedDeriv k ψ) :=
    hψ.1.continuous_iteratedDeriv k (by exact_mod_cast hkm)
  have hDi : Integrable (angularInvFourier (iteratedDeriv k ψ)) := by
    have hb : Integrable (fun τ : ℝ ↦ 2⁻¹ * (‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) +
        τ ^ (2 * k) * ((1 + τ ^ 2) ^ (s / 2))⁻¹)) :=
      (hwi.add (lineSob_integrable_moment hk)).const_mul _
    refine hb.mono' (measurable_angularInvFourier hck.measurable).aestronglyMeasurable
      (ae_of_all _ fun τ ↦ ?_)
    rw [hder, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs]
    have h := lineSob_mul_le_half ‖angularInvFourier ψ τ‖ (|τ| ^ k)
      (by positivity : (0 : ℝ) < (1 + τ ^ 2) ^ (s / 2))
    have e : (|τ| ^ k) ^ 2 = τ ^ (2 * k) := by
      rw [← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
    rwa [e] at h
  have hinv := integral_angularInvFourier_mul_cexp (hψ.2.1 k hkm) hck hDi t
  have hU : Measurable (lineFourLogProfile F ψ) := measurable_const.mul hm
  rw [lineFour_jet_pairing η t k v _ hU hv, ← hinv]
  simp_rw [hder]
  unfold lineFourLogProfile
  have hc : (lineTwoScalar F : ℂ) ≠ 0 := by exact_mod_cast lineTwoScalar_pos.ne'
  have e (τ : ℝ) : (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * angularInvFourier ψ τ *
      Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ k =
      (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * ((-Complex.I) ^ k *
        (((τ : ℂ) * Complex.I) ^ k * angularInvFourier ψ τ *
          Complex.exp (↑(t * τ) * Complex.I))) := by
    have h1 : (-Complex.I) ^ k * ((τ : ℂ) * Complex.I) ^ k = (τ : ℂ) ^ k := by
      rw [← mul_pow]
      congr 1
      rw [show -Complex.I * ((τ : ℂ) * Complex.I) = (τ : ℂ) * -(Complex.I * Complex.I) by ring,
        Complex.I_mul_I, neg_neg, mul_one]
    linear_combination (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * angularInvFourier ψ τ *
      Complex.exp (↑(t * τ) * Complex.I) * (-h1)
  simp_rw [e]
  rw [integral_const_mul, integral_const_mul, ← mul_assoc]
  push_cast
  field_simp
  congr 1
  funext a
  ring_nf

open Classical in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the coordinates of a profile vector at width zero and
every order `s > 1` other than `2`). The coordinate of a vector with admissible profile `ψ` for `χ
ω` at a jet of type `ω` and order `k` is `(-i)^k ψ^(k)` at the ordinate, and at a jet of another
type it is zero.
Reconstruction: The paper does not state this; `stripSpacing_functional_apply` and
`lineSob_profile_jet` (`lineFrac_coord` at every order). -/
theorem lineSob_coord (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (l : SpectralStripJetIndex χ a 0 s) {ω : PontryaginDual C₁} {v : W(s)} {ψ : ℝ → ℂ}
    (hψ : FracAdmissible (sobM s) (sobD s) ψ) (hv : LineSobHasProfile s (χ ω) v ψ) :
    f l ((globalThetaSobolev F a hI hs).mkQ v) = if l.val.1 = ω then
      (-Complex.I) ^ l.val.2.2.2 * iteratedDeriv l.val.2.2.2 ψ l.val.2.2.1 else 0 := by
  obtain ⟨hl0, hlk⟩ := lineSob_jetIndex_data χ l
  rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hf l) v, hl0]
  split_ifs with hω
  · rw [hω]
    exact lineSob_profile_jet hs2 hψ hv _ hlk
  · obtain ⟨k, hk⟩ := lineMid_exists_ne χ hχ hω
    exact lineSob_profile_jet_other hv k (Ne.symm hk) _ _

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Bessel combinations at width zero, every order
`s > 1` other than `2`). A vector `conj η · (lineSobProfile s T c ∘ L)` has the admissible profile
`c_F · ∑_t c_t k_{s/2}(· - t)`, `c_F = lineTwoScalar F`.
Reconstruction: The paper does not state this; `besselKernel_fracAdmissible` with
`1 < m + 2δ`, and `angularInvFourier_besselInterp` (`lineFrac_besselInterp_hasProfile` at every
order). -/
theorem lineSob_besselInterp_hasProfile {s : ℝ} (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s) (η :
    PontryaginDual C𝔽)
    (T : Finset ℝ) (c : ℝ → ℂ) {v : W(s)}
    (hv : (v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * lineSobProfile s T c (L y)) :
    FracAdmissible (sobM s) (sobD s)
        (fun ξ ↦ ((lineTwoScalar F : ℝ) : ℂ) * besselInterp (s / 2) T c ξ) ∧
      LineSobHasProfile s η v
        (fun ξ ↦ ((lineTwoScalar F : ℝ) : ℂ) * besselInterp (s / 2) T c ξ) := by
  have hσ : 1 / 2 < s / 2 := by linarith [one_lt_of_one_lt_sobM_add_two_mul_sobD hs2]
  have hk (t : ℝ) : FracAdmissible (sobM s) (sobD s)
      (fun ξ ↦ (besselKernel (s / 2) (ξ - t) : ℂ)) := by
    have h := besselKernel_fracAdmissible (m := sobM s) (δ := sobD s) (sobD_nonneg (by linarith))
      (sobD_lt_one s) hs2 t
    rwa [sobM_add_sobD] at h
  have hI : FracAdmissible (sobM s) (sobD s) (besselInterp (s / 2) T c) :=
    lineFrac_admissible_finsetSum T fun t _ ↦ lineFrac_admissible_const_mul (c t) (hk t)
  refine ⟨lineFrac_admissible_const_mul _ hI, ?_⟩
  have hprof (τ : ℝ) : lineFourLogProfile F
      (fun ξ ↦ ((lineTwoScalar F : ℝ) : ℂ) * besselInterp (s / 2) T c ξ) τ =
      lineSobProfile s T c τ := by
    rw [lineFourLogProfile, angularInvFourier_const_mul_apply,
      angularInvFourier_besselInterp hσ]
    have hc : ((lineTwoScalar F : ℝ) : ℂ) ≠ 0 := by exact_mod_cast lineTwoScalar_pos.ne'
    simp only [besselInterpProfile, lineSobProfile, neg_mul]
    push_cast
    field_simp
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring_nf
  filter_upwards [hv] with y hy
  rw [hy, hprof]

open Classical in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B1 of the backward direction of #7406, every order
`s > 1` other than `2`). At width zero and order `s > 1` other than `2`, let `j` be a jet of type
`ω` and order `p` at the ordinate `γ`, multiple zeros included, and let `0 < h ≤ 1` be at most the
distance from `γ` to every other ordinate of a jet of type `ω`. Then the isometric lift `S_a x_j`
has squared norm at most `C / h^{s-1}`, with `C` independent of `j` and `h`. The vector with profile
`ξ ↦ h^p g_p((ξ - γ)/h)`, `g_p(x) = (ix)^p/p! β(x)` for a fixed bump `β`, has the coordinates of
`x_j`: at the ordinate its derivatives of order `k ≠ p` vanish and `(-i)^p` times that of order
`p` is one, and it vanishes near the other ordinates. Its squared norm is `(2π c)⁻¹` times its
energy, which is `O(h^{2p} h^{1-s}) = O(h^{1-s})` (`fracEnergy_scaled_bump`).
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
bump competitor of the scope note for #7406 (chunk C4), `lineFour_lift_norm_sq_le` at every
order. -/
theorem lineSob_lift_norm_sq_le (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : SpectralStripJetIndex χ a 0 s) (h : ℝ), 0 < h → h ≤ 1 →
      (∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        h ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ^ 2 ≤
        C / h ^ (s - 1) := by
  have hδ0 : 0 ≤ sobD s := sobD_nonneg (by linarith)
  have hδ1 : sobD s < 1 := sobD_lt_one s
  set g : ℕ → ℝ → ℂ := fun p x ↦ Complex.I ^ p / (p.factorial : ℂ) *
    ((x ^ p * lineFourBump x : ℝ) : ℂ) with hg
  have hgc (p n : ℕ) : ContDiff ℝ n (g p) := (lineSob_bump_facts p).1 n
  have hgz (p : ℕ) (x : ℝ) (hx : 1 / 2 < |x|) : g p x = 0 := (lineSob_bump_facts p).2.1 x hx
  have hg0 (p k : ℕ) : iteratedDeriv k (g p) 0 = if k = p then Complex.I ^ p else 0 :=
    (lineSob_bump_facts p).2.2 k
  have hDex (p : ℕ) := fracEnergy_scaled_bump (m := sobM s) hδ0 hδ1 (hgc p (sobM s + 1))
    (hgz p)
  choose D hD0 hD using hDex
  set Dt : ℝ := ∑ p ∈ Finset.range (sobM s + 1), D p with hDt
  have hDt (p : ℕ) (hp : p ≤ sobM s) : D p ≤ Dt :=
    Finset.single_le_sum (f := D) (fun p _ ↦ hD0 p) (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  refine ⟨(2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ * Dt,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ hD0 p), fun j h hh hh1 hsep ↦ ?_⟩
  obtain ⟨hj0, hjk⟩ := lineSob_jetIndex_data χ j
  set ω := j.val.1 with hω
  set γ := j.val.2.2.1 with hγ
  set p := j.val.2.2.2 with hp
  have hpm : p ≤ sobM s := le_sobM_of_two_mul_add_one_lt hjk
  set ψ : ℝ → ℂ := fun ξ ↦ ((h : ℂ) ^ p) * g p ((ξ - γ) / h) with hψ
  obtain ⟨had, hen⟩ := hD p ((h : ℂ) ^ p) h γ hh hh1
  obtain ⟨v, hv⟩ := lineSob_exists_profile hs2 (χ ω) had
  -- The derivatives of the competitor.
  have hψk (k : ℕ) (ξ : ℝ) : iteratedDeriv k ψ ξ =
      (h : ℂ) ^ p * ((h⁻¹ ^ k : ℝ) : ℂ) * iteratedDeriv k (g p) ((ξ - γ) / h) :=
    lineSob_iteratedDeriv_scaled (hgc p k) _ h γ ξ
  have hfar (k : ℕ) (ξ : ℝ) (hξ : h ≤ |ξ - γ|) : iteratedDeriv k ψ ξ = 0 := by
    rw [hψk]
    have hx : 1 / 2 < |(ξ - γ) / h| := by
      rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh]
      linarith
    have hev : g p =ᶠ[𝓝 ((ξ - γ) / h)] fun _ ↦ 0 := by
      have hopen : IsOpen {y : ℝ | 1 / 2 < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hx] with y hy using hgz p y hy
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    split_ifs <;> simp
  have hat (k : ℕ) : (-Complex.I) ^ k * iteratedDeriv k ψ γ = if k = p then 1 else 0 := by
    rw [hψk, sub_self, zero_div, hg0]
    split_ifs with hkp
    · rw [hkp]
      have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      push_cast
      rw [show (-Complex.I) ^ p * ((h : ℂ) ^ p * ((h : ℂ)⁻¹ ^ p) * Complex.I ^ p) =
        ((-Complex.I * Complex.I) * ((h : ℂ) * (h : ℂ)⁻¹)) ^ p by ring, mul_inv_cancel₀ hh0,
        neg_mul, Complex.I_mul_I, neg_neg, mul_one, one_pow]
    · simp
  -- Its coordinates are those of `x j`.
  have hq : (globalThetaSobolev F a hI hs).mkQ v = x j := by
    refine lineMid_eq_of_coords x f hb.1 fun l ↦ ?_
    rw [lineSob_coord a hα hI hs hs2 χ hχ f hb.2 l had hv]
    obtain ⟨hl0, -⟩ := lineSob_jetIndex_data χ l
    by_cases hlj : l = j
    · rw [hlj, hb.1.1, ite_eq_left rfl, hat, ite_eq_left rfl]
    · rw [hb.1.2.1 j l (Ne.symm hlj)]
      split_ifs with hω'
      · by_cases hγl : l.val.2.2.1 = γ
        · have hm : l.val.2.2.2 ≠ p := fun hm ↦ hlj (Subtype.ext (Prod.ext hω'
            (Prod.ext (hl0.trans hj0.symm) (Prod.ext hγl hm))))
          rw [hγl, hat, ite_eq_right hm]
        · rw [hfar _ _ (hsep l hω' hγl), mul_zero]
      · rfl
  have hle := lineFour_lift_norm_le _ (x j) v hq
  have hexp : (1 : ℝ) - 2 * ((sobM s : ℝ) + sobD s) = -(s - 1) := by
    rw [sobM_add_sobD]
    ring
  have hcp : ‖(h : ℂ) ^ p‖ ^ 2 ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ hh.le hh1)
  have hhs : 0 < h ^ (s - 1) := Real.rpow_pos_of_pos hh _
  calc ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
          (fracEnergy (sobM s) (sobD s) ψ).toReal := lineSob_profile_norm_sq hs2 had hv
    _ ≤ (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
          (‖(h : ℂ) ^ p‖ ^ 2 * D p * h ^ (1 - 2 * ((sobM s : ℝ) + sobD s))) := by gcongr
    _ ≤ (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
          (1 * Dt * h ^ (1 - 2 * ((sobM s : ℝ) + sobD s))) := by
        gcongr
        · exact hD0 p
        · exact hDt p hpm
    _ = _ := by
        rw [hexp, Real.rpow_neg hh.le, one_mul, div_eq_mul_inv]
        ring

end Line

/-! ## B2: the lift lies in the closed span of the Riesz vectors of its type -/

section Projection

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

/-- The pairing of a vector of `W(s)` with the jet of order `k` at `t` converges for
`2k + 1 < s`. -/
private theorem lineSob_integrable_jet {s : ℝ} {k : ℕ} (hk : 2 * (k : ℝ) + 1 < s)
    (η : PontryaginDual C𝔽) (v : W(s)) (t : ℝ) :
    Integrable (fun y ↦ v y * spectralZeroJet η 0 t k y) μ𝔽 := by
  have hRi : Integrable (fun τ : ℝ ↦ ‖Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ k‖ ^ 2 *
      (intervalSobolevDensity (-0) 0 s τ)⁻¹) := by
    refine (lineSob_integrable_moment hk).congr (ae_of_all _ fun τ ↦ ?_)
    simp only [lineSob_density, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    have e : (|τ| ^ k) ^ 2 = τ ^ (2 * k) := by
      rw [← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
    rw [e]
  refine ((stripSpacing_pairing_le (F := F) η
    (fun τ : ℝ ↦ Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ k) (by fun_prop) hRi v).1).congr
    (ae_of_all _ fun y ↦ ?_)
  simp only [lineFour_spectralZeroJet_eq]
  ring

/-- The moment transforms of a vector of `W(s)` on the line: for `2k + 3 < s`,
`t ↦ ∫ v · jet_k(η, t)` has derivative `i ∫ v · jet_{k+1}(η, t)` (differentiation under the
integral, `stripSpacing_line_hasDerivAt` at every order). -/
private theorem lineSob_moment_hasDerivAt {s : ℝ} {k : ℕ} (hk : 2 * (k : ℝ) + 3 < s)
    (η : PontryaginDual C𝔽) (v : W(s)) (ξ : ℝ) :
    HasDerivAt (fun t ↦ ∫ y, v y * spectralZeroJet η 0 t k y ∂μ𝔽)
      (Complex.I * ∫ y, v y * spectralZeroJet η 0 ξ (k + 1) y ∂μ𝔽) ξ := by
  have hk0 : 2 * (k : ℝ) + 1 < s := by linarith
  have hk1 : 2 * ((k + 1 : ℕ) : ℝ) + 1 < s := by push_cast; linarith
  have hint1 : Integrable (fun y ↦ v y * spectralZeroJet η 0 0 (k + 1) y) μ𝔽 :=
    lineSob_integrable_jet hk1 η v 0
  set F' : ℝ → C𝔽 → ℂ := fun t y ↦ Complex.I * (v y * spectralZeroJet η 0 t (k + 1) y) with hF'
  have hF'n (t : ℝ) (y : C𝔽) : ‖F' t y‖ = ‖v y * spectralZeroJet η 0 0 (k + 1) y‖ := by
    simp only [hF', lineFour_spectralZeroJet_eq, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := ξ) (F' := F') univ_mem
    (Eventually.of_forall fun t ↦ (lineSob_integrable_jet hk0 η v t).aestronglyMeasurable)
    (lineSob_integrable_jet hk0 η v ξ)
    ((lineSob_integrable_jet hk1 η v ξ).const_mul Complex.I).aestronglyMeasurable
    (ae_of_all _ fun y t _ ↦ le_of_eq (hF'n t y)) hint1.norm (ae_of_all _ fun y t _ ↦ ?_)
  · rw [hF', integral_const_mul] at h
    exact h.2
  · have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * ((L y : ℂ) * Complex.I)))
        (Complex.exp ((t : ℂ) * ((L y : ℂ) * Complex.I)) * (1 * ((L y : ℂ) * Complex.I)))
        (t : ℂ) := ((hasDerivAt_id (t : ℂ)).mul_const _).cexp
    have h2 := (h1.comp_ofReal (z := t)).const_mul (v y * (η y : ℂ) * (L y : ℂ) ^ k)
    simp only [hF', lineFour_spectralZeroJet_eq]
    refine h2.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun t' ↦ ?_)
    · push_cast
      ring_nf
    · simp only
      push_cast
      ring_nf

/-- A vector orthogonal to every Riesz vector of order zero of `η` pairs to zero with the jets of
every order `k` with `2k + 1 < s` of `η`, at every ordinate: its transform vanishes identically,
hence so do all its derivatives (`lineFour_jets_vanish_of_orthogonal` at every order). -/
private theorem lineSob_jets_vanish_of_orthogonal {s : ℝ} (hs1 : 1 < s) (η : PontryaginDual C𝔽)
    {w : W(s)} (hw : ∀ t : ℝ, ⟪lineSobRiesz hs1 η t, w⟫_ℂ = 0) (k : ℕ)
    (hk : 2 * (k : ℝ) + 1 < s) (t : ℝ) : ∫ y, w y * spectralZeroJet η 0 t k y ∂μ𝔽 = 0 := by
  induction k generalizing t with
  | zero => rw [← lineSobRiesz_inner]; exact hw t
  | succ k ih =>
    have hk' : 2 * (k : ℝ) + 3 < s := by push_cast at hk; linarith
    have hfun : (fun t ↦ ∫ y, w y * spectralZeroJet η 0 t k y ∂μ𝔽) = fun _ ↦ 0 :=
      funext fun t ↦ ih (by linarith) t
    have hd := lineSob_moment_hasDerivAt hk' η w t
    rw [hfun] at hd
    have hD := hd.unique (hasDerivAt_const t (0 : ℂ))
    exact (mul_eq_zero.mp hD).resolve_left Complex.I_ne_zero

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk C5 of the backward direction of #7406). At width
zero and order `s > 1` other than `2`, the isometric lift of a basis vector of type `ω` lies in the
closed span of the Riesz vectors of order zero of `χ ω` at all real ordinates. Its projection onto
that subspace has the same coordinates (the jets of every retained order of the type `ω` vanish on
the orthogonal complement, by `lineSob_jets_vanish_of_orthogonal`; those of the other types vanish
on the subspace), so it differs from the lift by a vector of the theta subspace, orthogonal to
the lift.
Reconstruction: The paper does not state this; `lineFour_lift_mem_closure` at every order. -/
theorem lineSob_lift_mem_closure (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 s) :
    ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val ∈
      (Submodule.span ℂ (Set.range (lineSobRiesz (one_lt_of_one_lt_sobM_add_two_mul_sobD hs2)
        (χ j.val.1)))
        ).topologicalClosure := by
  classical
  have hs1 : (1 : ℝ) < s := one_lt_of_one_lt_sobM_add_two_mul_sobD hs2
  set R := lineSobRiesz (F := F) hs1 (χ j.val.1) with hR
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
  have hRK (t : ℝ) : R t ∈ K :=
    (Submodule.span ℂ (Set.range R)).le_topologicalClosure (Submodule.subset_span ⟨t, rfl⟩)
  -- The jets of type `ω` vanish on `Kᗮ`.
  have hω (l : SpectralStripJetIndex χ a 0 s) (hl : l.val.1 = j.val.1) (w : W(s)) (hw : w ∈ Kᗮ) :
      f l (N.mkQ w) = 0 := by
    obtain ⟨hl0, hlk⟩ := lineSob_jetIndex_data χ l
    rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hb.2 l) w, hl0, hl]
    exact lineSob_jets_vanish_of_orthogonal hs1 (χ j.val.1)
      (fun t ↦ Submodule.inner_right_of_mem_orthogonal (hRK t) hw) _ hlk _
  -- The jets of the other types vanish on `K`.
  have hother (l : SpectralStripJetIndex χ a 0 s) (hl : l.val.1 ≠ j.val.1) (v : W(s))
      (hv : v ∈ K) : f l (N.mkQ v) = 0 := by
    let Λ : W(s) →L[ℂ] ℂ := (f l).comp N.mkQL
    have hker : K ≤ LinearMap.ker (Λ : W(s) →ₗ[ℂ] ℂ) := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Λ.isClosed_ker)
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      change f l (N.mkQ (R t)) = 0
      obtain ⟨hl0, -⟩ := lineSob_jetIndex_data χ l
      obtain ⟨k, hk⟩ := lineMid_exists_ne χ hχ hl
      rw [stripSpacing_functional_apply a hα hI hs χ l (f l) (hb.2 l) (R t), hl0]
      calc ∫ y, (R t) y * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 l.val.2.2.2 y ∂μ𝔽 =
            ∫ y, star ((χ j.val.1) y : ℂ) * (fun τ ↦ Complex.exp (↑(-t * τ) * Complex.I) *
              ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) * Complex.exp (↑(l.val.2.2.1 * τ) *
                Complex.I) * (τ : ℂ) ^ l.val.2.2.2) (L y) * ((χ l.val.1) y : ℂ) ∂μ𝔽 := by
            refine integral_congr_ae ((lineSobRiesz_ae_profile hs1 (χ j.val.1) t).mono
              fun y hy ↦ ?_)
            dsimp only at hy ⊢
            rw [hR, hy, lineFour_spectralZeroJet_eq]
            ring
        _ = 0 := lineTwo_integral_orthogonal k (Ne.symm hk) (fun τ ↦
          Complex.exp (↑(-t * τ) * Complex.I) * ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) *
            Complex.exp (↑(l.val.2.2.1 * τ) * Complex.I) * (τ : ℂ) ^ l.val.2.2.2)
    exact hker hv
  -- The projection has the coordinates of the lift.
  set P := K.starProjection u with hP
  have hPK : P ∈ K := K.starProjection_apply_mem u
  have huP : u - P ∈ Kᗮ := K.sub_starProjection_mem_orthogonal u
  have hcoord (l : SpectralStripJetIndex χ a 0 s) : f l (N.mkQ P) = f l (N.mkQ u) := by
    by_cases hl : l.val.1 = j.val.1
    · have := hω l hl (u - P) huP
      rw [map_sub, map_sub, sub_eq_zero] at this
      exact this.symm
    · rw [hother l hl P hPK, hmk, hb.1.2.1 j l (fun h ↦ hl (by rw [h]))]
  have hq : N.mkQ P = N.mkQ u := lineMid_eq_of_coords x f hb.1 hcoord
  have hPu : P - u ∈ N := by
    rw [← Submodule.Quotient.eq N]
    exact hq
  have h1 : ⟪u, u - P⟫_ℂ = 0 := by
    have := Submodule.inner_left_of_mem_orthogonal hPu huN
    rw [show u - P = -(P - u) by abel, inner_neg_right, this, neg_zero]
  have h2 : ⟪P, u - P⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hPK huP
  have h3 : ⟪u - P, u - P⟫_ℂ = 0 := by rw [inner_sub_left, h1, h2, sub_zero]
  have hEq : u = P := sub_eq_zero.mp (inner_self_eq_zero.mp h3)
  rw [hEq]
  exact hPK

end Projection

/-! ## B2: localization of the lifts at every order -/

section Localization

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

/-- Along approximants `v_n → u = S_a x_j` with admissible profiles `ψ_n`, the vectors `w_n` with
profiles `μ ψ_n`, for a `C^{m+1}` multiplier `μ` with bounded derivatives that vanishes near the
ordinate of `j`, satisfy `⟪v_n, w_n⟫ → 0`: they converge to a vector of the theta subspace. By
Leibniz's rule the coordinate of `w_n` at a jet of order `k` is a fixed combination of the
coordinates of `v_n` at the jets of orders `≤ k` at the same zero (which are retained too), with
coefficients the derivatives of `μ` there; those coordinates converge to the coordinates of `x_j`,
which vanish except at `j`, where the derivatives of `μ` vanish. -/
private theorem lineSob_inner_tendsto (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 s) {v : ℕ → W(s)} {ψ : ℕ → ℝ → ℂ}
    (hv : Tendsto v atTop (𝓝 ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val))
    (hψ : ∀ n, FracAdmissible (sobM s) (sobD s) (ψ n))
    (hprof : ∀ n, LineSobHasProfile s (χ j.val.1) (v n) (ψ n))
    {μ : ℝ → ℂ} (hμC : ContDiff ℝ (sobM s + 1) μ) {B : ℝ}
    (hμB : ∀ i ≤ sobM s + 1, ∀ ξ, ‖iteratedDeriv i μ ξ‖ ≤ B)
    (hμ0 : μ =ᶠ[𝓝 j.val.2.2.1] fun _ ↦ 0) {w : ℕ → W(s)}
    (hw : ∀ n, LineSobHasProfile s (χ j.val.1) (w n) (fun ξ ↦ μ ξ * ψ n ξ)) :
    Tendsto (fun n ↦ ⟪v n, w n⟫_ℂ) atTop (𝓝 0) := by
  classical
  have hδ0 : 0 ≤ sobD s := sobD_nonneg (by linarith)
  have hδ1 : sobD s < 1 := sobD_lt_one s
  set N := globalThetaSobolev F a hI hs with hN
  obtain ⟨u, hu⟩ : ∃ u, u = (N.quotientEquivOrthogonal (x j)).val := ⟨_, rfl⟩
  rw [← hu] at hv
  have huN : u ∈ Nᗮ := hu ▸ (N.quotientEquivOrthogonal (x j)).property
  have hmk : N.mkQ u = x j := by
    rw [hu, Submodule.mkQ_apply, ← N.quotientEquivOrthogonal_symm_eq_mk _
      (N.quotientEquivOrthogonal (x j)).property]
    exact N.quotientEquivOrthogonal.symm_apply_apply (x j)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hμB 0 (Nat.zero_le _) 0)
  have hadm (n : ℕ) : FracAdmissible (sobM s) (sobD s) (fun ξ ↦ μ ξ * ψ n ξ) :=
    fracAdmissible_mul hδ0 hδ1 hμC hμB (hψ n)
  obtain ⟨C₀, hC₀, hG3⟩ := fracEnergy_mul_le (m := sobM s) hδ0 hδ1 0
  have hκ : 0 < (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ := by
    have := lineTwoScalar_pos (F := F)
    positivity
  have hmul {φ : ℝ → ℂ} (hφ : FracAdmissible (sobM s) (sobD s) φ) :
      (fracEnergy (sobM s) (sobD s) (fun ξ ↦ μ ξ * φ ξ)).toReal ≤
        C₀ * B ^ 2 * (fracEnergy (sobM s) (sobD s) φ).toReal := by
    have h := hG3 (μ := μ) (ψ := φ) (B := B ^ 2) (γ := 0) hμC (fun i hi x ↦ by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hμB i hi x) 2) hφ
    simp only [mul_zero, pow_zero, ENNReal.ofReal_one, one_mul] at h
    rw [← fracEnergy_eq_lintegral_fracDensity hφ.1] at h
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ.2.2.2) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  have hint (n : ℕ) : Integrable (ψ n) := by simpa using (hψ n).2.1 0 (Nat.zero_le _)
  have hintμ (n : ℕ) : Integrable (fun ξ ↦ μ ξ * ψ n ξ) := by
    simpa using (hadm n).2.1 0 (Nat.zero_le _)
  set Lc := Real.sqrt (C₀ * B ^ 2) with hLc
  -- The `w n` are Cauchy.
  have hlip (n k : ℕ) : ‖w n - w k‖ ≤ Lc * ‖v n - v k‖ := by
    have hdv := lineSob_profile_sub (hint n) (hint k) (hprof n) (hprof k)
    have hdw := lineSob_profile_congr
      (fun ξ ↦ by ring : ∀ ξ, μ ξ * ψ n ξ - μ ξ * ψ k ξ = μ ξ * (ψ n ξ - ψ k ξ))
      (lineSob_profile_sub (hintμ n) (hintμ k) (hw n) (hw k))
    have hd := lineFrac_admissible_sub (hψ n) (hψ k)
    have hmd := fracAdmissible_mul hδ0 hδ1 hμC hμB hd
    have e1 := lineSob_profile_norm_sq hs2 hd hdv
    have e2 := lineSob_profile_norm_sq hs2 hmd hdw
    have hE := hmul hd
    have h2 : ‖w n - w k‖ ^ 2 ≤ (Lc * ‖v n - v k‖) ^ 2 := by
      rw [e2, mul_pow, hLc, Real.sq_sqrt (by positivity), e1]
      calc (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
            (fracEnergy (sobM s) (sobD s) fun ξ ↦ μ ξ * (ψ n ξ - ψ k ξ)).toReal ≤
            (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
              (C₀ * B ^ 2 * (fracEnergy (sobM s) (sobD s) fun ξ ↦ ψ n ξ - ψ k ξ).toReal) :=
            mul_le_mul_of_nonneg_left hE hκ.le
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hwc : CauchySeq w := by
    have hvc := hv.cauchySeq
    rw [Metric.cauchySeq_iff] at hvc ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hvc (ε / (Lc + 1)) (by positivity)
    refine ⟨N₀, fun n hn k hk ↦ ?_⟩
    have h1 := hN₀ n hn k hk
    rw [dist_eq_norm] at h1 ⊢
    calc ‖w n - w k‖ ≤ Lc * ‖v n - v k‖ := hlip n k
      _ ≤ (Lc + 1) * ‖v n - v k‖ := by nlinarith [norm_nonneg (v n - v k)]
      _ < (Lc + 1) * (ε / (Lc + 1)) := by gcongr
      _ = ε := by
          have : Lc + 1 ≠ 0 := by have := Real.sqrt_nonneg (C₀ * B ^ 2); linarith
          field_simp
  obtain ⟨wl, hwl⟩ := cauchySeq_tendsto_of_complete hwc
  -- The limit lies in the theta subspace.
  have hvl (l : SpectralStripJetIndex χ a 0 s) :
      Tendsto (fun n ↦ f l (N.mkQ (v n))) atTop (𝓝 (f l (x j))) := by
    rw [← hmk]
    exact ((((f l).comp N.mkQL).continuous.tendsto u).comp hv)
  have hμd (i : ℕ) : iteratedDeriv i μ j.val.2.2.1 = 0 := by
    rw [hμ0.iteratedDeriv_eq i, iteratedDeriv_const]
    split_ifs <;> rfl
  have hzero (l : SpectralStripJetIndex χ a 0 s) :
      Tendsto (fun n ↦ f l (N.mkQ (w n))) atTop (𝓝 0) := by
    obtain ⟨-, hlk⟩ := lineSob_jetIndex_data χ l
    set k := l.val.2.2.2 with hk
    set γ' := l.val.2.2.1 with hγ'
    have hkm : k ≤ sobM s := le_sobM_of_two_mul_add_one_lt hlk
    by_cases hl : l.val.1 = j.val.1
    · have heq (n : ℕ) : f l (N.mkQ (w n)) = ∑ i ∈ Finset.range (k + 1),
          ((-Complex.I) ^ k * (k.choose i : ℂ) * iteratedDeriv i μ γ' * Complex.I ^ (k - i)) *
            ((-Complex.I) ^ (k - i) * iteratedDeriv (k - i) (ψ n) γ') := by
        rw [lineSob_coord a hα hI hs hs2 χ hχ f hb.2 l (hadm n) (hw n), ite_eq_left hl,
          iteratedDeriv_fun_mul ((hμC.of_le (by exact_mod_cast (by omega : k ≤ sobM s + 1)))
            |>.contDiffAt) (((hψ n).1.of_le (by exact_mod_cast hkm)).contDiffAt),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : Complex.I ^ (k - i) * (-Complex.I) ^ (k - i) = 1 := by
          rw [← mul_pow]
          simp
        linear_combination (-((-Complex.I) ^ k * (k.choose i : ℂ) * iteratedDeriv i μ γ' *
          iteratedDeriv (k - i) (ψ n) γ')) * h1
      simp_rw [heq]
      rw [show (0 : ℂ) = ∑ i ∈ Finset.range (k + 1), (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      obtain ⟨l', hl'⟩ : ∃ l' : SpectralStripJetIndex χ a 0 s,
          l'.val = (l.val.1, l.val.2.1, l.val.2.2.1, k - i) :=
        ⟨⟨(l.val.1, l.val.2.1, l.val.2.2.1, k - i), lt_of_le_of_lt (Nat.sub_le k i) l.property⟩,
          rfl⟩
      have hl'1 : l'.val.1 = j.val.1 := by rw [hl']; exact hl
      have hl'3 : l'.val.2.2.1 = γ' := by rw [hl']
      have hl'4 : l'.val.2.2.2 = k - i := by rw [hl']
      have hc (n : ℕ) : (-Complex.I) ^ (k - i) * iteratedDeriv (k - i) (ψ n) γ' =
          f l' (N.mkQ (v n)) := by
        rw [lineSob_coord a hα hI hs hs2 χ hχ f hb.2 l' (hψ n) (hprof n), ite_eq_left hl'1,
          hl'3, hl'4]
      simp_rw [hc]
      have hlim := (hvl l').const_mul
        ((-Complex.I) ^ k * (k.choose i : ℂ) * iteratedDeriv i μ γ' * Complex.I ^ (k - i))
      have h0 : (-Complex.I) ^ k * (k.choose i : ℂ) * iteratedDeriv i μ γ' * Complex.I ^ (k - i) *
          f l' (x j) = 0 := by
        by_cases hlj : l' = j
        · have : γ' = j.val.2.2.1 := by rw [← hl'3, hlj]
          rw [this, hμd i]
          ring
        · rw [hb.1.2.1 j l' (Ne.symm hlj), mul_zero]
      rwa [h0] at hlim
    · have heq (n : ℕ) : f l (N.mkQ (w n)) = 0 := by
        rw [lineSob_coord a hα hI hs hs2 χ hχ f hb.2 l (hadm n) (hw n), ite_eq_right hl]
      simp_rw [heq]
      exact tendsto_const_nhds
  have hcoordlim (l : SpectralStripJetIndex χ a 0 s) : f l (N.mkQ wl) = 0 :=
    tendsto_nhds_unique ((((f l).comp N.mkQL).continuous.tendsto wl).comp hwl) (hzero l)
  have hwlN : wl ∈ N := by
    have : N.mkQ wl = 0 := lineMid_eq_of_coords x f hb.1 (w := 0)
      fun l ↦ by rw [hcoordlim l, map_zero]
    exact (Submodule.Quotient.mk_eq_zero N).mp this
  have hlim := Filter.Tendsto.inner (𝕜 := ℂ) hv hwl
  rwa [Submodule.inner_left_of_mem_orthogonal hwlN huN] at hlim

/-- The cut-off defect at every order: if `v` has profile `ψ` and `w` has profile `(1 - e) ψ`,
then `fracEnergy ψ ≤ fracEnergy (e ψ) + 2 (2π c) |⟪v, w⟫|`. -/
private theorem lineSob_energy_le_cutoff {s : ℝ} (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    {η : PontryaginDual C𝔽} {v w : W(s)} {ψ e : ℝ → ℂ}
    (hψ : FracAdmissible (sobM s) (sobD s) ψ)
    (h1 : FracAdmissible (sobM s) (sobD s) (fun ξ ↦ (1 - e ξ) * ψ ξ))
    (h2 : FracAdmissible (sobM s) (sobD s) (fun ξ ↦ e ξ * ψ ξ))
    (hv : LineSobHasProfile s η v ψ) (hw : LineSobHasProfile s η w (fun ξ ↦ (1 - e ξ) * ψ ξ)) :
    fracEnergy (sobM s) (sobD s) ψ ≤ fracEnergy (sobM s) (sobD s) (fun ξ ↦ e ξ * ψ ξ) +
      ENNReal.ofReal (2 * (2 * Real.pi * (lineTwoScalar F : ℝ)) * ‖⟪v, w⟫_ℂ‖) := by
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  have hd := lineSob_profile_congr (fun ξ ↦ by ring : ∀ ξ, ψ ξ - (1 - e ξ) * ψ ξ = e ξ * ψ ξ)
    (lineSob_profile_sub (by simpa using hψ.2.1 0 (Nat.zero_le _))
      (by simpa using h1.2.1 0 (Nat.zero_le _)) hv hw)
  have n1 := lineSob_profile_norm_sq hs2 hψ hv
  have n3 := lineSob_profile_norm_sq hs2 h2 hd
  have hsq : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, w⟫_ℂ + ‖w‖ ^ 2 := norm_sub_sq v w
  have hre : RCLike.re ⟪v, w⟫_ℂ ≤ ‖⟪v, w⟫_ℂ‖ := RCLike.re_le_norm _
  have hκ : 0 < 2 * Real.pi * (lineTwoScalar F : ℝ) := by positivity
  have hreal : (fracEnergy (sobM s) (sobD s) ψ).toReal ≤
      (fracEnergy (sobM s) (sobD s) (fun ξ ↦ e ξ * ψ ξ)).toReal +
        2 * (2 * Real.pi * (lineTwoScalar F : ℝ)) * ‖⟪v, w⟫_ℂ‖ := by
    have hv2 : ‖v‖ ^ 2 ≤ ‖v - w‖ ^ 2 + 2 * ‖⟪v, w⟫_ℂ‖ := by nlinarith [sq_nonneg ‖w‖]
    rw [n1, n3] at hv2
    have := mul_le_mul_of_nonneg_left hv2 hκ.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul, one_mul] at this
    linarith
  rw [← ENNReal.ofReal_toReal hψ.2.2.2, ← ENNReal.ofReal_toReal h2.2.2.2,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B2 of #7406, definition: the localization of the
lifts at width zero and every order). The vector `u` is localized at `γ` with rate `θ` for `η`:
it is approximated, to every precision `ε`, by vectors with admissible profiles whose energy at
distance `k ≤ K` from `γ` is at most `θ^k` times their energy, up to `ε` (`LineFracLocalized` at
every order `s > 1` other than `2`).
Reconstruction: The paper does not use this; it is the localization hypothesis of the backward
direction of #7406 (scope note, chunk B2), with the Gagliardo form of the norm of order `s`. -/
def LineSobLocalized (s : ℝ) (η : PontryaginDual C𝔽) (u : W(s)) (γ θ : ℝ) : Prop :=
  ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∃ (ψ : ℝ → ℂ) (v : W(s)), FracAdmissible (sobM s) (sobD s) ψ ∧
    LineSobHasProfile s η v ψ ∧ ‖v - u‖ ≤ ε ∧
    ∀ k ≤ K, (fracTail (sobM s) (sobD s) ψ γ k).toReal ≤
      θ ^ k * (fracEnergy (sobM s) (sobD s) ψ).toReal + ε

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B2 of the backward direction of #7406,
localization, at every order `s > 1` other than `2`). At width zero and order `s > 1` other than `2`
there is one rate `θ ∈ (0, 1)`, independent of the configuration of the zeros, such that the
isometric lift `S_a x_j` of every basis vector, of every jet order and at zeros of every
multiplicity, is localized at the ordinate of `j` with rate `θ`. The lift lies in the closed span of
the Riesz vectors of order zero of its type (`lineSob_lift_mem_closure`), so it is a limit of Bessel
combinations `∑ c_t k_{s/2}(· - t)`, which are admissible (`lineSob_besselInterp_hasProfile`).
Cutting them off at distance `R` from the ordinate keeps the vanishing of the coordinates of the
lift (the cut-off is one near the ordinate, and the retained jet orders at a zero form an initial
segment), so `fracEnergy ψ ≤ fracEnergy (η_R ψ) + d_R` with defects `d_R → 0`
(`lineSob_inner_tendsto`), and the non-local hole-filling step `fracEnergy_cutoff_hole` with the
discrete Lyapunov argument `tail_iterate_nonlocal` gives the rate `θ = 1 - (1 - q)/(1 + C)`,
where `C`, `q` depend on `s` and the cut-offs only.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
hole-filling argument of the scope note for #7406 (chunks G4, G5, C5) with the Gagliardo form of
the norm, whose jump kernel has an exponential tail. -/
theorem lineSob_localized (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ j : SpectralStripJetIndex χ a 0 s,
      LineSobLocalized s (χ j.val.1)
        ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val j.val.2.2.1 θ := by
  classical
  have hδ0 : 0 ≤ sobD s := sobD_nonneg (by linarith)
  have hδ1 : sobD s < 1 := sobD_lt_one s
  obtain ⟨Bc, hBc, hcut⟩ := lineSob_cutoff (sobM s)
  obtain ⟨C, q, hC, hq0, hq1, hhole⟩ := fracEnergy_cutoff_hole (m := sobM s) hδ0 hδ1 Bc
  have hr0 : 0 < (1 - q) / (1 + C) := div_pos (by linarith) (by linarith)
  have hr1 : (1 - q) / (1 + C) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨1 - (1 - q) / (1 + C), by linarith, by linarith, fun j K ε hε ↦ ?_⟩
  set γ := j.val.2.2.1 with hγ
  set u := ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val with hu
  -- Approximants from the closed span of the Riesz vectors.
  have hmem := lineSob_lift_mem_closure a hα hI hs hs2 χ hχ x f hb j
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  obtain ⟨v, hvmem, hvlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have hrep (n : ℕ) : ∃ ψ, FracAdmissible (sobM s) (sobD s) ψ ∧
      LineSobHasProfile s (χ j.val.1) (v n) ψ := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hvmem n)
    have hae := lineSobRiesz_sum_ae (F := F) (one_lt_of_one_lt_sobM_add_two_mul_sobD hs2)
      (χ j.val.1) c.support c
    obtain ⟨hadm, hprof⟩ := lineSob_besselInterp_hasProfile hs2 (χ j.val.1) c.support c hae
    refine ⟨_, hadm, ?_⟩
    rw [← hc]
    exact hprof
  choose ψ hψ hprof using hrep
  -- The cut-offs at every integer radius, one near the ordinate.
  have hcutR (R : ℕ) := hcut γ ((R : ℝ) + 1 / 4) (by positivity)
  choose η hηC hηB h1ηB hin hout using hcutR
  have hin' (R : ℕ) (x : ℝ) (hx : |x - γ| ≤ R) : η R x = 1 := hin R x (by linarith)
  have hout' (R : ℕ) (x : ℝ) (hx : (R : ℝ) + 1 ≤ |x - γ|) : η R x = 0 :=
    hout R x (by linarith)
  have h1ηC (R : ℕ) : ContDiff ℝ (sobM s + 1) (fun ξ ↦ 1 - η R ξ) := contDiff_const.sub (hηC R)
  have hadm1 (R n : ℕ) : FracAdmissible (sobM s) (sobD s) (fun ξ ↦ (1 - η R ξ) * ψ n ξ) :=
    fracAdmissible_mul hδ0 hδ1 (h1ηC R) (h1ηB R) (hψ n)
  have hadm2 (R n : ℕ) : FracAdmissible (sobM s) (sobD s) (fun ξ ↦ η R ξ * ψ n ξ) :=
    fracAdmissible_mul hδ0 hδ1 (hηC R) (hηB R) (hψ n)
  have hwex (R n : ℕ) : ∃ w : W(s),
      LineSobHasProfile s (χ j.val.1) w (fun ξ ↦ (1 - η R ξ) * ψ n ξ) :=
    lineSob_exists_profile hs2 _ (hadm1 R n)
  choose w hw using hwex
  -- The defects tend to zero.
  set d : ℕ → ℕ → ℝ := fun R n ↦
    2 * (2 * Real.pi * (lineTwoScalar F : ℝ)) * ‖⟪v n, w R n⟫_ℂ‖ with hd
  have hd0 (R n : ℕ) : 0 ≤ d R n := by
    have := lineTwoScalar_pos (F := F)
    simp only [hd]
    positivity
  have hd_tend (R : ℕ) : Tendsto (fun n ↦ d R n) atTop (𝓝 0) := by
    have hm0 : (fun ξ ↦ 1 - η R ξ) =ᶠ[𝓝 γ] fun _ ↦ 0 := by
      filter_upwards [Metric.ball_mem_nhds γ (by norm_num : (0 : ℝ) < 1 / 4)] with ξ hξ
      rw [Metric.mem_ball, Real.dist_eq] at hξ
      rw [hin R ξ (by have := (Nat.cast_nonneg R : (0 : ℝ) ≤ R); linarith), sub_self]
    have hlim := lineSob_inner_tendsto a hα hI hs hs2 χ hχ x f hb j hvlim hψ hprof
      (h1ηC R) (h1ηB R) hm0 (hw R)
    have h2 := hlim.norm.const_mul (2 * (2 * Real.pi * (lineTwoScalar F : ℝ)))
    simpa [hd] using h2
  have hsum : Tendsto (fun n ↦ ∑ R ∈ Finset.range K, d R n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range K) fun R _ ↦ hd_tend R
  have hdist : Tendsto (fun n ↦ ‖v n - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hvlim
  obtain ⟨n, hn1, hn2⟩ := ((hsum.eventually (Iic_mem_nhds hε)).and
    (hdist.eventually (Iic_mem_nhds hε))).exists
  refine ⟨ψ n, v n, hψ n, hprof n, hn2, fun k hk ↦ ?_⟩
  -- Hole filling for `ψ n`.
  obtain ⟨hsa, htail, hen⟩ := lineFrac_shell_toReal_facts (hψ n) γ
  have hfin (i : ℕ) : fracShell (sobM s) (sobD s) (ψ n) γ i ≠ ⊤ :=
    ne_top_of_le_ne_top (hψ n).2.2.2 (lineFrac_shell_le_energy (hψ n).1 γ i)
  set E := (fracEnergy (sobM s) (sobD s) (ψ n)).toReal with hE
  set dd : ℕ → ℝ := fun R ↦ if R < K then d R n else E with hdd
  have hdd0 (R : ℕ) : 0 ≤ dd R := by
    simp only [hdd]
    split_ifs
    · exact hd0 R n
    · exact ENNReal.toReal_nonneg
  have hstep (R : ℕ) :
      ∑' i : ℕ, (fracShell (sobM s) (sobD s) (ψ n) γ (i + (R + 1))).toReal ≤
        C * ∑ i ∈ Finset.range (R + 1),
          q ^ (R - i) * (fracShell (sobM s) (sobD s) (ψ n) γ i).toReal + dd R := by
    rw [htail (R + 1)]
    have hS0 : 0 ≤ C * ∑ i ∈ Finset.range (R + 1),
        q ^ (R - i) * (fracShell (sobM s) (sobD s) (ψ n) γ i).toReal :=
      mul_nonneg hC (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hq0.le _)
        ENNReal.toReal_nonneg)
    by_cases hR : R < K
    · simp only [hdd, hR, ↓reduceIte]
      have hG := hhole γ R (hηC R) (hηB R) (hin' R) (hout' R) (hψ n)
      have hdef := lineSob_energy_le_cutoff hs2 (hψ n) (hadm1 R n) (hadm2 R n) (hprof n)
        (hw R n)
      have hcomb : fracEnergy (sobM s) (sobD s) (fun ξ ↦ η R ξ * ψ n ξ) +
          fracTail (sobM s) (sobD s) (ψ n) γ ((R : ℝ) + 1) ≤
          fracEnergy (sobM s) (sobD s) (fun ξ ↦ η R ξ * ψ n ξ) +
            (ENNReal.ofReal (d R n) + ENNReal.ofReal C * ∑ i ∈ Finset.range (R + 1),
              ENNReal.ofReal (q ^ (R - i)) * fracShell (sobM s) (sobD s) (ψ n) γ i) := by
        refine hG.trans ?_
        rw [← add_assoc]
        exact add_le_add_left hdef _
      have hT := ENNReal.le_of_add_le_add_left (hadm2 R n).2.2.2 hcomb
      have hrhs : ENNReal.ofReal (d R n) + ENNReal.ofReal C * ∑ i ∈ Finset.range (R + 1),
          ENNReal.ofReal (q ^ (R - i)) * fracShell (sobM s) (sobD s) (ψ n) γ i ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i))⟩
      have h2 := ENNReal.toReal_mono hrhs hT
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i))),
        ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ ↦
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i),
        ENNReal.toReal_ofReal (hd0 R n), ENNReal.toReal_ofReal hC] at h2
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hq0.le _)] at h2
      push_cast
      linarith
    · simp only [hdd, hR, ↓reduceIte]
      have : (fracTail (sobM s) (sobD s) (ψ n) γ ((R + 1 : ℕ) : ℝ)).toReal ≤ E :=
        ENNReal.toReal_mono (hψ n).2.2.2 (lineFrac_tail_le_energy (hψ n).1 γ _)
      linarith
  have hit := tail_iterate_nonlocal hC hq0.le hq1 (fun i ↦ ENNReal.toReal_nonneg) hdd0 hsa
    hstep k
  rw [htail k, hen] at hit
  refine hit.trans (add_le_add le_rfl (le_trans ?_ hn1))
  calc ∑ R ∈ Finset.range k, dd R = ∑ R ∈ Finset.range k, d R n :=
        Finset.sum_congr rfl fun R hR ↦ by
          simp only [hdd, lt_of_lt_of_le (Finset.mem_range.mp hR) hk, ↓reduceIte]
    _ ≤ ∑ R ∈ Finset.range K, d R n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun R _ _ ↦ hd0 R n

end Localization

/-! ## B3: the output of a profile vector and the row bound at every order -/

section Row

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a profile vector at width zero, every order
`s > 1` other than `2`). If `v` has the admissible profile `ψ` for `η`, then `A(φ) v - M_z v` has
the profile `(M - M_z) ψ`, where `M = lineMellin η φ` is the Mellin transform of the test on the
line.
Reconstruction: The paper does not state this; it is `outputProfile_fourier_of_integrable`
read through Fourier inversion (`lineFrac_output_profile` at every order). -/
theorem lineSob_output_profile {s : ℝ} (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ s)
    (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (φ : BruhatCompactSupport C𝔽) (η : PontryaginDual C𝔽) (Mz : ℂ) {v : W(s)}
    {ψ : ℝ → ℂ} (hψ : FracAdmissible (sobM s) (sobD s) ψ) (hv : LineSobHasProfile s η v ψ) :
    LineSobHasProfile s η
      (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ v - Mz • v)
      (fun ξ ↦ (lineMellin η φ ξ - Mz) * ψ ξ) := by
  obtain ⟨hm, hUi, hinv, -, -⟩ := lineSob_angularInvFourier_facts hs2 hψ
  have hψi : Integrable ψ := by simpa using hψ.2.1 0 (Nat.zero_le _)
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
  have hO (τ : ℝ) : outputProfile η φ Mz P τ =
      lineFourLogProfile F (fun ξ ↦ (lineMellin η φ ξ - Mz) * ψ ξ) τ := by
    have h := fourierInv_angular hOi hOc hTi τ
    simp_rw [hOf, hPf] at h
    have h2π : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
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
  filter_upwards [lineSob_output_ae hI hs φ η Mz v P hv] with y hy
  rw [hy, hO]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B3 of the backward direction of #7406 at every
order `s > 1` other than `2`, the core estimate). There is `C₃`, depending on `s` and `N` only, with
the following property. Let `u` be localized at `γ` with rate `θ ∈ (0, 1)` for `η`, and let `T` be a
continuous map that multiplies admissible profiles of `η` by a `C^{m+1}` function `μ` whose
derivatives of order `≤ m + 1` satisfy `|μ^(i)(ξ)|² ≤ B (1 + |ξ - γ|)^{2N}` and
`|μ^(i)(ξ)|² ≤ B'`. Then `‖T u‖² ≤ C₃ B (∑ (k + 2)^{2N} θ^k) ‖u‖²`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is
`lineFrac_apply_norm_sq_le_of_localized` at every order, with the multiplier bound
`fracEnergy_mul_le_min`. -/
theorem lineSob_apply_norm_sq_le_of_localized {s : ℝ} (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (N : ℕ) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {η : PontryaginDual C𝔽} {u : W(s)} {γ θ : ℝ}, 0 < θ → θ < 1 →
      LineSobLocalized s η u γ θ → ∀ (T : W(s) → W(s)), Continuous T → ∀ {μ : ℝ → ℂ},
      ContDiff ℝ (sobM s + 1) μ → ∀ {B B' : ℝ},
      (∀ i ≤ sobM s + 1, ∀ ξ, ‖iteratedDeriv i μ ξ‖ ^ 2 ≤ B * (1 + |ξ - γ|) ^ (2 * N)) →
      (∀ i ≤ sobM s + 1, ∀ ξ, ‖iteratedDeriv i μ ξ‖ ^ 2 ≤ B') →
      (∀ ψ v, FracAdmissible (sobM s) (sobD s) ψ → LineSobHasProfile s η v ψ →
        LineSobHasProfile s η (T v) (fun ξ ↦ μ ξ * ψ ξ)) →
      ‖T u‖ ^ 2 ≤ C₃ * B * (∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k) * ‖u‖ ^ 2 := by
  have hδ0 : 0 ≤ sobD s := sobD_nonneg (by linarith [one_lt_of_one_lt_sobM_add_two_mul_sobD hs2])
  have hδ1 : sobD s < 1 := sobD_lt_one s
  obtain ⟨C₃, hC₃, hG⟩ := fracEnergy_mul_le_min (m := sobM s) hδ0 hδ1 N
  refine ⟨C₃, hC₃, fun {η u γ θ} hθ0 hθ1 hloc T hTc μ hμC B B' hμ hμ' hT ↦ ?_⟩
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  set κc : ℝ := (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ with hκc
  have hκc0 : 0 < κc := by positivity
  have hB0 : 0 ≤ B := by
    have h := hμ 0 (Nat.zero_le _) γ
    rw [sub_self, abs_zero, add_zero, one_pow, mul_one] at h
    exact (sq_nonneg _).trans h
  have hB'0 : 0 ≤ B' := (sq_nonneg _).trans (hμ' 0 (Nat.zero_le _) 0)
  have hμb : ∀ i ≤ sobM s + 1, ∀ ξ, ‖iteratedDeriv i μ ξ‖ ≤ Real.sqrt B' := fun i hi ξ ↦ by
    simpa [abs_norm] using Real.abs_le_sqrt (hμ' i hi ξ)
  set S : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k with hS
  have hSs := lineFour_summable_shell hθ0 hθ1 (2 * N)
  -- Step 1: the bound with a finite sum and a tail term, for every `K`.
  have hstep (K : ℕ) : ‖T u‖ ^ 2 ≤ C₃ * (B * ∑ k ∈ Finset.range K,
      ((k : ℝ) + 2) ^ (2 * N) * θ ^ k + B' * θ ^ K) * ‖u‖ ^ 2 := by
    choose ψs vs hψs hvs hdist htail using fun n : ℕ ↦ hloc K (1 / ((n : ℝ) + 1)) (by positivity)
    set P := ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k with hP
    set Q₀ := ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) with hQ₀
    set A := C₃ * (B * P + B' * θ ^ K) with hA
    set Cst := κc * C₃ * (B * Q₀ + B') with hCst
    have hbound (n : ℕ) : ‖T (vs n)‖ ^ 2 ≤ A * ‖vs n‖ ^ 2 + Cst * (1 / ((n : ℝ) + 1)) := by
      set ε := 1 / ((n : ℝ) + 1) with hε
      have hε0 : 0 ≤ ε := by positivity
      have hadm := fracAdmissible_mul hδ0 hδ1 hμC hμb (hψs n)
      have hnormT := lineSob_profile_norm_sq hs2 hadm (hT _ _ (hψs n) (hvs n))
      have hnormv := lineSob_profile_norm_sq hs2 (hψs n) (hvs n)
      have hE := (hG hμC hμ hμ' (hψs n)).trans (mul_le_mul' le_rfl
        (lineFrac_lintegral_min_weight_le_tails (m := sobM s) (δ := sobD s) (ψs n) γ B B' N K))
      have htfin (k : ℕ) : fracTail (sobM s) (sobD s) (ψs n) γ k ≠ ⊤ :=
        ne_top_of_le_ne_top (hψs n).2.2.2 (lineFrac_tail_le_energy (hψs n).1 γ _)
      have hsumfin : ∑ k ∈ Finset.range K, ENNReal.ofReal (B * ((k : ℝ) + 2) ^ (2 * N)) *
          fracTail (sobM s) (sobD s) (ψs n) γ k ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htfin k)
      have hrhs : ENNReal.ofReal C₃ * (∑ k ∈ Finset.range K,
          ENNReal.ofReal (B * ((k : ℝ) + 2) ^ (2 * N)) *
            fracTail (sobM s) (sobD s) (ψs n) γ k +
          ENNReal.ofReal B' * fracTail (sobM s) (sobD s) (ψs n) γ K) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
          ⟨hsumfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htfin K)⟩)
      have hE2 := ENNReal.toReal_mono hrhs hE
      rw [ENNReal.toReal_mul, ENNReal.toReal_add hsumfin
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htfin K)),
        ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htfin k),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₃, ENNReal.toReal_ofReal hB'0] at hE2
      have hofr (k : ℕ) : (ENNReal.ofReal (B * ((k : ℝ) + 2) ^ (2 * N))).toReal =
          B * ((k : ℝ) + 2) ^ (2 * N) := ENNReal.toReal_ofReal (by positivity)
      simp only [ENNReal.toReal_mul, hofr] at hE2
      set Qn := (fracEnergy (sobM s) (sobD s) (ψs n)).toReal with hQn
      have hQn0 : 0 ≤ Qn := ENNReal.toReal_nonneg
      have hsumT : ∑ k ∈ Finset.range K, B * ((k : ℝ) + 2) ^ (2 * N) *
          (fracTail (sobM s) (sobD s) (ψs n) γ k).toReal ≤ B * (P * Qn + Q₀ * ε) := by
        calc ∑ k ∈ Finset.range K, B * ((k : ℝ) + 2) ^ (2 * N) *
              (fracTail (sobM s) (sobD s) (ψs n) γ k).toReal
            ≤ ∑ k ∈ Finset.range K, B * ((k : ℝ) + 2) ^ (2 * N) * (θ ^ k * Qn + ε) :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (htail n k (Finset.mem_range.mp hk).le) (by positivity)
          _ = B * (P * Qn + Q₀ * ε) := by
              rw [hP, hQ₀, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
      have htK := htail n K le_rfl
      have hμint : (fracEnergy (sobM s) (sobD s) (fun ξ ↦ μ ξ * ψs n ξ)).toReal ≤
          C₃ * (B * (P * Qn + Q₀ * ε) + B' * (θ ^ K * Qn + ε)) :=
        hE2.trans (mul_le_mul_of_nonneg_left (add_le_add hsumT
          (mul_le_mul_of_nonneg_left htK hB'0)) hC₃)
      rw [hnormT, hnormv]
      calc κc * (fracEnergy (sobM s) (sobD s) fun ξ ↦ μ ξ * ψs n ξ).toReal
          ≤ κc * (C₃ * (B * (P * Qn + Q₀ * ε) + B' * (θ ^ K * Qn + ε))) :=
            mul_le_mul_of_nonneg_left hμint hκc0.le
        _ = A * (κc * Qn) + Cst * ε := by rw [hA, hCst]; ring
    have hv_tend : Tendsto vs atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n ↦ norm_nonneg _) hdist tendsto_one_div_add_atTop_nhds_zero_nat
    have hL : Tendsto (fun n ↦ ‖T (vs n)‖ ^ 2) atTop (𝓝 (‖T u‖ ^ 2)) :=
      (((hTc.tendsto u).comp hv_tend).norm).pow 2
    have hR : Tendsto (fun n : ℕ ↦ A * ‖vs n‖ ^ 2 + Cst * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (A * ‖u‖ ^ 2 + Cst * 0)) :=
      ((hv_tend.norm.pow 2).const_mul A).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Cst)
    have := le_of_tendsto_of_tendsto' hL hR hbound
    rwa [mul_zero, add_zero] at this
  -- Step 2: let `K → ∞`.
  have hstep' (K : ℕ) : ‖T u‖ ^ 2 ≤ C₃ * (B * S + B' * θ ^ K) * ‖u‖ ^ 2 := by
    refine (hstep K).trans ?_
    gcongr
    exact hSs.sum_le_tsum _ fun k _ ↦ by positivity
  have hlim : Tendsto (fun K : ℕ ↦ C₃ * (B * S + B' * θ ^ K) * ‖u‖ ^ 2) atTop
      (𝓝 (C₃ * (B * S + B' * 0) * ‖u‖ ^ 2)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul B').const_add
      (B * S)).const_mul C₃ |>.mul_const _
  have := ge_of_tendsto' hlim hstep'
  rw [mul_zero, add_zero] at this
  linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jet functionals on the line, every order). At width
zero, the functional of a retained jet of order `k`, pulled back to `W(s)`, has norm at most
`(c ∫ τ^{2k} (1 + τ²)^{-s/2})^{1/2}`.
Reconstruction: The paper does not state this; Cauchy–Schwarz (`stripSpacing_pairing_le`), as
`lineSob_functional_norm_sq_le` at order zero. -/
theorem lineSob_functional_norm_le (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a 0 s) (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs l).toLp
        (spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2)) :
    ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ ≤ Real.sqrt ((lineTwoScalar F : ℝ) *
      ∫ τ : ℝ, τ ^ (2 * l.val.2.2.2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) := by
  obtain ⟨hl0, hlk⟩ := lineSob_jetIndex_data χ l
  set t := l.val.2.2.1
  set k := l.val.2.2.2
  set R : ℝ → ℂ := fun τ ↦ Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ k with hR
  have hRm : Measurable R := by simp only [hR]; fun_prop
  have hpt (τ : ℝ) : ‖R τ‖ ^ 2 * (intervalSobolevDensity (-0) 0 s τ)⁻¹ =
      τ ^ (2 * k) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
    simp only [hR, lineSob_density, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    rw [← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
  have hRi : Integrable (fun τ ↦ ‖R τ‖ ^ 2 * (intervalSobolevDensity (-0) 0 s τ)⁻¹) := by
    simp_rw [hpt]
    exact lineSob_integrable_moment hlk
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
  change ‖Λ ((globalThetaSobolev F a hI hs).mkQ y)‖ ≤ _
  rw [stripSpacing_functional_apply a hα hI hs χ l Λ hΛ y, hl0]
  have hpair := (stripSpacing_pairing_le (χ l.val.1) R hRm hRi y).2
  have heq : ∫ g, y g * spectralZeroJet (χ l.val.1) 0 t k g ∂μ𝔽 =
      ∫ g, y g * (((χ l.val.1) g : ℂ) * R (L g)) ∂μ𝔽 := by
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    simp only [lineFour_spectralZeroJet_eq, hR]
    ring
  rw [heq]
  refine hpair.trans (le_of_eq ?_)
  simp_rw [hpt]
  ring

set_option maxHeartbeats 400000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B3 of the backward direction of #7406, the row
bound, at every order `s > 1` other than `2`). For a localized lift `u` of a jet at `γ` of type `ω`,
of every order, and a test whose Mellin transform of type `ω` decays like `K₀ (1 + |w| + κ)^{-N}` on
`|Re w| ≤ m + 1`, `m = sobM s`, the row `‖f_j ∘ q‖ ‖G A(φ) u‖` is at most
`C_N K₀ (1 + |γ| + κ)^{-N} ‖u‖`, with `C_N` depending on `s`, `θ`, `N` and `F` only. As
`lineFrac_row_le`: the projection `G` onto the theta subspace moves `A(φ) u` at most as far as
`A(φ) u - M(γ) u`, the multiplier `M - M(γ)` and its `m + 1` derivatives are bounded by
`lineSob_mellin_multiplier`, and `lineSob_apply_norm_sq_le_of_localized` sums the shells against
`θ^k`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
row bound of the scope note for #7406 (chunk C6). -/
theorem lineSob_row_le (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : BruhatCompactSupport C𝔽)
      (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
      (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
      (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs)),
      (∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
        (spectralStripJet_memLp χ hα hs j).toLp
          (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) →
      ∀ (j : SpectralStripJetIndex χ a 0 s),
      LineSobLocalized s (χ j.val.1)
        ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val j.val.2.2.1 θ →
      ∀ {κ K₀ : ℝ}, 0 ≤ κ →
      (∀ w : ℂ, |w.re| ≤ (sobM s : ℝ) + 1 →
        (1 + ‖w‖ + κ) ^ N * ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ j.val.1) w g ∂μ𝔽‖ ≤
          K₀) →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖(globalThetaSobolev F a hI hs).starProjection
          (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val)‖ ≤
        C * K₀ / (1 + |j.val.2.2.1| + κ) ^ N *
          ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ := by
  obtain ⟨C₃, hC₃, hloc3⟩ := lineSob_apply_norm_sq_le_of_localized (F := F) hs2 N
  set S : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun k ↦ by positivity
  set n := sobM s + 1 with hn
  set Cf : ℝ := ∑ k ∈ Finset.range (sobM s + 1), Real.sqrt ((lineTwoScalar F : ℝ) *
    ∫ τ : ℝ, τ ^ (2 * k) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) with hCf
  have hCf0 : 0 ≤ Cf := Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _
  refine ⟨Cf * Real.sqrt (4 * C₃ * S) * 2 ^ (n * N), by positivity,
    fun φ χ x f hf j hloc κ K₀ hκ hK ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val :=
    ⟨_, rfl⟩
  have huN : u ∈ (globalThetaSobolev F a hI hs)ᗮ :=
    hu ▸ ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).property
  rw [← hu]
  rw [← hu] at hloc
  obtain ⟨A, hA⟩ : ∃ A,
      A = hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ := ⟨_, rfl⟩
  rw [← hA]
  obtain ⟨Mz, hMz⟩ : ∃ Mz, Mz = lineMellin (χ j.val.1) φ j.val.2.2.1 := ⟨_, rfl⟩
  obtain ⟨T, hTv⟩ : ∃ T : W(s) → W(s), ∀ v, T v = A v - Mz • v :=
    ⟨fun v ↦ A v - Mz • v, fun v ↦ rfl⟩
  have hTc : Continuous T := by
    rw [show T = fun v ↦ A v - Mz • v from funext hTv]
    exact (map_continuous A).sub (continuous_const_smul Mz)
  obtain ⟨hmC, ⟨Binf, hBinf⟩, hμ⟩ :=
    lineSob_mellin_multiplier (χ j.val.1) φ j.val.2.2.1 n hκ (fun w hw ↦ hK w (by
      rw [hn] at hw; push_cast at hw; exact hw))
  have hK0 : 0 ≤ K₀ := (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)).trans
    (hK 0 (by simp; positivity))
  have hY : 0 < 1 + |j.val.2.2.1| + κ := by positivity
  set Bγ : ℝ := 4 * (2 ^ (n * N) * K₀) ^ 2 / (1 + |j.val.2.2.1| + κ) ^ (2 * N) with hBγ
  have hBi' : ∀ i ≤ sobM s + 1, ∀ ξ, ‖iteratedDeriv i (fun ξ ↦ lineMellin (χ j.val.1) φ ξ -
      lineMellin (χ j.val.1) φ j.val.2.2.1) ξ‖ ^ 2 ≤ Binf ^ 2 := fun i hi ξ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hBinf i hi ξ) 2
  have hmC' : ContDiff ℝ (sobM s + 1) (fun ξ ↦ lineMellin (χ j.val.1) φ ξ -
      lineMellin (χ j.val.1) φ j.val.2.2.1) := by
    rw [hn] at hmC
    exact_mod_cast hmC
  have hTb := hloc3 hθ0 hθ1 hloc T hTc hmC' hμ hBi' (fun ψ v hψ hv ↦ by
    rw [hTv, hMz, hA]
    exact lineSob_output_profile hI hs hs2 φ (χ j.val.1) _ hψ hv)
  rw [← hS] at hTb
  have hproj : ‖(globalThetaSobolev F a hI hs).starProjection (A u)‖ ≤ ‖T u‖ := by
    rw [hTv]
    exact lineFour_starProjection_le _ (A u) (Mz • u)
      ((globalThetaSobolev F a hI hs)ᗮ.smul_mem Mz huN)
  have hTu' : ‖T u‖ ≤ Real.sqrt (4 * C₃ * S) * (2 ^ (n * N) * K₀) /
      (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖ := by
    have hR : 0 ≤ Real.sqrt (4 * C₃ * S) * (2 ^ (n * N) * K₀) / (1 + |j.val.2.2.1| + κ) ^ N *
        ‖u‖ := by positivity
    rw [← Real.sqrt_sq (norm_nonneg (T u)), ← Real.sqrt_sq hR]
    refine Real.sqrt_le_sqrt (hTb.trans (le_of_eq ?_))
    have hsq : (Real.sqrt (4 * C₃ * S) * (2 ^ (n * N) * K₀) / (1 + |j.val.2.2.1| + κ) ^ N *
        ‖u‖) ^ 2 = 4 * C₃ * S * (2 ^ (n * N) * K₀) ^ 2 / (1 + |j.val.2.2.1| + κ) ^ (2 * N) *
          ‖u‖ ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm N 2]
    rw [hsq, hBγ]
    ring
  have hfn : ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ ≤ Cf := by
    refine (lineSob_functional_norm_le a hα hI hs χ j (f j) (hf j)).trans ?_
    obtain ⟨-, hjk⟩ := lineSob_jetIndex_data χ j
    exact Finset.single_le_sum (f := fun k ↦ Real.sqrt ((lineTwoScalar F : ℝ) *
      ∫ τ : ℝ, τ ^ (2 * k) * ((1 + τ ^ 2) ^ (s / 2))⁻¹)) (fun k _ ↦ Real.sqrt_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_sobM_of_two_mul_add_one_lt hjk)))
  calc ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖(globalThetaSobolev F a hI hs).starProjection (A u)‖ ≤
        Cf * (Real.sqrt (4 * C₃ * S) * (2 ^ (n * N) * K₀) / (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖) :=
        mul_le_mul hfn (hproj.trans hTu') (norm_nonneg _) hCf0
    _ = _ := by ring

end Row

/-! ## B4: assembly at width zero and every order `s > 1` other than `2`, from localization -/

section AssemblyLocalized

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

variable (a : ℝ) (hα : (0 : ℝ) ≤ 0) {s : ℝ} (hs : 1 < s)

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev F a hI hs₀
local notation "Hₛ" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "Aφ(" φ ")" => hardySobolevTestAction (ideleClassTamagawaMeasure F)
  (continuousIdeleClassNorm F) (-0) 0 s hI hs₀ φ
local notation "Gₐ" => geometricProjection (F := F) a hα hs₀
local notation "order(" χ ", " a ", " z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
    (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros₀(" χ ", " a ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-0) 0 ∧ 0 < order(χ, a, z)}
local notation "jetCount₀(" χ ", " z ")" =>
  spectralStripMultiplicity 0 s (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jets₀(" χ ")" => SpectralStripJetIndex (F := F) χ a 0 s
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
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the backward direction of #7406 at width zero and every
order `s > 1` other than `2`, from the localization of the lifts). Let `χ` be a basepoint choice
trivial on the image of a norm section `τ`, and suppose the zeros on the line `Re = a` are
polynomially separated (`LinePolySep a χ`). If the lifts `S_a x_j` of all the basis vectors are
localized at their ordinates with one rate `θ ∈ (0, 1)` (`LineSobLocalized`), then the finite sums
of the blocks of the geometric kernel are bounded in trace norm, for every test. A zero keeps at
most `⌈(s - 1)/2⌉` jets; each row is at most `O((1 + |γ| + κ)^{-N} h^{-E})`, `E = ⌈s⌉`
(`lineSob_row_le`, `lineSob_lift_norm_sq_le`, `‖u‖² = O(h^{1-s}) = O(h^{-2E})`), the separation
makes `h⁻¹` polynomial in `1 + |γ| + κ`, and `lineFour_summable_of_decay` sums the rows.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineFrac_blocks_bddAbove_of_localized` at every order (chunk C7 of the scope note); the
localization hypothesis is proved in `lineSob_localized`. -/
theorem lineSob_blocks_bddAbove_of_localized (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : Function.RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (x : jets₀(χ) → Hₛ) (f : jets₀(χ) → StrongDual ℂ Hₛ)
    (hb : Bases₀(χ, x, f)) (hsep : LinePolySep a χ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hloc : ∀ j : jets₀(χ), LineSobLocalized s (χ j.val.1) (Sₐ(x j)) j.val.2.2.1 θ) :
    BddAbove (range fun K : Finset zeros₀(χ, a) ↦
      traceNorm (∑ z ∈ K, geometricBlock₀(φ, χ, x, f, z))) := by
  classical
  refine spectralStripGeometricKernel_bddAbove_of_rankOne_rows
    (fun z : zeros₀(χ, a) ↦ jetCount₀(χ, z))
    (fun z m ↦ (f jet₀(χ, z, m)).comp (Θ₀).mkQL) (fun z m ↦ Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))) ?_
  -- The constants.
  obtain ⟨κ, hκ0, hκpar, ⟨Cc, d, hcount⟩, hκdecay⟩ := exists_spectralLevel τ hτ φ
  obtain ⟨csep, hcsep, N₁, hN₁⟩ := hsep φ
  set E : ℕ := ⌈s⌉₊ with hE
  have hsE : s - 1 ≤ (E : ℝ) := by
    have := Nat.le_ceil s
    linarith
  set P : ℕ := ⌈(s - 1) / 2⌉₊ with hP
  obtain ⟨Cb, hCb0, hCb⟩ := lineSob_lift_norm_sq_le a hα hI hs₀ hs2 χ hχ x f hb
  obtain ⟨Cr, hCr0, hCr⟩ := lineSob_row_le (F := F) a hα hI hs₀ hs2 hθ0 hθ1 (d + 4 + E * N₁)
  obtain ⟨K₀, hK₀⟩ := hκdecay ((sobM s : ℝ) + 1) (d + 4 + E * N₁)
  have hK₀0 : 0 ≤ K₀ := (mul_nonneg (pow_nonneg (by linarith [hκ0 (χ 1), norm_nonneg (0 : ℂ)]) _)
    (norm_nonneg _)).trans (hK₀ (χ 1) (hχτ 1) 0 (by simp; positivity))
  obtain ⟨Bp, hBp⟩ : ∃ Bp : ℝ, Bp = 2 * (Fintype.card (InfinitePlace F) : ℝ) + 1 := ⟨_, rfl⟩
  have hBp1 : 1 ≤ Bp := by
    rw [hBp]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (InfinitePlace F))]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = csep / Bp ^ N₁ := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := hc₀ ▸ div_pos hcsep (pow_pos (by linarith) _)
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = Cr * K₀ * Real.sqrt Cb * (1 + 1 / c₀) ^ E := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hz0 (z : zeros₀(χ, a)) : z.val.2.1 = 0 := by
    have h := z.property.1
    rw [mem_Icc] at h
    linarith [h.1, h.2]
  have hcountP (z : zeros₀(χ, a)) : jetCount₀(χ, z) ≤ P := by
    rw [spectralStripMultiplicity_boundary (le_refl (0 : ℝ)) (Or.inr (hz0 z)),
      spectralBoundaryMultiplicity]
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
      have hr := hCr φ χ x f hb.2 jet₀(χ, z, m) (hloc jet₀(χ, z, m)) (hκ0 (χ z.val.1))
        (hK₀ (χ z.val.1) (hχτ z.val.1))
      rw [hG]
      refine hr.trans ?_
      change Cr * K₀ / (1 + |z.val.2.2| + κ (χ z.val.1)) ^ (d + 4 + E * N₁) *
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
        obtain ⟨hl0, -⟩ := lineSob_jetIndex_data χ l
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
          calc csep ≤ |l.val.2.2.1 - z.val.2.2| *
                (1 + |z.val.2.2| + heckeArchSize (χ z.val.1)) ^ N₁ := key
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
      have hinvh1 : 1 ≤ 1 / h := by rw [le_div_iff₀ hh0, one_mul]; exact hh1
      have hnorm : ‖Sₐ(x jet₀(χ, z, m))‖ ≤ Real.sqrt Cb * ((1 + 1 / c₀) * Y ^ N₁) ^ E := by
        have h2 : h ^ (E : ℝ) ≤ h ^ (s - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hsE
        have h4 : Cb / h ^ (s - 1) ≤ Cb * ((1 / h) ^ E) ^ 2 := by
          have h3 : Cb / h ^ (s - 1) ≤ Cb * (1 / h) ^ E := by
            rw [div_eq_mul_one_div, one_div_pow]
            refine mul_le_mul_of_nonneg_left ?_ hCb0
            refine one_div_le_one_div_of_le (by positivity) ?_
            rw [← Real.rpow_natCast]
            exact h2
          refine h3.trans (mul_le_mul_of_nonneg_left ?_ hCb0)
          have : 1 ≤ (1 / h) ^ E := one_le_pow₀ hinvh1
          nlinarith
        have h5 : Cb * ((1 / h) ^ E) ^ 2 ≤ Cb * (((1 + 1 / c₀) * Y ^ N₁) ^ E) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) hinvh E) 2) hCb0
        have h6 : ‖Sₐ(x jet₀(χ, z, m))‖ ^ 2 ≤
            (Real.sqrt Cb * ((1 + 1 / c₀) * Y ^ N₁) ^ E) ^ 2 := by
          refine hlift.trans (h4.trans (h5.trans (le_of_eq ?_)))
          rw [mul_pow (Real.sqrt Cb), Real.sq_sqrt hCb0]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h6
      have hYN : Y ^ (d + 4 + E * N₁) = Y ^ (d + 4) * (Y ^ N₁) ^ E := by
        rw [pow_add, ← pow_mul, mul_comm N₁ E]
      calc Cr * K₀ / Y ^ (d + 4 + E * N₁) * ‖Sₐ(x jet₀(χ, z, m))‖
          ≤ Cr * K₀ / Y ^ (d + 4 + E * N₁) * (Real.sqrt Cb * ((1 + 1 / c₀) * Y ^ N₁) ^ E) := by
            gcongr
        _ = Kc / Y ^ (d + 4) := by
            rw [hKc, hYN, mul_pow]
            field_simp
    · -- A type the test does not see: the Mellin transform vanishes.
      push Not at hseen
      have hr := hCr φ χ x f hb.2 jet₀(χ, z, m) (hloc jet₀(χ, z, m)) (hκ0 (χ z.val.1))
        (K₀ := 0) (fun w _ ↦ by
          change (1 + ‖w‖ + κ (χ z.val.1)) ^ (d + 4 + E * N₁) *
            ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖ ≤ 0
          rw [hseen w, norm_zero, mul_zero])
      rw [hG]
      refine hr.trans (le_of_eq ?_)
      simp
  -- The sum over the jets at a zero.
  refine lineFour_summable_of_decay a 0 φ χ hχ τ hτ hχτ κ hκ0 hκpar Cc d hcount _ (P * Kc)
    (by positivity) (fun z ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (fun z hz ↦ ?_)
    (fun z ↦ ?_)
  · refine le_antisymm (Finset.sum_nonpos fun m _ ↦ ?_)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have := hrow z m
    rwa [ite_eq_right (by push Not; exact hz)] at this
  · have hq0 : 0 ≤ Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4) :=
      div_nonneg hKc0 (pow_nonneg (by linarith [hκ0 (χ z.val.1), abs_nonneg z.val.2.2]) _)
    calc ∑ m : Fin (jetCount₀(χ, z)), ‖(f jet₀(χ, z, m)).comp (Θ₀).mkQL‖ *
          ‖Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))‖
        ≤ ∑ _m : Fin (jetCount₀(χ, z)), Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4) := by
          refine Finset.sum_le_sum fun m _ ↦ (hrow z m).trans ?_
          split_ifs
          · exact le_rfl
          · exact hq0
      _ = (jetCount₀(χ, z) : ℝ) * (Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (P : ℝ) * (Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcountP z) hq0
      _ = (P : ℝ) * Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4) := by ring

end AssemblyLocalized

/-! ## The target -/

section Blocks

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the backward direction of #7406 at width zero and every
order `s > 1` other than `2`, target (c) of the scope note). Write `s/2 = m + δ` with `m = ⌊s/2⌋`,
`0 ≤ δ < 1`. Polynomial separation of the zeros on the line (`LinePolySep`) proves the open
statement for every test and every Markushevich basis realizing the strip jets: the finite sums of
the blocks of the geometric kernel are bounded in trace norm. The proof is that of
`lineFrac_blocks_bddAbove_of_linePolySep` with `fracEnergy m δ`, jets of every order
`k < ⌈(s - 1)/2⌉` (the cut-offs keep them, since the retained orders at a zero form an initial
segment), the bump competitor `h^p (iu)^p/p! β(u)` for a jet of order `p` (energy
`O(h^{2p+1-s}) ≤ O(h^{1-s})`), and Leibniz's rule for `m + 1` derivatives
(`lineSob_lift_norm_sq_le`, `lineSob_localized`, `lineSob_row_le`,
`lineSob_blocks_bddAbove_of_localized`). It contains `lineFour_blocks_bddAbove_of_linePolySep`
(`s = 4`) and `lineFrac_blocks_bddAbove_of_linePolySep` (`2 < s ≤ 3`).
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The
hypotheses and the conclusion are those of `Isolated.spectralStripGeometricKernel_blocks_bddAbove`,
in the same notation, with `α = 0`, `s > 1` other than `2`, a norm section `τ` on whose image `χ` is
trivial, and `LinePolySep a χ` (`Sec4b_LineSeparation`) added. -/
theorem lineSob_blocks_bddAbove_of_linePolySep (ha : 0 < a) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs2 : 1 < (sobM s : ℝ) + 2 * sobD s)
    (hsep : LinePolySep a χ) :
    blocksBdd(φ, χ, x, f) := by
  -- The proof holds for every `a`; the hypothesis `0 < a` of the open statement is not used.
  have _ha : 0 < a := ha
  subst hline
  obtain ⟨θ, hθ0, hθ1, hloc⟩ := lineSob_localized a hα ((neg_nonpos.mpr hα).trans hα)
    (zero_le_one.trans hs.le) hs2 χ hχ x f hb
  exact lineSob_blocks_bddAbove_of_localized a hα hs hs2 φ χ hχ τ hτ hχτ x f hb hsep hθ0 hθ1 hloc

/- Consistency checks: at `s = 4` the conclusion `blocksBdd` of
`lineSob_blocks_bddAbove_of_linePolySep` is the conclusion of
`lineFour_blocks_bddAbove_of_linePolySep`, which proves it too, and at `2 < s ≤ 3` that of
`lineFrac_blocks_bddAbove_of_linePolySep`. -/

example (ha : 0 < a) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hfour : s = 4) (hsep : LinePolySep a χ) :
    blocksBdd(φ, χ, x, f) :=
  lineFour_blocks_bddAbove_of_linePolySep a hα hs ha φ χ hχ τ hτ hχτ x f hb hline hfour hsep

example (ha : 0 < a) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hfour : s = 4) (hsep : LinePolySep a χ) :
    blocksBdd(φ, χ, x, f) :=
  lineSob_blocks_bddAbove_of_linePolySep a hα hs ha φ χ hχ τ hτ hχτ x f hb hline
    (one_lt_sobM_add_two_mul_sobD (by rw [hfour]; norm_num)) hsep

example (ha : 0 < a) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs2 : 2 < s) (hs3 : s ≤ 3) (hsep : LinePolySep a χ) :
    lineFrac_blocks_bddAbove_of_linePolySep a hα hs ha φ χ hχ τ hτ hχτ x f hb hline hs2 hs3 hsep =
      lineSob_blocks_bddAbove_of_linePolySep a hα hs ha φ χ hχ τ hτ hχτ x f hb hline
        (one_lt_sobM_add_two_mul_sobD hs2) hsep :=
  rfl

end Blocks

end RiemannMasullo
