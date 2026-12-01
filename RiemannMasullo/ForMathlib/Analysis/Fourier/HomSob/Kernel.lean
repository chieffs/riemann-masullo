module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.Poly
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The Riesz double integral of a piecewise polynomial

For `0 < a < 1` the kernel `|x|^{a-1}` has the explicit antiderivatives
`hk a m x = |x|^{a-1} x^m / (a (a+1) ⋯ (a+m-1))` (`hasDerivAt_hk`). Integrating by parts
`K + 1` times in each variable (`integral_pwFun_smul_eq`) evaluates the double integral
`∫∫ u(x) u(y) |x - y|^{a-1}` of a piecewise polynomial `u` of degree `≤ K` as a double sum over
the endpoints (`integral_prod_pwFun_rpow`).

* `integrable_prod_mul_rpow`: for `u` bounded, measurable and zero outside `[-R, R]`, the
  function `(x, y) ↦ u x u y |x - y|^{a-1}` is integrable on `ℝ × ℝ`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set

namespace RiemannMasullo
namespace HomSob

/-! ## Rising factorials and the kernels `hk` -/

/-- The rising factorial `a (a + 1) ⋯ (a + m - 1)`. -/
def risingR (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => risingR a m * (a + m)

/-- `(a)_m > 0` for `a > 0`. -/
theorem risingR_pos {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < risingR a m := by
  induction m with
  | zero => simp [risingR]
  | succ m ih => simp only [risingR]; positivity

/-- `hk a m x = |x|^{a-1} x^m / (a)_m`, the `m`-fold antiderivative of `|x|^{a-1}`. -/
def hk (a : ℝ) (m : ℕ) (x : ℝ) : ℝ := |x| ^ (a - 1) * x ^ m / risingR a m

/-- `hk a 0 x = |x|^{a-1}`. -/
theorem hk_zero (a x : ℝ) : hk a 0 x = |x| ^ (a - 1) := by simp [hk, risingR]

/-- The derivative of `|x|^p` off the origin. -/
theorem hasDerivAt_abs_rpow {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |x| ^ p / x) x := by
  have h := (hasDerivAt_abs hx).rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hx))
  convert h using 1
  have hax : 0 < |x| := abs_pos.mpr hx
  rw [Real.rpow_sub_one hax.ne']
  rcases lt_or_gt_of_ne hx with h' | h'
  · rw [abs_of_neg h', sign_neg h']
    rw [abs_of_neg h'] at hax
    field_simp
    simp
  · rw [abs_of_pos h', sign_pos h']
    field_simp
    simp

/-- `hk a (m+1)` is an antiderivative of `hk a m` off the origin. -/
theorem hasDerivAt_hk {a : ℝ} (ha : 0 < a) (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (hk a (m + 1)) (hk a m x) x := by
  have h := ((hasDerivAt_abs_rpow (p := a - 1) hx).mul (hasDerivAt_pow (m + 1) x)).div_const
    (risingR a (m + 1))
  have hf : hk a (m + 1) = fun x ↦ |x| ^ (a - 1) * x ^ (m + 1) / risingR a (m + 1) := rfl
  rw [hf]
  convert h using 1
  have hR := (risingR_pos ha m).ne'
  have ham : a + m ≠ 0 := by positivity
  simp only [hk, risingR, Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp
  push_cast
  ring

/-- `y ↦ hk a (m+1) (x₀ - y)` has derivative `-hk a m (x₀ - y)` off `x₀`. -/
theorem hasDerivAt_hk_sub {a : ℝ} (ha : 0 < a) (m : ℕ) {x₀ y : ℝ} (hy : y ≠ x₀) :
    HasDerivAt (fun y ↦ hk a (m + 1) (x₀ - y)) (-hk a m (x₀ - y)) y := by
  have h := (hasDerivAt_hk ha m (sub_ne_zero.mpr (Ne.symm hy))).comp y
    ((hasDerivAt_id y).const_sub x₀)
  convert h using 1 <;> simp [Function.comp_def]

/-- `y ↦ hk a (m+1) (y - x₀)` has derivative `hk a m (y - x₀)` off `x₀`. -/
theorem hasDerivAt_hk_sub' {a : ℝ} (ha : 0 < a) (m : ℕ) {x₀ y : ℝ} (hy : y ≠ x₀) :
    HasDerivAt (fun y ↦ hk a (m + 1) (y - x₀)) (hk a m (y - x₀)) y := by
  have h := (hasDerivAt_hk ha m (sub_ne_zero.mpr hy)).comp y ((hasDerivAt_id y).sub_const x₀)
  convert h using 1 <;> simp [Function.comp_def]

/-- `|x|^{a-1} x` is continuous for `a > 0`. -/
theorem continuous_abs_rpow_mul_self {a : ℝ} (ha : 0 < a) :
    Continuous fun x : ℝ ↦ |x| ^ (a - 1) * x := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hn : ∀ y : ℝ, ‖|y| ^ (a - 1) * y‖ = |y| ^ a := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [Real.zero_rpow ha.ne']
      · rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs,
          ← Real.rpow_add_one (abs_ne_zero.mpr hy)]
        simp
    rw [ContinuousAt, show |(0 : ℝ)| ^ (a - 1) * 0 = 0 by simp]
    refine squeeze_zero_norm (fun y ↦ (hn y).le) ?_
    have hc : Continuous fun y : ℝ ↦ |y| ^ a := continuous_abs.rpow_const fun _ ↦ Or.inr ha.le
    simpa [Real.zero_rpow ha.ne'] using hc.tendsto 0
  · exact ((continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hx))).mul
      continuousAt_id)

/-- `hk a (m+1)` is continuous for `a > 0`. -/
theorem continuous_hk {a : ℝ} (ha : 0 < a) (m : ℕ) : Continuous (hk a (m + 1)) := by
  have : hk a (m + 1) = fun x ↦ (|x| ^ (a - 1) * x) * x ^ m / risingR a (m + 1) := by
    funext x; simp only [hk]; ring
  rw [this]
  exact ((continuous_abs_rpow_mul_self ha).mul (continuous_pow m)).div_const _

/-- `|x|^r` is interval integrable for `r > -1`. -/
theorem intervalIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) (α β : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume α β := by
  have hpos : ∀ L : ℝ, IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume 0 L := by
    intro L
    rcases le_total 0 L with hL | hL
    · refine (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := L)).congr fun x hx ↦ ?_
      rw [uIoc_of_le hL] at hx
      simp [abs_of_pos hx.1]
    · have h := IntervalIntegrable.comp_mul_left
        (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := -L)) (c := -1)
      simp only [div_neg, div_one, neg_neg, neg_mul, one_mul, neg_zero] at h
      refine h.congr fun x hx ↦ ?_
      rw [uIoc_of_ge hL] at hx
      simp [abs_of_nonpos hx.2]
  exact (hpos α).symm.trans (hpos β)

/-- `|x - y|^{a-1}` is interval integrable in `x` for `a > 0`. -/
theorem intervalIntegrable_hk_zero {a : ℝ} (ha : 0 < a) (y α β : ℝ) :
    IntervalIntegrable (fun x ↦ hk a 0 (x - y)) volume α β := by
  simp_rw [hk_zero]
  have h := (intervalIntegrable_abs_rpow (r := a - 1) (by linarith) (α - y) (β - y)).comp_sub_right y
  simpa only [sub_add_cancel] using h

/-! ## Integrals of lists of functions -/

/-- Negation of a list sum. -/
theorem neg_list_sum {ι M : Type*} [AddCommGroup M] (l : List ι) (f : ι → M) :
    -(l.map f).sum = (l.map fun i ↦ -f i).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, neg_add, ih]

/-- A finite list sum of integrable functions is integrable. -/
theorem integrable_list_sum {ι : Type*} (l : List ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ l, Integrable (f i)) : Integrable fun x ↦ (l.map fun i ↦ f i x).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf i (by simp)).add (ih fun k hk ↦ hf k (by simp [hk]))

/-- The integral of a finite list sum of integrable functions. -/
theorem integral_list_sum {ι : Type*} (l : List ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ l, Integrable (f i)) :
    ∫ x, (l.map fun i ↦ f i x).sum = (l.map fun i ↦ ∫ x, f i x).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hl := integrable_list_sum l f fun k hk ↦ hf k (by simp [hk])
    rw [integral_add (hf i (by simp)) hl, ih fun k hk ↦ hf k (by simp [hk])]

/-! ## The two integrations by parts -/

variable {K : ℕ} {ps : List Piece}

/-- First integration by parts, in `x`:
`∫ u(x) |x - y|^{a-1} dx = -Σ_e Σ_j (-1)^j w_e^j hk a (j+1) (x_e - y)`. -/
theorem integral_pwFun_mul_hk_zero (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) {a : ℝ}
    (ha : 0 < a) (y : ℝ) :
    ∫ x, pwFun ps x * hk a 0 (x - y) = -((endpoints ps).map fun e ↦
      ∑ j ∈ Finset.range (K + 1), ((-1 : ℝ) ^ j * (epW e j : ℝ)) * hk a (j + 1) (e.1 - y)).sum := by
  have h := integral_pwFun_smul_eq K ps hps (fun m x ↦ hk a (K + 1 - m) (x - y)) {y}
    (countable_singleton y)
    (fun m hm ↦ by
      rw [show K + 1 - m = (K - m) + 1 by omega]
      exact (continuous_hk ha _).comp (continuous_id.sub continuous_const))
    (fun m hm x hx ↦ by
      rw [show K + 1 - m = (K - m) + 1 by omega, show K + 1 - (m + 1) = K - m by omega]
      exact hasDerivAt_hk_sub' ha (K - m) hx)
    (fun α β ↦ by simpa using intervalIntegrable_hk_zero ha y α β)
  simp only [smul_eq_mul, Nat.sub_self] at h
  rw [h]
  congr 2
  refine List.map_congr_left fun e _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show K + 1 - (K - j) = j + 1 by omega]

/-- Second integration by parts, in `y`:
`∫ u(y) hk a (i+1) (x₀ - y) dy = Σ_e Σ_j w_e^j hk a (i+j+2) (x₀ - x_e)`. -/
theorem integral_pwFun_mul_hk (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) {a : ℝ}
    (ha : 0 < a) (i : ℕ) (x₀ : ℝ) :
    ∫ y, pwFun ps y * hk a (i + 1) (x₀ - y) = ((endpoints ps).map fun e ↦
      ∑ j ∈ Finset.range (K + 1), (epW e j : ℝ) * hk a (i + j + 2) (x₀ - e.1)).sum := by
  have h := integral_pwFun_smul_eq K ps hps
    (fun m y ↦ (-1 : ℝ) ^ (K + 1 - m) * hk a (i + 1 + (K + 1 - m)) (x₀ - y)) {x₀}
    (countable_singleton x₀)
    (fun m hm ↦ by
      rw [show i + 1 + (K + 1 - m) = (i + (K + 1 - m)) + 1 by omega]
      exact continuous_const.mul ((continuous_hk ha _).comp (continuous_const.sub continuous_id)))
    (fun m hm y hy ↦ by
      rw [show i + 1 + (K + 1 - m) = (i + 1 + (K + 1 - (m + 1))) + 1 by omega,
        show K + 1 - m = (K + 1 - (m + 1)) + 1 by omega]
      have := (hasDerivAt_hk_sub ha (i + 1 + (K + 1 - (m + 1))) (x₀ := x₀) hy).const_mul
        ((-1 : ℝ) ^ (K + 1 - (m + 1) + 1))
      convert this using 1
      rw [pow_succ]
      ring)
    (fun α β ↦ by
      simp only [Nat.sub_self, pow_zero, one_mul, add_zero]
      exact ((continuous_hk ha i).comp (continuous_const.sub continuous_id)).intervalIntegrable
        _ _)
  simp only [smul_eq_mul, Nat.sub_self, pow_zero, one_mul, add_zero] at h
  rw [h, neg_list_sum]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show K + 1 - (K - j) = j + 1 by omega, show i + 1 + (j + 1) = i + j + 2 by omega, pow_succ]
  have : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((epW e j : ℝ) * hk a (i + j + 2) (x₀ - e.1)) * this

/-! ## Basic properties of `pwFun` -/

/-- The function of a piece is the indicator of `[a, b)` times its polynomial. -/
theorem toFun_eq_indicator (P : Piece) :
    P.toFun = (Ico (P.a : ℝ) P.b).indicator (rEval P.c) := by
  funext t
  have h := toFun_smul_eq_indicator P (fun _ ↦ (1 : ℝ)) t
  simpa using h

/-- `pwFun ps` is measurable. -/
theorem measurable_pwFun (ps : List Piece) : Measurable (pwFun ps) := by
  induction ps with
  | nil =>
    have : pwFun [] = fun _ ↦ 0 := funext pwFun_nil
    rw [this]
    exact measurable_const
  | cons P ps ih =>
    have : pwFun (P :: ps) = fun t ↦ P.toFun t + pwFun ps t := funext (pwFun_cons P ps)
    rw [this, toFun_eq_indicator]
    exact ((continuous_rEval P.c).measurable.indicator measurableSet_Ico).add ih

/-- `pwFun ps` is bounded. -/
theorem exists_bound_pwFun (ps : List Piece) : ∃ B, ∀ t, |pwFun ps t| ≤ B := by
  induction ps with
  | nil => exact ⟨0, by simp⟩
  | cons P ps ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (P.a : ℝ)) (b := P.b)).exists_bound_of_continuousOn
      (continuous_rEval P.c).continuousOn
    refine ⟨|C| + B, fun t ↦ ?_⟩
    rw [pwFun_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hB t))
    by_cases h : (P.a : ℝ) ≤ t ∧ t < (P.b : ℝ)
    · simp only [Piece.toFun, h, and_self, ite_true]
      exact (hC t ⟨h.1, h.2.le⟩).trans (le_abs_self C)
    · simp [Piece.toFun, h]

/-- `pwFun ps` vanishes outside a bounded interval. -/
theorem exists_support_pwFun (ps : List Piece) : ∃ R, ∀ t, R < |t| → pwFun ps t = 0 := by
  induction ps with
  | nil => exact ⟨0, by simp⟩
  | cons P ps ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨max R (|(P.a : ℝ)| + |(P.b : ℝ)|), fun t ht ↦ ?_⟩
    rw [pwFun_cons, hR t (lt_of_le_of_lt (le_max_left _ _) ht), add_zero]
    have h : ¬ ((P.a : ℝ) ≤ t ∧ t < (P.b : ℝ)) := by
      rintro ⟨h1, h2⟩
      have := lt_of_le_of_lt (le_max_right _ _) ht
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at this
        linarith [le_abs_self (P.b : ℝ), abs_nonneg (P.a : ℝ)]
      · rw [abs_of_nonpos h0] at this
        linarith [neg_abs_le (P.a : ℝ), abs_nonneg (P.b : ℝ)]
    simp [Piece.toFun, h]

/-! ## Integrability of the Riesz double integrand -/

/-- For `u` measurable, bounded and zero outside `[-R, R]`, and `a > 0`, the function
`(x, y) ↦ u x u y |x - y|^{a-1}` is integrable on `ℝ × ℝ`. -/
theorem integrable_prod_mul_rpow {u : ℝ → ℝ} (hu : Measurable u) {B R : ℝ} (hR0 : 0 ≤ R)
    (hB : ∀ x, |u x| ≤ B) (hR : ∀ x, R < |x| → u x = 0) {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ × ℝ ↦ u p.1 * u p.2 * |p.1 - p.2| ^ (a - 1)) (volume.prod volume) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set k : ℝ → ℝ := (Icc (-(2 * R)) (2 * R)).indicator fun t ↦ |t| ^ (a - 1) with hk'
  set ι : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ 1 with hι
  have hkint : Integrable k := by
    rw [hk', integrable_indicator_iff measurableSet_Icc]
    have := intervalIntegrable_abs_rpow (r := a - 1) (by linarith) (-(2 * R)) (2 * R)
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at this
  have hιint : Integrable ι := by
    rw [hι, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp) (by simp)
  have hkm : Measurable k :=
    (measurable_norm.pow_const (a - 1)).indicator measurableSet_Icc
  have hιm : Measurable ι := measurable_const.indicator measurableSet_Icc
  have hk0 : ∀ t, 0 ≤ k t := fun t ↦ indicator_nonneg (fun t _ ↦ Real.rpow_nonneg
    (abs_nonneg t) _) t
  have hι0 : ∀ t, 0 ≤ ι t := fun t ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t
  set g : ℝ × ℝ → ℝ := fun p ↦ B ^ 2 * ι p.2 * k (p.1 - p.2) with hg
  have hgm : Measurable g :=
    (measurable_const.mul (hιm.comp measurable_snd)).mul
      (hkm.comp (measurable_fst.sub measurable_snd))
  have hgint : Integrable g (volume.prod volume) := by
    rw [integrable_prod_iff' hgm.aestronglyMeasurable]
    constructor
    · exact ae_of_all _ fun y ↦ (hkint.comp_sub_right y).const_mul (B ^ 2 * ι y)
    · have : (fun y ↦ ∫ x, ‖g (x, y)‖) = fun y ↦ (B ^ 2 * ∫ t, k t) * ι y := by
        funext y
        simp only [hg]
        simp_rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg B) (hι0 y)) (hk0 _))]
        rw [integral_const_mul, integral_sub_right_eq_self (fun t ↦ k t) y]
        ring
      rw [this]
      exact hιint.const_mul _
  refine hgint.mono' ((((hu.comp measurable_fst).mul (hu.comp measurable_snd)).mul
    ((measurable_fst.sub measurable_snd).norm.pow_const (a - 1))).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  simp only [hg]
  have hg0 : 0 ≤ B ^ 2 * ι p.2 * k (p.1 - p.2) :=
    mul_nonneg (mul_nonneg (sq_nonneg B) (hι0 _)) (hk0 _)
  by_cases h1 : |p.1| ≤ R
  · by_cases h2 : |p.2| ≤ R
    · have hι1 : ι p.2 = 1 := by
        rw [hι, indicator_of_mem (abs_le.mp h2)]
      have hk1 : k (p.1 - p.2) = |p.1 - p.2| ^ (a - 1) := by
        rw [hk', indicator_of_mem]
        rw [mem_Icc, ← abs_le]
        calc |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub _ _
          _ ≤ 2 * R := by linarith
      rw [hι1, hk1, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_one, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0)
        (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [hR p.2 (not_le.mp h2)]
      simpa using hg0
  · rw [hR p.1 (not_le.mp h1)]
    simpa using hg0

/-- `pwFun` satisfies the hypotheses of `integrable_prod_mul_rpow`. -/
theorem exists_bound_support_pwFun (ps : List Piece) :
    ∃ B R, 0 ≤ R ∧ (∀ t, |pwFun ps t| ≤ B) ∧ ∀ t, R < |t| → pwFun ps t = 0 := by
  obtain ⟨B, hB⟩ := exists_bound_pwFun ps
  obtain ⟨R, hR⟩ := exists_support_pwFun ps
  exact ⟨B, max R 0, le_max_right _ _, hB, fun t ht ↦ hR t (lt_of_le_of_lt (le_max_left _ _) ht)⟩

/-- Step 3: the Riesz double integral of a piecewise polynomial of degree `≤ K`, for `a > 0`:
`∫∫ u(x) u(y) |x - y|^{a-1} = -Σ_{e,j} (-1)^j w_e^j Σ_{e',j'} w_{e'}^{j'} hk a (j+j'+2) (x_e - x_{e'})`. -/
theorem integral_prod_pwFun_rpow (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) {a : ℝ}
    (ha : 0 < a) :
    ∫ p : ℝ × ℝ, pwFun ps p.1 * pwFun ps p.2 * |p.1 - p.2| ^ (a - 1) ∂(volume.prod volume) =
      -((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1), ((-1 : ℝ) ^ j * (epW e j : ℝ)) *
        ((endpoints ps).map fun e' ↦ ∑ j' ∈ Finset.range (K + 1),
          (epW e' j' : ℝ) * hk a (j + j' + 2) (e.1 - e'.1)).sum).sum := by
  obtain ⟨B, R, hR0, hB, hR⟩ := exists_bound_support_pwFun ps
  have hps' : ∀ P ∈ ps, P.a ≤ P.b := fun P hP ↦ (hps P hP).1.le
  rw [integral_prod _ (integrable_prod_mul_rpow (measurable_pwFun ps) hR0 hB hR ha)]
  have hinner : ∀ x : ℝ, ∫ y, pwFun ps x * pwFun ps y * |x - y| ^ (a - 1) =
      pwFun ps x * -((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1),
        ((-1 : ℝ) ^ j * (epW e j : ℝ)) * hk a (j + 1) (e.1 - x)).sum := by
    intro x
    rw [← integral_pwFun_mul_hk_zero hps ha x, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hk_zero, abs_sub_comm x y]
    ring
  simp_rw [hinner, mul_neg, integral_neg]
  congr 1
  have hint : ∀ (e : ℚ × ℚ × List ℚ) (j : ℕ), Integrable fun x ↦
      pwFun ps x * hk a (j + 1) ((e.1 : ℝ) - x) := fun e j ↦ by
    have := integrable_pwFun_smul ps hps' (f := fun x ↦ hk a (j + 1) ((e.1 : ℝ) - x))
      (fun P _ ↦ ((continuous_hk ha j).comp (continuous_const.sub continuous_id)).intervalIntegrable
        _ _)
    simpa only [smul_eq_mul] using this
  have hsum : ∀ x : ℝ, pwFun ps x * ((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1),
      ((-1 : ℝ) ^ j * (epW e j : ℝ)) * hk a (j + 1) (e.1 - x)).sum =
      ((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1),
        ((-1 : ℝ) ^ j * (epW e j : ℝ)) * (pwFun ps x * hk a (j + 1) (e.1 - x))).sum := by
    intro x
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hsum]
  rw [integral_list_sum _ _ fun e _ ↦ integrable_finsetSum _ fun j _ ↦ (hint e j).const_mul _]
  refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
  rw [integral_finsetSum _ fun j _ ↦ (hint e j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_pwFun_mul_hk hps ha j]

end HomSob
end RiemannMasullo
