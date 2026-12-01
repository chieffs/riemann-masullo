module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.Fourier
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# Analytic continuation of the closed form

* `epSumR`, `epSumC`: the bilinear double sums over the endpoints with a kernel `κ j j' d`.
* `homSobForm_eq_base`: for `-1/2 < z < 0`, the Riesz identity (`riesz_identity`) and the
  double integration by parts (`integral_prod_pwFun_rpow`) give
  `2 (-1)^{K+1} cos(πz) homSobForm u z = Σ w w' (-1)^{K-j} Γ(b-n)⁻¹ |d|^{b-1-n} sgn(d)^n`,
  `b = 2K + 2 - 2z`, `n = 2K - j - j'`.
* `eq_of_continuation`: the identity theorem on a vertical strip.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace RiemannMasullo
namespace HomSob

variable {K : ℕ} {ps : List Piece}

/-! ## Double sums over the endpoints -/

/-- The real double sum `Σ_{e,j} Σ_{e',j'} w_e^j w_{e'}^{j'} κ j j' (x_e - x_{e'})`. -/
def epSumR (ps : List Piece) (K : ℕ) (κ : ℕ → ℕ → ℝ → ℝ) : ℝ :=
  ((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1), ((endpoints ps).map fun e' ↦
    ∑ j' ∈ Finset.range (K + 1),
      (epW e j : ℝ) * (epW e' j' : ℝ) * κ j j' ((e.1 : ℝ) - e'.1)).sum).sum

/-- The complex double sum `Σ_{e,j} Σ_{e',j'} w_e^j w_{e'}^{j'} κ j j' (x_e - x_{e'})`. -/
def epSumC (ps : List Piece) (K : ℕ) (κ : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1), ((endpoints ps).map fun e' ↦
    ∑ j' ∈ Finset.range (K + 1),
      ((epW e j : ℝ) : ℂ) * ((epW e' j' : ℝ) : ℂ) * κ j j' ((e.1 : ℝ) - e'.1)).sum).sum

/-- `epSumR` depends only on the values of the kernel at `j, j' ≤ K`. -/
theorem epSumR_congr {κ₁ κ₂ : ℕ → ℕ → ℝ → ℝ}
    (h : ∀ j ≤ K, ∀ j' ≤ K, ∀ d, κ₁ j j' d = κ₂ j j' d) :
    epSumR ps K κ₁ = epSumR ps K κ₂ := by
  unfold epSumR
  congr 1
  refine List.map_congr_left fun e _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  congr 1
  refine List.map_congr_left fun e' _ ↦ Finset.sum_congr rfl fun j' hj' ↦ ?_
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) j'
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))]

private theorem list_sum_mul_left {ι : Type*} {R : Type*} [Semiring R] (l : List ι)
    (f : ι → R) (c : R) : c * (l.map f).sum = (l.map fun i ↦ c * f i).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [mul_add, ih]

/-- Scalars pass into `epSumR`. -/
theorem mul_epSumR (c : ℝ) (κ : ℕ → ℕ → ℝ → ℝ) :
    c * epSumR ps K κ = epSumR ps K fun j j' d ↦ c * κ j j' d := by
  unfold epSumR
  rw [list_sum_mul_left]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [list_sum_mul_left]
  congr 1
  refine List.map_congr_left fun e' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ by ring

/-- The cast of `epSumR` is `epSumC`. -/
theorem ofReal_epSumR (κ : ℕ → ℕ → ℝ → ℝ) :
    ((epSumR ps K κ : ℝ) : ℂ) = epSumC ps K fun j j' d ↦ (κ j j' d : ℂ) := by
  unfold epSumR epSumC
  rw [show ((((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1), ((endpoints ps).map
    fun e' ↦ ∑ j' ∈ Finset.range (K + 1), (epW e j : ℝ) * (epW e' j' : ℝ) *
      κ j j' ((e.1 : ℝ) - e'.1)).sum).sum : ℝ) : ℂ) = Complex.ofRealHom _ from rfl,
    map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((((endpoints ps).map fun e' ↦ ∑ j' ∈ Finset.range (K + 1), (epW e j : ℝ) *
    (epW e' j' : ℝ) * κ j j' ((e.1 : ℝ) - e'.1)).sum : ℝ) : ℂ) = Complex.ofRealHom _ from rfl,
    map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e' _ ↦ ?_
  simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
    Complex.ofReal_mul]

/-- The double integral of `integral_prod_pwFun_rpow` as an `epSumR`. -/
theorem neg_sum_eq_epSumR (κ : ℕ → ℕ → ℝ → ℝ) :
    -((endpoints ps).map fun e ↦ ∑ j ∈ Finset.range (K + 1), ((-1 : ℝ) ^ j * (epW e j : ℝ)) *
        ((endpoints ps).map fun e' ↦ ∑ j' ∈ Finset.range (K + 1),
          (epW e' j' : ℝ) * κ j j' ((e.1 : ℝ) - e'.1)).sum).sum =
      epSumR ps K fun j j' d ↦ -(-1 : ℝ) ^ j * κ j j' d := by
  unfold epSumR
  rw [neg_list_sum]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_mul, list_sum_mul_left]
  congr 1
  refine List.map_congr_left fun e' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ by ring

/-! ## The kernels of the closed form -/

/-- The sign `±1` of a real number (with `+1` only for positive numbers). -/
def sgnR (d : ℝ) : ℝ := if 0 < d then 1 else -1

/-- `|d| sgn(d) = d`. -/
theorem abs_mul_sgnR (d : ℝ) : |d| * sgnR d = d := by
  unfold sgnR
  split_ifs with h
  · rw [abs_of_pos h, mul_one]
  · rw [abs_of_nonpos (not_lt.mp h)]; ring

/-- `sgn(d)² = 1`. -/
theorem sgnR_sq (d : ℝ) : sgnR d ^ 2 = 1 := by
  unfold sgnR; split_ifs <;> norm_num

/-- `Γ(a + m) = Γ(a) (a)_m` for `a > 0`. -/
theorem Gamma_add_nat_eq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + m) = Real.Gamma a * risingR a m := by
  induction m with
  | zero => simp [risingR]
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, risingR]
    ring

/-- The real kernel `Γ(b-n)⁻¹ |d|^{b-1-n} sgn(d)^n`, `b = 2K + 2 - 2z`, zero at `d = 0`. -/
def tR (K : ℕ) (z : ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  if d = 0 then 0 else
    (Real.Gamma (2 * K + 2 - 2 * z - n))⁻¹ * |d| ^ (2 * K + 1 - 2 * z - n) * sgnR d ^ n

/-- The complex kernel `Γ(b-n)⁻¹ |d|^{b-1-n} sgn(d)^n`, `b = 2K + 2 - 2w`, zero at `d = 0`. -/
def tC (K : ℕ) (w : ℂ) (n : ℕ) (d : ℝ) : ℂ :=
  if d = 0 then 0 else
    (Complex.Gamma (2 * K + 2 - 2 * w - n))⁻¹ * ((|d| : ℝ) : ℂ) ^ (2 * K + 1 - 2 * w - n) *
      ((sgnR d : ℝ) : ℂ) ^ n

/-- At a real order, the complex kernel `tC` is the cast of the real kernel `tR`. -/
theorem ofReal_tR (z : ℝ) (n : ℕ) (d : ℝ) : ((tR K z n d : ℝ) : ℂ) = tC K (z : ℂ) n d := by
  unfold tR tC
  split_ifs with h
  · simp
  · rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, ← Complex.Gamma_ofReal,
      Complex.ofReal_cpow (abs_nonneg d), Complex.ofReal_pow]
    push_cast
    ring_nf

/-- The complex kernel `tC` is entire in the order. -/
theorem differentiable_tC (n : ℕ) (d : ℝ) : Differentiable ℂ fun w ↦ tC K w n d := by
  unfold tC
  split_ifs with h
  · exact differentiable_const 0
  · have hd : ((|d| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr h
    intro w
    refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) (differentiableAt_const _)
    · exact (Complex.differentiable_one_div_Gamma.comp (by fun_prop :
        Differentiable ℂ fun w : ℂ ↦ (2 * K + 2 - 2 * w - n : ℂ))) w
    · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hd)

/-- The kernel identity behind the base case: for `0 < a < 1`, `z = -a/2`, `j, j' ≤ K`,
`2 (-1)^{K+1} cos(πz) c(a) (-(-1)^j hk a (j+j'+2) d) = (-1)^{K-j} tR K z (2K-j-j') d`. -/
theorem base_kernel_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {j j' : ℕ} (hj : j ≤ K)
    (hj' : j' ≤ K) (d : ℝ) :
    2 * (-1 : ℝ) ^ (K + 1) * Real.cos (Real.pi * (-a / 2)) *
        (cb a * (-(-1 : ℝ) ^ j * hk a (j + j' + 2) d)) =
      (-1 : ℝ) ^ (K - j) * tR K (-a / 2) (2 * K - j - j') d := by
  have hcos : 0 < Real.cos (Real.pi * a / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have hΓ := Real.Gamma_pos_of_pos ha0
  have hρ := risingR_pos ha0 (j + j' + 2)
  have hsgn : (-1 : ℝ) ^ (K + 1) * (-(-1 : ℝ) ^ j) = (-1 : ℝ) ^ (K - j) := by
    have h1 : (-1 : ℝ) ^ (K + 1) * (-(-1 : ℝ) ^ j) = (-1 : ℝ) ^ (K - j) * ((-1) ^ j) ^ 2 := by
      rw [← pow_mul, show K + 1 = (K - j) + j + 1 by omega]
      ring_nf
    rw [h1, ← pow_mul, show j * 2 = 2 * j by ring, pow_mul]
    norm_num
  unfold tR
  split_ifs with hd
  · subst hd
    simp [hk, Real.zero_rpow (by linarith : a - 1 ≠ 0)]
  · have hn : ((2 * K - j - j' : ℕ) : ℝ) = 2 * K - j - j' := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hn]
    have hb : (2 * K + 2 - 2 * (-a / 2) - (2 * K - j - j') : ℝ) = a + ((j + j' + 2 : ℕ) : ℝ) := by
      push_cast; ring
    have he : (2 * K + 1 - 2 * (-a / 2) - (2 * K - j - j') : ℝ) =
        (a - 1) + ((j + j' + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hb, he, Gamma_add_nat_eq ha0, Real.rpow_add_natCast (abs_ne_zero.mpr hd)]
    -- `d^m = |d|^m sgn(d)^m` and `sgn(d)^m = sgn(d)^n`
    have hdm : d ^ (j + j' + 2) = |d| ^ (j + j' + 2) * sgnR d ^ (2 * K - j - j') := by
      conv_lhs => rw [← abs_mul_sgnR d, mul_pow]
      congr 1
      have hs : sgnR d ^ (j + j' + 2) * sgnR d ^ (2 * K - j - j') = 1 := by
        rw [← pow_add, show j + j' + 2 + (2 * K - j - j') = 2 * (K + 1) by omega, pow_mul,
          sgnR_sq, one_pow]
      have hs2 : sgnR d ^ (2 * K - j - j') * sgnR d ^ (2 * K - j - j') = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, sgnR_sq, one_pow]
      linear_combination (-(sgnR d ^ (j + j' + 2))) * hs2 + (sgnR d ^ (2 * K - j - j')) * hs
    rw [hk, hdm, cb, show Real.pi * (-a / 2) = -(Real.pi * a / 2) by ring, Real.cos_neg]
    rw [← hsgn]
    field_simp

/-! ## The base case `-1/2 < z < 0` -/

/-- The base case: for `-1/2 < z < 0` the integral converges and
`2 (-1)^{K+1} cos(πz) homSobForm u z = Σ w w' (-1)^{K-j} tR K z (2K-j-j') (x - x')`. -/
theorem homSobForm_base (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) {z : ℝ}
    (hz0 : -1 / 2 < z) (hz1 : z < 0) :
    Integrable (fun τ : ℝ ↦ |τ| ^ (2 * z) * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2) ∧
      2 * (-1 : ℝ) ^ (K + 1) * Real.cos (Real.pi * z) * homSobForm (pwFunC ps) z =
        epSumR ps K fun j j' d ↦ (-1 : ℝ) ^ (K - j) * tR K z (2 * K - j - j') d := by
  obtain ⟨B, R, hR0, hB, hR⟩ := exists_bound_support_pwFun ps
  set a := -2 * z with ha
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hza : z = -a / 2 := by rw [ha]; ring
  have h2z : 2 * z = -a := by rw [ha]; ring
  obtain ⟨hint, heq⟩ := riesz_identity (measurable_pwFun ps) hR0 hB hR ha0 ha1
  have hU : angularInvFourier (fun t ↦ (pwFun ps t : ℂ)) = angularInvFourier (pwFunC ps) := rfl
  rw [hU] at hint heq
  rw [h2z]
  refine ⟨hint, ?_⟩
  rw [homSobForm, h2z, heq, integral_prod_pwFun_rpow hps ha0, neg_sum_eq_epSumR, mul_epSumR,
    mul_epSumR, hza]
  refine epSumR_congr fun j hj j' hj' d ↦ ?_
  rw [← base_kernel_eq ha0 ha1 hj hj' d]

/-! ## The Mellin form of the left side -/

/-- The even part `g(t) = |U t|² + |U (-t)|²` of the squared transform. -/
def gR (ps : List Piece) (t : ℝ) : ℝ :=
  ‖angularInvFourier (pwFunC ps) t‖ ^ 2 + ‖angularInvFourier (pwFunC ps) (-t)‖ ^ 2

/-- `|U τ| = (2π)⁻¹ |û(τ)|`. -/
theorem norm_angularInvFourier_pwFunC (τ : ℝ) :
    ‖angularInvFourier (pwFunC ps) τ‖ = (2 * Real.pi)⁻¹ * ‖hatU ps τ‖ := by
  rw [angularInvFourier_pwFunC, norm_mul, norm_inv,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The angular transform of a piecewise polynomial is continuous. -/
theorem continuous_angularInvFourier_pwFunC : Continuous (angularInvFourier (pwFunC ps)) := by
  obtain ⟨B, R, hR0, hB, hR⟩ := exists_bound_support_pwFun ps
  have hu1 : Integrable (pwFun ps) := integrable_of_bound_support (measurable_pwFun ps) hB hR
  exact continuous_const.mul (continuous_integral_mul_cexp_neg hu1.ofReal)

/-- `gR` is continuous. -/
theorem continuous_gR : Continuous (gR ps) := by
  have h := continuous_angularInvFourier_pwFunC (ps := ps)
  unfold gR
  fun_prop

/-- `gR` is nonnegative. -/
theorem gR_nonneg (t : ℝ) : 0 ≤ gR ps t := by
  unfold gR; positivity

/-- `g = O(t^{-(2ν+2)})` at infinity if every nonzero jump has order `≥ ν`. -/
theorem gR_isBigO_atTop (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) (ν : ℕ)
    (hν : ∀ x : ℚ, ∀ j, jumpAt ps x j ≠ 0 → ν ≤ j) :
    gR ps =O[atTop] fun t : ℝ ↦ t ^ (-(2 * ν + 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := norm_hatU_le_atTop hps ν hν
  refine IsBigO.of_bound (2 * ((2 * Real.pi)⁻¹ * C) ^ 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hb : ∀ τ : ℝ, |τ| = t → ‖angularInvFourier (pwFunC ps) τ‖ ^ 2 ≤
      ((2 * Real.pi)⁻¹ * C) ^ 2 * t ^ (-(2 * ν + 2 : ℝ)) := by
    intro τ hτ
    rw [norm_angularInvFourier_pwFunC]
    have h1 := hC τ (by rw [hτ]; exact ht)
    rw [hτ] at h1
    have h2 : (t ^ (ν + 1))⁻¹ ^ 2 = t ^ (-(2 * ν + 2 : ℝ)) := by
      rw [← inv_pow, ← pow_mul, ← Real.rpow_natCast, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
      congr 1
      push_cast; ring
    rw [← h2, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [Real.norm_of_nonneg (gR_nonneg t), Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  unfold gR
  have := hb t (abs_of_pos ht0)
  have := hb (-t) (by rw [abs_neg, abs_of_pos ht0])
  linarith

/-- `g = O(t^{2r})` at `0` if the moments of order `< r` vanish. -/
theorem gR_isBigO_nhds (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) (r : ℕ)
    (hmom : ∀ k < r, momentQ ps k = 0) :
    gR ps =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-(2 * r) : ℝ)) := by
  obtain ⟨C, δ, hδ, hC⟩ := norm_hatU_le_nhds hps r hmom
  refine IsBigO.of_bound (2 * ((2 * Real.pi)⁻¹ * C) ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have ht0 : 0 < t := ht.1
  have hb : ∀ τ : ℝ, |τ| = t → ‖angularInvFourier (pwFunC ps) τ‖ ^ 2 ≤
      ((2 * Real.pi)⁻¹ * C) ^ 2 * t ^ (-(-(2 * r) : ℝ)) := by
    intro τ hτ
    rw [norm_angularInvFourier_pwFunC]
    have h1 := hC τ (by rw [hτ]; exact ht.2.le)
    rw [hτ] at h1
    have h2 : (t ^ r) ^ 2 = t ^ (-(-(2 * r) : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast, neg_neg]
      congr 1
      push_cast; ring
    rw [← h2, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [Real.norm_of_nonneg (gR_nonneg t), Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  unfold gR
  have := hb t (abs_of_pos ht0)
  have := hb (-t) (by rw [abs_neg, abs_of_pos ht0])
  linarith

/-- The integral over the line of `|τ|^σ |U τ|²` from the half-line integral of `t^σ g(t)`. -/
theorem integral_abs_rpow_eq_gR {σ : ℝ}
    (hint : IntegrableOn (fun t ↦ t ^ σ * gR ps t) (Ioi 0)) :
    Integrable (fun τ : ℝ ↦ |τ| ^ σ * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2) ∧
      ∫ τ, |τ| ^ σ * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2 =
        ∫ t in Ioi 0, t ^ σ * gR ps t := by
  set h : ℝ → ℝ := fun τ ↦ ‖angularInvFourier (pwFunC ps) τ‖ ^ 2 with hh
  set φ : ℝ → ℝ := fun τ ↦ |τ| ^ σ * h τ with hφ
  have hhc : Continuous h := (continuous_angularInvFourier_pwFunC).norm.pow 2
  have hφm : Measurable φ := (measurable_norm.pow_const σ).mul hhc.measurable
  have hφ0 : ∀ τ, 0 ≤ φ τ := fun τ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (sq_nonneg _)
  set ψ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun t ↦ t ^ σ * gR ps t with hψ
  have hψi : Integrable ψ := (integrable_indicator_iff measurableSet_Ioi).mpr hint
  have hφi : Integrable φ := by
    refine (hψi.add hψi.comp_neg).mono' hφm.aestronglyMeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with τ hτ
    have hτ' : τ ≠ 0 := hτ
    rw [Real.norm_of_nonneg (hφ0 τ)]
    rcases lt_or_gt_of_ne hτ' with hneg | hpos
    · have h1 : -τ ∈ Ioi (0 : ℝ) := neg_pos.mpr hneg
      have h2 : τ ∉ Ioi (0 : ℝ) := not_lt.mpr hneg.le
      simp only [hψ, Pi.add_apply, indicator_of_mem h1, indicator_of_notMem h2, zero_add, hφ, gR]
      rw [abs_of_neg hneg, neg_neg]
      have := sq_nonneg ‖angularInvFourier (pwFunC ps) (-τ)‖
      nlinarith [Real.rpow_nonneg (neg_nonneg.mpr hneg.le) σ, sq_nonneg ‖angularInvFourier
        (pwFunC ps) τ‖, mul_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hneg.le) σ) this]
    · have h1 : τ ∈ Ioi (0 : ℝ) := hpos
      have h2 : -τ ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt]; linarith
      simp only [hψ, Pi.add_apply, indicator_of_mem h1, indicator_of_notMem h2, add_zero, hφ, gR]
      rw [abs_of_pos hpos]
      have := sq_nonneg ‖angularInvFourier (pwFunC ps) (-τ)‖
      nlinarith [Real.rpow_nonneg hpos.le σ, mul_nonneg (Real.rpow_nonneg hpos.le σ) this]
  refine ⟨hφi, ?_⟩
  rw [← integral_add_compl measurableSet_Ioi hφi, compl_Ioi, ← neg_zero,
    ← integral_comp_neg_Ioi, neg_zero, ← integral_add hφi.integrableOn hφi.comp_neg.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht' : 0 < t := ht
  simp only [hφ, hh, gR, abs_neg, abs_of_pos ht']
  ring

/-- The Mellin transform of `g` at a real point. -/
theorem mellin_gR_ofReal (x : ℝ) :
    mellin (fun t ↦ (gR ps t : ℂ)) ((2 * x + 1 : ℝ) : ℂ) =
      ((∫ t in Ioi 0, t ^ (2 * x) * gR ps t : ℝ) : ℂ) := by
  rw [mellin, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht' : 0 < t := ht
  rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow ht'.le]
  congr 2
  push_cast
  ring

/-! ## The identity theorem on a strip -/

/-- If `F` is holomorphic on the strip `lo < Re w < hi` (which contains `(-1/2, 0)`), `R` is
entire, and `F = R` on `(-1/2, 0)`, then `F = R` on the strip. -/
theorem eq_on_strip {F Rf : ℂ → ℂ} {lo hi : ℝ} (hlo : lo ≤ -1 / 2) (hhi : 0 ≤ hi)
    (hF : ∀ w : ℂ, lo < w.re → w.re < hi → DifferentiableAt ℂ F w) (hR : Differentiable ℂ Rf)
    (hbase : ∀ z : ℝ, -1 / 2 < z → z < 0 → F z = Rf z) :
    ∀ w : ℂ, lo < w.re → w.re < hi → F w = Rf w := by
  set U := {w : ℂ | lo < w.re} ∩ {w : ℂ | w.re < hi} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt lo).inter (convex_halfSpace_re_lt hi)
  have hFa : AnalyticOnNhd ℂ F U :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ (hF w hw.1 hw.2).differentiableWithinAt) hUo
  have hRa : AnalyticOnNhd ℂ Rf U := hR.differentiableOn.analyticOnNhd hUo
  have hz0 : ((-1 / 4 : ℝ) : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp only [mem_ofPred_eq, Complex.ofReal_re] <;> linarith
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (-1 / 4 : ℝ)) (𝓝[≠] ((-1 / 4 : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx ↦ Complex.ofReal_injective.ne hx)
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] (-1 / 4 : ℝ), F (x : ℂ) = Rf (x : ℂ) :=
    eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem
      (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < -1 / 4) (by norm_num : (-1 / 4 : ℝ) < 0))
      fun x hx ↦ hbase x hx.1 hx.2)
  have hfreq := ht.frequently (p := fun w : ℂ ↦ F w = Rf w) hev.frequently
  intro w hw1 hw2
  exact hFa.eqOn_of_preconnected_of_frequently_eq hRa hUc.isPreconnected hz0 hfreq ⟨hw1, hw2⟩

/-- `epSumC` with a kernel that is entire in a parameter is entire in it. -/
theorem differentiable_epSumC {κ : ℂ → ℕ → ℕ → ℝ → ℂ}
    (h : ∀ j j' d, Differentiable ℂ fun w ↦ κ w j j' d) :
    Differentiable ℂ fun w ↦ epSumC ps K (κ w) := by
  unfold epSumC
  have hl : ∀ {ι : Type} (l : List ι) (f : ι → ℂ → ℂ), (∀ i ∈ l, Differentiable ℂ (f i)) →
      Differentiable ℂ fun w ↦ (l.map fun i ↦ f i w).sum := by
    intro ι l f hf
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf i (by simp)).add (ih fun k hk ↦ hf k (by simp [hk]))
  refine hl _ _ fun e _ ↦ ?_
  refine Differentiable.fun_sum fun j _ ↦ ?_
  refine hl _ _ fun e' _ ↦ ?_
  refine Differentiable.fun_sum fun j' _ ↦ ?_
  exact (differentiable_const _).mul (h j j' _)

/-! ## The continuation -/

/-- **Analytic continuation.** Let every nonzero jump have order `≥ ν` and the moments of order
`< r` vanish. Then for `-(2r+1)/2 < s < ν + 1/2` the integral converges and
`2 (-1)^{K+1} cos(πs) homSobForm u s = Σ w w' (-1)^{K-j} tR K s (2K-j-j') (x - x')`. -/
theorem homSobForm_strip (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) (ν r : ℕ)
    (hν : ∀ x : ℚ, ∀ j, jumpAt ps x j ≠ 0 → ν ≤ j) (hmom : ∀ k < r, momentQ ps k = 0) {s : ℝ}
    (hs0 : -(2 * r + 1) / 2 < s) (hs1 : s < ν + 1 / 2) :
    Integrable (fun τ : ℝ ↦ |τ| ^ (2 * s) * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2) ∧
      2 * (-1 : ℝ) ^ (K + 1) * Real.cos (Real.pi * s) * homSobForm (pwFunC ps) s =
        epSumR ps K fun j j' d ↦ (-1 : ℝ) ^ (K - j) * tR K s (2 * K - j - j') d := by
  have hloc : LocallyIntegrableOn (gR ps) (Ioi 0) :=
    continuous_gR.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have top := gR_isBigO_atTop hps ν hν
  have bot := gR_isBigO_nhds hps r hmom
  have hreal : ∀ x : ℝ, -(2 * r + 1) / 2 < x → x < ν + 1 / 2 →
      Integrable (fun τ : ℝ ↦ |τ| ^ (2 * x) * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2) ∧
        homSobForm (pwFunC ps) x = 2 * Real.pi * ∫ t in Ioi 0, t ^ (2 * x) * gR ps t := by
    intro x hx0 hx1
    have hI := mellin_convergent_of_isBigO_scalar hloc top (s := 2 * x + 1) (by linarith) bot
      (by linarith)
    simp only [add_sub_cancel_right] at hI
    obtain ⟨h1, h2⟩ := integral_abs_rpow_eq_gR hI
    exact ⟨h1, by rw [homSobForm, h2]⟩
  set gc : ℝ → ℂ := fun t ↦ (gR ps t : ℂ) with hgc
  have topC : gc =O[atTop] fun t : ℝ ↦ t ^ (-(2 * ν + 2 : ℝ)) :=
    IsBigO.of_norm_left (by simpa [gc, Complex.norm_real] using top.norm_left)
  have botC : gc =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-(2 * r) : ℝ)) :=
    IsBigO.of_norm_left (by simpa [gc, Complex.norm_real] using bot.norm_left)
  have hlocC : LocallyIntegrableOn gc (Ioi 0) :=
    (Complex.continuous_ofReal.comp continuous_gR).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  set F : ℂ → ℂ := fun w ↦ 2 * (-1 : ℂ) ^ (K + 1) * Complex.cos (Real.pi * w) *
    (2 * Real.pi * mellin gc (2 * w + 1)) with hF
  set Rf : ℂ → ℂ := fun w ↦
    epSumC ps K fun j j' d ↦ (-1 : ℂ) ^ (K - j) * tC K w (2 * K - j - j') d with hRf
  have hFd : ∀ w : ℂ, -(2 * r + 1) / 2 < w.re → w.re < ν + 1 / 2 → DifferentiableAt ℂ F w := by
    intro w hw0 hw1
    have hm : DifferentiableAt ℂ (mellin gc) (2 * w + 1) :=
      mellin_differentiableAt_of_isBigO_rpow hlocC topC (by simp; linarith) botC
        (by simp; linarith)
    have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w + 1) w := by fun_prop
    have hm' : DifferentiableAt ℂ (mellin gc ∘ fun w : ℂ ↦ 2 * w + 1) w := hm.comp w hlin
    have hc : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.cos (Real.pi * w)) w := by fun_prop
    exact ((differentiableAt_const _).mul hc).mul ((differentiableAt_const _).mul hm')
  have hRd : Differentiable ℂ Rf :=
    differentiable_epSumC fun j j' d ↦ (differentiable_const _).mul (differentiable_tC _ _)
  have hval : ∀ x : ℝ, -(2 * r + 1) / 2 < x → x < ν + 1 / 2 →
      F x = ((2 * (-1 : ℝ) ^ (K + 1) * Real.cos (Real.pi * x) * homSobForm (pwFunC ps) x : ℝ)
        : ℂ) := by
    intro x hx0 hx1
    rw [(hreal x hx0 hx1).2, hF]
    simp only
    rw [show (2 * (x : ℂ) + 1) = ((2 * x + 1 : ℝ) : ℂ) by push_cast; ring, mellin_gR_ofReal]
    push_cast
    ring
  have hRval : ∀ x : ℝ, Rf x =
      ((epSumR ps K fun j j' d ↦ (-1 : ℝ) ^ (K - j) * tR K x (2 * K - j - j') d : ℝ) : ℂ) := by
    intro x
    rw [ofReal_epSumR, hRf]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      ofReal_tR]
  have hbase : ∀ z : ℝ, -1 / 2 < z → z < 0 → F z = Rf z := by
    intro z hz0 hz1
    rw [hval z (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
      (by linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]), hRval, (homSobForm_base hps hz0 hz1).2]
  have heq := eq_on_strip (lo := -(2 * r + 1) / 2) (hi := ν + 1 / 2)
    (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    (by linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]) hFd hRd hbase s
    (by simpa using hs0) (by simpa using hs1)
  rw [hval s hs0 hs1, hRval] at heq
  exact ⟨(hreal s hs0 hs1).1, Complex.ofReal_injective heq⟩

end HomSob
end RiemannMasullo
