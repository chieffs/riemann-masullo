module

public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.CertConstants.Encl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases

/-!
# Rational enclosures of `π`, `√2`, `√π` and of `cos (π j / 32)`

Enclosures with rational endpoints of `π`, `√2`, `√π`, of the nested radicals
`√(2 + √2)`, `√(2 + √(2 + √2))`, and of `cos (π/8)`, `cos (π/4)`, `sin (π/8)`, `sin (π/16)`,
`sin (π/32)`, obtained from the half-angle formulas by comparing squares.

`cos_pi_mul_div_thirtytwo_periodic` reduces `cos (π k / 32)` to the residue of `k` modulo `64`,
and `cos_pi_mul_div_thirtytwo_eq` writes `cos (π j / 32)` for `j < 64` as `cosTab j`, which is
`±` one of `1`, `cos (π/8)`, `cos (π/4)`, `sin (π/8)`, `sin (π/16)`, `sin (π/32)`, or `0`, for
every residue `j` at which it is one of these.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open Real

namespace RiemannMasullo

namespace CertConstants

/-- `π ∈ [3.141592, 3.141593]`. -/
theorem pi_encl : Encl Real.pi 3.141592 3.141593 := by
  constructor
  · have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  · have := Real.pi_lt_d6; norm_num at this ⊢; linarith

/-- `√2 ∈ [1.414213562373095, 1.4142135623730951]`. -/
theorem sqrt_two_encl : Encl (√2) 1.414213562373095 1.4142135623730951 :=
  (Encl.sqrt (Encl.of_eq' (x := 2) (q := 2) (by norm_num)) _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))

/-- `√π ∈ [1.7724536665312298, 1.7724539486260285]`. -/
theorem sqrt_pi_encl : Encl (√Real.pi) 1.7724536665312298 1.7724539486260285 :=
  Encl.sqrt pi_encl _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `√(2 + √2) ∈ [1.8477590650225734, 1.8477590650225736]`. -/
theorem sqrt_two_add_sqrt_two_encl :
    Encl (√(2 + √2)) 1.8477590650225734 1.8477590650225736 :=
  Encl.sqrt (Encl.add (Encl.of_eq' (x := 2) (q := 2) (by norm_num)) sqrt_two_encl) _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `√(2 + √(2 + √2)) ∈ [1.9615705608064608, 1.961570560806461]`. -/
theorem sqrt_two_add_sqrt_two_add_sqrt_two_encl :
    Encl (√(2 + √(2 + √2))) 1.9615705608064608 1.961570560806461 :=
  Encl.sqrt (Encl.add (Encl.of_eq' (x := 2) (q := 2) (by norm_num))
    sqrt_two_add_sqrt_two_encl) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem sqrtTwoAddSeries_two : sqrtTwoAddSeries 0 2 = √(2 + √2) := by
  simp [sqrtTwoAddSeries]

private theorem sqrtTwoAddSeries_three : sqrtTwoAddSeries 0 3 = √(2 + √(2 + √2)) := by
  simp [sqrtTwoAddSeries]

/-- `cos (π/8) = √(2 + √2) / 2`. -/
theorem cos_pi_div_eight_eq : cos (π / 8) = √(2 + √2) / 2 := by
  rw [show π / 8 = π / 2 ^ (2 + 1) by norm_num, cos_pi_over_two_pow, sqrtTwoAddSeries_two]

/-- `sin (π/8) = √(2 - √2) / 2`. -/
theorem sin_pi_div_eight_eq : sin (π / 8) = √(2 - √2) / 2 := by
  rw [show π / 8 = π / 2 ^ (1 + 2) by norm_num, sin_pi_over_two_pow_succ]
  simp only [sqrtTwoAddSeries, add_zero]

/-- `sin (π/16) = √(2 - √(2 + √2)) / 2`. -/
theorem sin_pi_div_sixteen_eq : sin (π / 16) = √(2 - √(2 + √2)) / 2 := by
  rw [show π / 16 = π / 2 ^ (2 + 2) by norm_num, sin_pi_over_two_pow_succ, sqrtTwoAddSeries_two]

/-- `sin (π/32) = √(2 - √(2 + √(2 + √2))) / 2`. -/
theorem sin_pi_div_thirtytwo_eq : sin (π / 32) = √(2 - √(2 + √(2 + √2))) / 2 := by
  rw [show π / 32 = π / 2 ^ (3 + 2) by norm_num, sin_pi_over_two_pow_succ,
    sqrtTwoAddSeries_three]

private theorem encl_div_two {x : ℝ} {a b : ℚ} {a' b' : ℚ} (h : Encl x a b) (ha : a' ≤ a / 2)
    (hb : b / 2 ≤ b') : Encl (x / 2) a' b' := by
  have := (Encl.mul_rat_nonneg (q := 1 / 2) (by norm_num) h).mono (a' := a') (b' := b')
    (by linarith) (by linarith)
  refine this.congr ?_
  push_cast; ring

/-- `cos (π/8) ∈ [0.9238795325112867, 0.9238795325112868]`. -/
theorem cos_pi_div_eight_encl :
    Encl (Real.cos (Real.pi / 8)) 0.9238795325112867 0.9238795325112868 := by
  rw [cos_pi_div_eight_eq]
  exact encl_div_two sqrt_two_add_sqrt_two_encl (by norm_num) (by norm_num)

/-- `cos (π/4) ∈ [0.7071067811865475, 0.70710678118654755]`. -/
theorem cos_pi_div_four_encl :
    Encl (Real.cos (Real.pi / 4)) 0.7071067811865475 0.70710678118654755 := by
  rw [cos_pi_div_four]
  exact encl_div_two sqrt_two_encl (by norm_num) (by norm_num)

/-- `sin (π/8) ∈ [0.38268343236508975, 0.3826834323650898]`. -/
theorem sin_pi_div_eight_encl :
    Encl (Real.sin (Real.pi / 8)) 0.38268343236508975 0.3826834323650898 := by
  rw [sin_pi_div_eight_eq]
  refine encl_div_two (Encl.sqrt (Encl.sub (Encl.of_eq' (x := 2) (q := 2) (by norm_num))
    sqrt_two_encl) (2 * 0.38268343236508975) (2 * 0.3826834323650898) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

/-- `sin (π/16) ∈ [0.1950903220161282, 0.19509032201612835]`. -/
theorem sin_pi_div_sixteen_encl :
    Encl (Real.sin (Real.pi / 16)) 0.1950903220161282 0.19509032201612835 := by
  rw [sin_pi_div_sixteen_eq]
  refine encl_div_two (Encl.sqrt (Encl.sub (Encl.of_eq' (x := 2) (q := 2) (by norm_num))
    sqrt_two_add_sqrt_two_encl) (2 * 0.1950903220161282) (2 * 0.19509032201612835)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

/-- `sin (π/32) ∈ [0.09801714032956045, 0.09801714032956075]`. -/
theorem sin_pi_div_thirtytwo_encl :
    Encl (Real.sin (Real.pi / 32)) 0.09801714032956045 0.09801714032956075 := by
  rw [sin_pi_div_thirtytwo_eq]
  refine encl_div_two (Encl.sqrt (Encl.sub (Encl.of_eq' (x := 2) (q := 2) (by norm_num))
    sqrt_two_add_sqrt_two_add_sqrt_two_encl) (2 * 0.09801714032956045)
    (2 * 0.09801714032956075) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

/-! ## Reduction of `cos (π k / 32)` -/

/-- `cos (π k / 32)` depends only on `k` modulo `64`. -/
theorem cos_pi_mul_div_thirtytwo_periodic (k : ℤ) :
    Real.cos (Real.pi * k / 32) = Real.cos (Real.pi * (k % 64 : ℤ) / 32) := by
  have hk : (k : ℝ) = ((k % 64 : ℤ) : ℝ) + ((k / 64 : ℤ) : ℝ) * 64 := by
    exact_mod_cast (by omega : k = k % 64 + k / 64 * 64)
  rw [hk, show Real.pi * (((k % 64 : ℤ) : ℝ) + ((k / 64 : ℤ) : ℝ) * 64) / 32
      = Real.pi * ((k % 64 : ℤ) : ℝ) / 32 + ((k / 64 : ℤ) : ℝ) * (2 * Real.pi) by ring]
  exact cos_add_int_mul_two_pi _ _

/-- The value of `cos (π j / 32)` for `j < 64`, written as `±` one of `1`, `cos (π/8)`,
`cos (π/4)`, `sin (π/8)`, `sin (π/16)`, `sin (π/32)`, or `0`, at the residues
`j ∈ {0, 4, 8, 12, 14, 15, 16, 17, 18, 20, 24, 28, 32, 36, 40, 44, 46, 47, 48, 49, 50, 52, 56,
60}` where it is one of these. At every other `j` it is `cos (π j / 32)` itself. -/
def cosTab : ℕ → ℝ
  | 0 => 1
  | 4 => Real.cos (Real.pi / 8)
  | 8 => Real.cos (Real.pi / 4)
  | 12 => Real.sin (Real.pi / 8)
  | 14 => Real.sin (Real.pi / 16)
  | 15 => Real.sin (Real.pi / 32)
  | 16 => 0
  | 17 => -Real.sin (Real.pi / 32)
  | 18 => -Real.sin (Real.pi / 16)
  | 20 => -Real.sin (Real.pi / 8)
  | 24 => -Real.cos (Real.pi / 4)
  | 28 => -Real.cos (Real.pi / 8)
  | 32 => -1
  | 36 => -Real.cos (Real.pi / 8)
  | 40 => -Real.cos (Real.pi / 4)
  | 44 => -Real.sin (Real.pi / 8)
  | 46 => -Real.sin (Real.pi / 16)
  | 47 => -Real.sin (Real.pi / 32)
  | 48 => 0
  | 49 => Real.sin (Real.pi / 32)
  | 50 => Real.sin (Real.pi / 16)
  | 52 => Real.sin (Real.pi / 8)
  | 56 => Real.cos (Real.pi / 4)
  | 60 => Real.cos (Real.pi / 8)
  | j => Real.cos (Real.pi * j / 32)

/-- `cos (π j / 32) = cosTab j` for every `j < 64`. -/
theorem cos_pi_mul_div_thirtytwo_eq (j : ℕ) (hj : j < 64) :
    Real.cos (Real.pi * j / 32) = cosTab j := by
  interval_cases j <;> simp only [cosTab, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  all_goals first
    | (simp; done)
    | (rw [show Real.pi * 4 / 32 = π / 8 by ring])
    | (rw [show Real.pi * 8 / 32 = π / 4 by ring])
    | (rw [show Real.pi * 12 / 32 = π / 2 - π / 8 by ring, cos_pi_div_two_sub])
    | (rw [show Real.pi * 14 / 32 = π / 2 - π / 16 by ring, cos_pi_div_two_sub])
    | (rw [show Real.pi * 15 / 32 = π / 2 - π / 32 by ring, cos_pi_div_two_sub])
    | (rw [show Real.pi * 16 / 32 = π / 2 by ring, cos_pi_div_two])
    | (rw [show Real.pi * 17 / 32 = π - (π / 2 - π / 32) by ring, cos_pi_sub, cos_pi_div_two_sub])
    | (rw [show Real.pi * 18 / 32 = π - (π / 2 - π / 16) by ring, cos_pi_sub, cos_pi_div_two_sub])
    | (rw [show Real.pi * 20 / 32 = π - (π / 2 - π / 8) by ring, cos_pi_sub, cos_pi_div_two_sub])
    | (rw [show Real.pi * 24 / 32 = π - π / 4 by ring, cos_pi_sub])
    | (rw [show Real.pi * 28 / 32 = π - π / 8 by ring, cos_pi_sub])
    | (rw [show Real.pi * 36 / 32 = π / 8 + π by ring, cos_add_pi])
    | (rw [show Real.pi * 40 / 32 = π / 4 + π by ring, cos_add_pi])
    | (rw [show Real.pi * 44 / 32 = (π / 2 - π / 8) + π by ring, cos_add_pi, cos_pi_div_two_sub])
    | (rw [show Real.pi * 46 / 32 = (π / 2 - π / 16) + π by ring, cos_add_pi,
        cos_pi_div_two_sub])
    | (rw [show Real.pi * 47 / 32 = (π / 2 - π / 32) + π by ring, cos_add_pi,
        cos_pi_div_two_sub])
    | (rw [show Real.pi * 48 / 32 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero])
    | (rw [show Real.pi * 49 / 32 = (π - (π / 2 - π / 32)) + π by ring, cos_add_pi, cos_pi_sub,
        cos_pi_div_two_sub, neg_neg])
    | (rw [show Real.pi * 50 / 32 = (π - (π / 2 - π / 16)) + π by ring, cos_add_pi, cos_pi_sub,
        cos_pi_div_two_sub, neg_neg])
    | (rw [show Real.pi * 52 / 32 = (π - (π / 2 - π / 8)) + π by ring, cos_add_pi, cos_pi_sub,
        cos_pi_div_two_sub, neg_neg])
    | (rw [show Real.pi * 56 / 32 = (π - π / 4) + π by ring, cos_add_pi, cos_pi_sub, neg_neg])
    | (rw [show Real.pi * 60 / 32 = (π - π / 8) + π by ring, cos_add_pi, cos_pi_sub, neg_neg])

end CertConstants

end RiemannMasullo
