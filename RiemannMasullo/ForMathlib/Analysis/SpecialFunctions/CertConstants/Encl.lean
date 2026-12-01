module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rational enclosures of real numbers

`Encl x lo hi` says that the real number `x` lies in the closed interval with rational endpoints
`lo` and `hi`. The lemmas below propagate enclosures through the field operations, natural powers
and square roots. Every endpoint they produce is an explicit rational expression in the endpoints
they are given, so that a goal about endpoints can be closed by `norm_num` (or `decide +kernel`)
on `ℚ`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

namespace RiemannMasullo

namespace CertConstants

/-- `x` lies in the closed interval with rational endpoints `lo`, `hi`. -/
def Encl (x : ℝ) (lo hi : ℚ) : Prop := (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)

namespace Encl

variable {x y : ℝ} {a b c d : ℚ}

/-- A rational number is enclosed by itself. -/
theorem of_eq (q : ℚ) : Encl (q : ℝ) q q := ⟨le_rfl, le_rfl⟩

/-- A real number equal to a rational number `q` is enclosed by `[q, q]`. -/
theorem of_eq' {q : ℚ} (h : x = q) : Encl x q q := h ▸ of_eq q

/-- Rewrite the enclosed number along an equation. -/
theorem congr (h : Encl x a b) (hxy : x = y) : Encl y a b := hxy ▸ h

/-- The lower endpoint of an enclosure is at most its upper endpoint. -/
theorem lo_le_hi (h : Encl x a b) : a ≤ b := by
  have := h.1.trans h.2
  exact_mod_cast this

/-- Widen an enclosure. -/
theorem mono {a' b' : ℚ} (h : Encl x a b) (ha : a' ≤ a) (hb : b ≤ b') : Encl x a' b' :=
  ⟨le_trans (by exact_mod_cast ha) h.1, le_trans h.2 (by exact_mod_cast hb)⟩

/-- Enclosure of a sum. -/
theorem add (hx : Encl x a b) (hy : Encl y c d) : Encl (x + y) (a + c) (b + d) := by
  constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Enclosure of a negation. -/
theorem neg (hx : Encl x a b) : Encl (-x) (-b) (-a) := by
  constructor <;> push_cast <;> linarith [hx.1, hx.2]

/-- Enclosure of a difference. -/
theorem sub (hx : Encl x a b) (hy : Encl y c d) : Encl (x - y) (a - d) (b - c) := by
  constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Enclosure of a product of two numbers enclosed in `[0, ∞)`. -/
theorem mul_nonneg (hx : Encl x a b) (hy : Encl y c d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Encl (x * y) (a * c) (b * d) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  constructor
  · push_cast
    exact mul_le_mul hx.1 hy.1 hc' (ha'.trans hx.1)
  · push_cast
    exact mul_le_mul hx.2 hy.2 (hc'.trans hy.1) ((ha'.trans hx.1).trans hx.2)

private theorem min_le_mul_of_mem {x y a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a * y) (b * y) ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hy)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hy)

private theorem mul_le_max_of_mem {x y a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact (mul_le_mul_of_nonneg_right hb hy).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right ha hy).trans (le_max_left _ _)

/-- Enclosure of a product, any signs: the endpoints are the least and the greatest of the four
products of endpoints. -/
theorem mul (hx : Encl x a b) (hy : Encl y c d) :
    Encl (x * y) (min (min (a * c) (a * d)) (min (b * c) (b * d)))
      (max (max (a * c) (a * d)) (max (b * c) (b * d))) := by
  have h1 := min_le_mul_of_mem (y := y) hx.1 hx.2
  have h2 := mul_le_max_of_mem (y := y) hx.1 hx.2
  have h3 := min_le_mul_of_mem (y := (a : ℝ)) hy.1 hy.2
  have h4 := mul_le_max_of_mem (y := (a : ℝ)) hy.1 hy.2
  have h5 := min_le_mul_of_mem (y := (b : ℝ)) hy.1 hy.2
  have h6 := mul_le_max_of_mem (y := (b : ℝ)) hy.1 hy.2
  rw [mul_comm y, mul_comm (c : ℝ), mul_comm (d : ℝ)] at h3 h4
  rw [mul_comm y, mul_comm (c : ℝ), mul_comm (d : ℝ)] at h5 h6
  constructor
  · push_cast
    refine le_trans ?_ h1
    rcases min_choice ((a : ℝ) * y) (b * y) with h | h <;> rw [h]
    · exact (min_le_left _ _).trans h3
    · exact (min_le_right _ _).trans h5
  · push_cast
    refine h2.trans ?_
    rcases max_choice ((a : ℝ) * y) (b * y) with h | h <;> rw [h]
    · exact h4.trans (le_max_left _ _)
    · exact h6.trans (le_max_right _ _)

/-- Enclosure of a rational multiple, any sign of the rational. -/
theorem mul_rat (q : ℚ) (hx : Encl x a b) :
    Encl (q * x) (min (q * a) (q * b)) (max (q * a) (q * b)) := by
  have h1 := min_le_mul_of_mem (y := (q : ℝ)) hx.1 hx.2
  have h2 := mul_le_max_of_mem (y := (q : ℝ)) hx.1 hx.2
  constructor
  · push_cast; rw [mul_comm (q : ℝ) x, mul_comm (q : ℝ), mul_comm (q : ℝ)]; exact h1
  · push_cast; rw [mul_comm (q : ℝ) x, mul_comm (q : ℝ), mul_comm (q : ℝ)]; exact h2

/-- Enclosure of a nonnegative rational multiple. -/
theorem mul_rat_nonneg {q : ℚ} (hq : 0 ≤ q) (hx : Encl x a b) : Encl (q * x) (q * a) (q * b) := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  constructor
  · push_cast; exact mul_le_mul_of_nonneg_left hx.1 hq'
  · push_cast; exact mul_le_mul_of_nonneg_left hx.2 hq'

/-- Enclosure of the inverse of a number enclosed in a positive interval. -/
theorem inv_pos (hx : Encl x a b) (ha : 0 < a) : Encl x⁻¹ b⁻¹ a⁻¹ := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  constructor
  · push_cast; exact inv_anti₀ (ha'.trans_le hx.1) hx.2
  · push_cast; exact inv_anti₀ ha' hx.1

/-- Enclosure of a quotient of a number enclosed in `[0, ∞)` by a number enclosed in a positive
interval. -/
theorem div_pos (hx : Encl x a b) (hy : Encl y c d) (ha : 0 ≤ a) (hc : 0 < c) :
    Encl (x / y) (a / d) (b / c) := by
  have h := mul_nonneg hx (inv_pos hy hc) ha (by
    have := hy.lo_le_hi
    exact inv_nonneg.mpr (hc.le.trans this))
  simpa [div_eq_mul_inv] using h

/-- Enclosure of a natural power of a number enclosed in `[0, ∞)`. -/
theorem pow (hx : Encl x a b) (ha : 0 ≤ a) (n : ℕ) : Encl (x ^ n) (a ^ n) (b ^ n) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  constructor
  · push_cast; exact pow_le_pow_left₀ ha' hx.1 n
  · push_cast; exact pow_le_pow_left₀ (ha'.trans hx.1) hx.2 n

/-- Enclosure of a sum over a list. -/
theorem sum {ι : Type*} (l : List ι) (f : ι → ℝ) (lo hi : ι → ℚ)
    (h : ∀ i ∈ l, Encl (f i) (lo i) (hi i)) :
    Encl (l.map f).sum (l.map lo).sum (l.map hi).sum := by
  induction l with
  | nil => simpa using of_eq 0
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add (h i (by simp)) (ih fun j hj ↦ h j (by simp [hj]))

/-- Enclosure of a square root: from rationals `r_lo, r_hi ≥ 0` with `r_lo² ≤ lo` and
`hi ≤ r_hi²`, the square root of a number enclosed in `[lo, hi]` lies in `[r_lo, r_hi]`. -/
theorem sqrt (hx : Encl x a b) (r_lo r_hi : ℚ) (h0 : 0 ≤ r_lo) (h1 : 0 ≤ r_hi)
    (hlo : r_lo ^ 2 ≤ a) (hhi : b ≤ r_hi ^ 2) : Encl (√x) r_lo r_hi := by
  have hlo' : ((r_lo : ℝ)) ^ 2 ≤ a := by exact_mod_cast hlo
  have hhi' : (b : ℝ) ≤ (r_hi : ℝ) ^ 2 := by exact_mod_cast hhi
  have hr : (0 : ℝ) ≤ r_hi := by exact_mod_cast h1
  have h0' : (0 : ℝ) ≤ r_lo := by exact_mod_cast h0
  constructor
  · exact (Real.le_sqrt h0' ((sq_nonneg _).trans (hlo'.trans hx.1))).mpr (hlo'.trans hx.1)
  · exact (Real.sqrt_le_left hr).mpr (hx.2.trans hhi')

end Encl

end CertConstants

end RiemannMasullo
