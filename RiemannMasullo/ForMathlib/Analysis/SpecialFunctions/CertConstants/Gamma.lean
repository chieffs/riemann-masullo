module

public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.CertConstants.Trig
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# Rational enclosures of `Γ(1/16)`, `Γ(1/8)`, `Γ(1/4)`

The Bohr–Mollerup sandwich: for `0 < x ≤ 1` and `n ≠ 0`,
`n^x n! / ∏_{m ≤ n} (x + m) ≤ Γ(x) ≤ (n + 1)^x n! / ∏_{m ≤ n} (x + m)`
(`Gamma_ge_bohrMollerup`, `Gamma_le_bohrMollerup`). At `n = 256` it encloses `Γ(1/16)`,
`Γ(1/8)` and `Γ(1/4)` to relative width below `10⁻³`. The reflection formula gives
`Γ(3/4)`, `Γ(7/8)`, `Γ(15/16)` from these, and `gamma_add_nat_eq` shifts the argument by a
natural number.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open Real Finset

namespace RiemannMasullo

namespace CertConstants

/-- `exp` of Mathlib's Bohr–Mollerup sequence `logGammaSeq x n` is `n^x n! / ∏_{m ≤ n} (x + m)`. -/
theorem exp_logGammaSeq {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : n ≠ 0) :
    exp (BohrMollerup.logGammaSeq x n) =
      (n : ℝ) ^ x * n.factorial / ∏ m ∈ range (n + 1), (x + m) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpos : ∀ m ∈ range (n + 1), 0 < x + (m : ℝ) := fun m _ ↦ by positivity
  unfold BohrMollerup.logGammaSeq
  rw [exp_sub, exp_add, exp_sum, prod_congr rfl fun m hm ↦ exp_log (hpos m hm),
    exp_log (by positivity), mul_comm x, ← rpow_def_of_pos hn']

/-- Bohr–Mollerup lower bound: `n^x n! / ∏_{m ≤ n} (x + m) ≤ Γ(x)` for `x > 0`, `n ≠ 0`. -/
theorem Gamma_ge_bohrMollerup {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) ^ x * n.factorial / ∏ m ∈ range (n + 1), (x + m) ≤ Gamma x := by
  have h := BohrMollerup.ge_logGammaSeq convexOn_log_Gamma
    (fun {y} hy ↦ by
      simp [Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne', add_comm])
    hx hn
  simp only [Function.comp, Gamma_one, log_one, zero_add] at h
  rw [← exp_logGammaSeq hx n hn, ← exp_log (Gamma_pos_of_pos hx)]
  exact exp_le_exp.mpr h

/-- Bohr–Mollerup upper bound: `Γ(x) ≤ (n + 1)^x n! / ∏_{m ≤ n} (x + m)` for `0 < x ≤ 1`,
`n ≠ 0`. -/
theorem Gamma_le_bohrMollerup {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (n : ℕ) (hn : n ≠ 0) :
    Gamma x ≤ ((n : ℝ) + 1) ^ x * n.factorial / ∏ m ∈ range (n + 1), (x + m) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := BohrMollerup.le_logGammaSeq convexOn_log_Gamma
    (fun {y} hy ↦ by
      simp [Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne', add_comm])
    hx hx1 n
  simp only [Function.comp, Gamma_one, log_one, zero_add] at h
  rw [← exp_log (Gamma_pos_of_pos hx)]
  calc exp (log (Gamma x)) ≤ exp (x * log (n + 1) - x * log n + BohrMollerup.logGammaSeq x n) :=
        exp_le_exp.mpr h
    _ = ((n : ℝ) + 1) ^ x * n.factorial / ∏ m ∈ range (n + 1), (x + m) := by
        rw [exp_add, exp_logGammaSeq hx n hn, exp_sub, mul_comm x, mul_comm x,
          ← rpow_def_of_pos (by positivity), ← rpow_def_of_pos hn']
        field_simp

/-- If `a ≤ r ^ k` with `a, r ≥ 0` and `k ≠ 0`, then `a ^ (1 / k) ≤ r`. -/
theorem rpow_one_div_le_of_le_pow {a r : ℝ} {k : ℕ} (hk : k ≠ 0) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (h : a ≤ r ^ k) : a ^ ((1 : ℝ) / k) ≤ r := by
  calc a ^ ((1 : ℝ) / k) ≤ (r ^ k) ^ ((1 : ℝ) / k) :=
        rpow_le_rpow ha h (by positivity)
    _ = r := by rw [one_div, pow_rpow_inv_natCast hr hk]

/-- If `r ^ k ≤ a` with `r ≥ 0` and `k ≠ 0`, then `r ≤ a ^ (1 / k)`. -/
theorem le_rpow_one_div_of_pow_le {a r : ℝ} {k : ℕ} (hk : k ≠ 0) (hr : 0 ≤ r)
    (h : r ^ k ≤ a) : r ≤ a ^ ((1 : ℝ) / k) := by
  calc r = (r ^ k) ^ ((1 : ℝ) / k) := by rw [one_div, pow_rpow_inv_natCast hr hk]
    _ ≤ a ^ ((1 : ℝ) / k) := rpow_le_rpow (by positivity) h (by positivity)

private theorem prod_pos_aux (x : ℝ) (hx : 0 < x) (n : ℕ) :
    0 < ∏ m ∈ range (n + 1), (x + (m : ℝ)) := prod_pos fun m _ ↦ by positivity

set_option maxRecDepth 100000 in
/-- `Γ(1/16) ∈ [15.4792747642, 15.4830469818]` (Bohr–Mollerup at `n = 256`, with
`256^(1/16) = √2` and `257^(1/16) ≤ 176819774843/125000000000`). -/
theorem gamma_one_div_sixteen_encl :
    Encl (Real.Gamma (1 / 16)) 15.4792747642 15.4830469818 := by
  have hP := prod_pos_aux (1 / 16) (by norm_num) 256
  constructor
  · refine le_trans ?_ (Gamma_ge_bohrMollerup (x := 1 / 16) (by norm_num) 256 (by norm_num))
    have h : (1.414213562373095 : ℝ) ≤ ((256 : ℕ) : ℝ) ^ ((1 : ℝ) / 16) := by
      have := le_rpow_one_div_of_pow_le (a := ((256 : ℕ) : ℝ)) (r := 1.414213562373095)
        (k := 16) (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    calc ((15.4792747642 : ℚ) : ℝ)
        ≤ 1.414213562373095 * (Nat.factorial 256 : ℝ) /
            ∏ m ∈ range (256 + 1), ((1 : ℝ) / 16 + m) := by
          simp only [prod_range_succ, prod_range_zero, Nat.cast_ofNat]
          norm_num [Nat.factorial]
      _ ≤ _ := by gcongr
  · refine le_trans (Gamma_le_bohrMollerup (x := 1 / 16) (by norm_num) (by norm_num) 256
      (by norm_num)) ?_
    have h : ((256 : ℕ) + 1 : ℝ) ^ ((1 : ℝ) / 16) ≤ 176819774843 / 125000000000 := by
      have := rpow_one_div_le_of_le_pow (a := ((256 : ℕ) + 1 : ℝ))
        (r := 176819774843 / 125000000000) (k := 16) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      simpa using this
    calc ((256 : ℕ) + 1 : ℝ) ^ ((1 : ℝ) / 16) * (Nat.factorial 256 : ℝ) /
          ∏ m ∈ range (256 + 1), ((1 : ℝ) / 16 + m)
        ≤ 176819774843 / 125000000000 * (Nat.factorial 256 : ℝ) /
            ∏ m ∈ range (256 + 1), ((1 : ℝ) / 16 + m) := by gcongr
      _ ≤ ((15.4830469818 : ℚ) : ℝ) := by
          simp only [prod_range_succ, prod_range_zero, Nat.cast_ofNat]
          norm_num [Nat.factorial]

set_option maxRecDepth 100000 in
/-- `Γ(1/8) ∈ [7.5318743068, 7.5355457101]` (Bohr–Mollerup at `n = 256`, with
`256^(1/8) = 2` and `257^(1/8) ≤ 1000487448817/500000000000`). -/
theorem gamma_one_div_eight_encl :
    Encl (Real.Gamma (1 / 8)) 7.5318743068 7.5355457101 := by
  have hP := prod_pos_aux (1 / 8) (by norm_num) 256
  constructor
  · refine le_trans ?_ (Gamma_ge_bohrMollerup (x := 1 / 8) (by norm_num) 256 (by norm_num))
    have h : (2 : ℝ) ≤ ((256 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := by
      have := le_rpow_one_div_of_pow_le (a := ((256 : ℕ) : ℝ)) (r := 2)
        (k := 8) (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    calc ((7.5318743068 : ℚ) : ℝ)
        ≤ 2 * (Nat.factorial 256 : ℝ) /
            ∏ m ∈ range (256 + 1), ((1 : ℝ) / 8 + m) := by
          simp only [prod_range_succ, prod_range_zero, Nat.cast_ofNat]
          norm_num [Nat.factorial]
      _ ≤ _ := by gcongr
  · refine le_trans (Gamma_le_bohrMollerup (x := 1 / 8) (by norm_num) (by norm_num) 256
      (by norm_num)) ?_
    have h : ((256 : ℕ) + 1 : ℝ) ^ ((1 : ℝ) / 8) ≤ 1000487448817 / 500000000000 := by
      have := rpow_one_div_le_of_le_pow (a := ((256 : ℕ) + 1 : ℝ))
        (r := 1000487448817 / 500000000000) (k := 8) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      simpa using this
    calc ((256 : ℕ) + 1 : ℝ) ^ ((1 : ℝ) / 8) * (Nat.factorial 256 : ℝ) /
          ∏ m ∈ range (256 + 1), ((1 : ℝ) / 8 + m)
        ≤ 1000487448817 / 500000000000 * (Nat.factorial 256 : ℝ) /
            ∏ m ∈ range (256 + 1), ((1 : ℝ) / 8 + m) := by gcongr
      _ ≤ ((7.5355457101 : ℚ) : ℝ) := by
          simp only [prod_range_succ, prod_range_zero, Nat.cast_ofNat]
          norm_num [Nat.factorial]

set_option maxRecDepth 100000 in
/-- `Γ(1/4) ∈ [3.6233998446, 3.6269331496]` (Bohr–Mollerup at `n = 256`, with
`256^(1/4) = 4` and `257^(1/4) ≤ 2001950270479/500000000000`). -/
theorem gamma_one_div_four_encl :
    Encl (Real.Gamma (1 / 4)) 3.6233998446 3.6269331496 := by
  have hP := prod_pos_aux (1 / 4) (by norm_num) 256
  constructor
  · refine le_trans ?_ (Gamma_ge_bohrMollerup (x := 1 / 4) (by norm_num) 256 (by norm_num))
    have h : (4 : ℝ) ≤ ((256 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      have := le_rpow_one_div_of_pow_le (a := ((256 : ℕ) : ℝ)) (r := 4)
        (k := 4) (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    calc ((3.6233998446 : ℚ) : ℝ)
        ≤ 4 * (Nat.factorial 256 : ℝ) /
            ∏ m ∈ range (256 + 1), ((1 : ℝ) / 4 + m) := by
          simp only [prod_range_succ, prod_range_zero, Nat.cast_ofNat]
          norm_num [Nat.factorial]
      _ ≤ _ := by gcongr
  · refine le_trans (Gamma_le_bohrMollerup (x := 1 / 4) (by norm_num) (by norm_num) 256
      (by norm_num)) ?_
    have h : ((256 : ℕ) + 1 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2001950270479 / 500000000000 := by
      have := rpow_one_div_le_of_le_pow (a := ((256 : ℕ) + 1 : ℝ))
        (r := 2001950270479 / 500000000000) (k := 4) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      simpa using this
    calc ((256 : ℕ) + 1 : ℝ) ^ ((1 : ℝ) / 4) * (Nat.factorial 256 : ℝ) /
          ∏ m ∈ range (256 + 1), ((1 : ℝ) / 4 + m)
        ≤ 2001950270479 / 500000000000 * (Nat.factorial 256 : ℝ) /
            ∏ m ∈ range (256 + 1), ((1 : ℝ) / 4 + m) := by gcongr
      _ ≤ ((3.6269331496 : ℚ) : ℝ) := by
          simp only [prod_range_succ, prod_range_zero, Nat.cast_ofNat]
          norm_num [Nat.factorial]

/-- `Γ(b₀ + n) = Γ(b₀) ∏_{i < n} (b₀ + i)` for `b₀ > 0`. -/
theorem gamma_add_nat_eq (b₀ : ℝ) (hb₀ : 0 < b₀) (n : ℕ) :
    Real.Gamma (b₀ + n) = Real.Gamma b₀ * ∏ i ∈ Finset.range n, (b₀ + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity), ih]
    ring

/-- `Γ(3/4) Γ(1/4) = π √2` (reflection formula, `sin (π/4) = √2/2`). -/
theorem gamma_three_div_four_mul : Real.Gamma (3 / 4) * Real.Gamma (1 / 4) = Real.pi * √2 := by
  have h := Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
    sin_pi_div_four] at h
  rw [mul_comm, h]
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp
  exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm

/-- `Γ(7/8) Γ(1/8) = π / sin (π/8)` (reflection formula). -/
theorem gamma_seven_div_eight_mul :
    Real.Gamma (7 / 8) * Real.Gamma (1 / 8) = Real.pi / Real.sin (Real.pi / 8) := by
  have h := Gamma_mul_Gamma_one_sub (1 / 8 : ℝ)
  rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, show π * (1 / 8) = π / 8 by ring] at h
  rw [mul_comm, h]

/-- `Γ(15/16) Γ(1/16) = π / sin (π/16)` (reflection formula). -/
theorem gamma_fifteen_div_sixteen_mul :
    Real.Gamma (15 / 16) * Real.Gamma (1 / 16) = Real.pi / Real.sin (Real.pi / 16) := by
  have h := Gamma_mul_Gamma_one_sub (1 / 16 : ℝ)
  rw [show (1 : ℝ) - 1 / 16 = 15 / 16 by norm_num, show π * (1 / 16) = π / 16 by ring] at h
  rw [mul_comm, h]

end CertConstants

end RiemannMasullo
