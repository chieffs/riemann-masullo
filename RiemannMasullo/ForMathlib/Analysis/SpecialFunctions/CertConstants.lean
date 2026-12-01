module

public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.CertConstants.Encl
public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.CertConstants.Trig
public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.CertConstants.Gamma
public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.CertConstants.Dyadic

/-!
# Rational enclosures of the constants of the Sobolev-norm certificate

The closed forms of the certificate are `c(b) Σ_d R_d d^q` with
`c(b) = 1 / (2 Γ(b) cos (π b / 2))`, `b ∈ (1/16)ℤ`. This file collects the enclosures needed to
bound them (`Encl` and its arithmetic, `π`, `√2`, `√π`, `cos (π j / 32)`, `Γ(1/16)`, `Γ(1/8)`,
`Γ(1/4)` and the reflection and shift formulas, `2^(k/16)`, `3^(k/16)`), and derives two of the
combined constants as tests of the layer: `Γ(3/4)`, and `c(35/2)`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open Real

namespace RiemannMasullo

namespace CertConstants

/-- `Γ(3/4) = π √2 / Γ(1/4)`, enclosed from the enclosures of `π`, `√2` and `Γ(1/4)`. -/
theorem gamma_three_div_four_encl :
    Encl (Real.Gamma (3 / 4)) (3.141592 * 1.414213562373095 / 3.6269331496)
      (3.141593 * 1.4142135623730951 / 3.6233998446) := by
  have hG : Real.Gamma (3 / 4) = Real.pi * √2 / Real.Gamma (1 / 4) := by
    rw [← gamma_three_div_four_mul, mul_div_assoc, div_self (Gamma_pos_of_pos (by norm_num)).ne',
      mul_one]
  rw [hG]
  exact Encl.div_pos (Encl.mul_nonneg pi_encl sqrt_two_encl (by norm_num) (by norm_num))
    gamma_one_div_four_encl (by norm_num) (by norm_num)

/-- `cos (π · 35/4) = -cos (π/4)`, through the table `cosTab` (`35/4 = 280/32`, `280 ≡ 24`
mod `64`). -/
theorem cos_pi_mul_thirtyfive_div_four : Real.cos (Real.pi * 35 / 4) = -Real.cos (Real.pi / 4) := by
  have h := cos_pi_mul_div_thirtytwo_periodic 280
  have h2 := cos_pi_mul_div_thirtytwo_eq 24 (by norm_num)
  norm_num at h h2
  rw [show Real.pi * 35 / 4 = Real.pi * 280 / 32 by ring, h, h2]
  rfl

/-- `c(35/2) = 1 / (2 Γ(35/2) cos (35π/4))` is enclosed from `√π`, `cos (π/4)` and the shift
`Γ(1/2 + 17) = √π ∏_{i < 17} (1/2 + i)`. -/
theorem c_thirtyfive_div_two_encl :
    Encl (1 / (2 * Real.Gamma (35 / 2) * Real.cos (Real.pi * 35 / 4)))
      (-((2 * 1.7724536665312298 * ∏ i ∈ Finset.range 17, ((1 : ℚ) / 2 + i)) *
          0.7071067811865475)⁻¹)
      (-((2 * 1.7724539486260285 * ∏ i ∈ Finset.range 17, ((1 : ℚ) / 2 + i)) *
          0.70710678118654755)⁻¹) := by
  have hG : Real.Gamma (35 / 2) = √Real.pi * ∏ i ∈ Finset.range 17, ((1 : ℝ) / 2 + i) := by
    rw [show (35 / 2 : ℝ) = 1 / 2 + (17 : ℕ) by norm_num, gamma_add_nat_eq _ (by norm_num),
      Gamma_one_half_eq]
  have hP : Encl (∏ i ∈ Finset.range 17, ((1 : ℝ) / 2 + i))
      (∏ i ∈ Finset.range 17, ((1 : ℚ) / 2 + i)) (∏ i ∈ Finset.range 17, ((1 : ℚ) / 2 + i)) :=
    Encl.of_eq' (by push_cast; rfl)
  have hX := Encl.mul_nonneg (Encl.mul_nonneg (Encl.mul_nonneg (Encl.of_eq 2) sqrt_pi_encl
    (by norm_num) (by norm_num)) hP (by norm_num) (by positivity)) cos_pi_div_four_encl
    (by positivity) (by norm_num)
  have hY := (Encl.inv_pos hX (by positivity)).neg
  refine hY.congr ?_
  rw [cos_pi_mul_thirtyfive_div_four, hG]
  push_cast
  field_simp

end CertConstants

end RiemannMasullo
