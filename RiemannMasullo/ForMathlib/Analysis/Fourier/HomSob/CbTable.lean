module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.ClosedFormBound

/-!
# Enclosures of `c(b)` for the certificate of the Hermite-defect bound

`c(b) = 1 / (2 Γ(b) cos (πb/2))` at the 24 values of `b` that the closed forms of the Sobolev
certificate on `3 < s ≤ 5` use (`b = 4 + 2δ` for `Ψ`, `b = 18 - 2δ` for the degree-8 data, `δ` on
the grid of the certificate). Each enclosure is `cb_encl_of_pos` or `cb_encl_of_neg` with
`Γ(b) = Γ(b₀) ∏_{i<n} (b₀ + i)` and `cos (πb/2) = ±T` read off `cosTab`. The endpoints are those
of the interval arithmetic of the certificate.
-/

@[expose] public noncomputable section

open Real

namespace RiemannMasullo
namespace HomSob

open CertConstants

/-- `c(23/8)`, from `Γ(23/8) = Γ(7/8) P` and `cos (π b / 2) = -sin (pi / 16)`. -/
theorem cb_encl_23_8 :
    Encl (cb ((23 / 8 : ℚ) : ℝ))
      (2 * ((3.141592 / (0.3826834323650898 * 7.5355457101)) *
        (105 / 64)) *
        (-0.1950903220161282))⁻¹
      (2 * ((3.141593 / (0.38268343236508975 * 7.5318743068)) *
        (105 / 64)) *
        (-0.19509032201612835))⁻¹ := by
  have hG : Real.Gamma ((23 / 8 : ℚ) : ℝ) =
      Real.Gamma (7 / 8) *
        ((105 / 64 : ℚ) : ℝ) := by
    rw [show ((23 / 8 : ℚ) : ℝ) = (7 / 8) + ((2 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((23 / 8 : ℚ) : ℝ) / 2) = -Real.sin (Real.pi / 16) := by
    rw [show Real.pi * ((23 / 8 : ℚ) : ℝ) / 2 = Real.pi * ((46 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((46 : ℤ) % 64 : ℤ) : ℝ) = ((46 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 46 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((23 / 8 : ℚ) : ℝ) / 2))
      (-0.19509032201612835) (-0.1950903220161282) := by
    rw [hC]
    exact sin_pi_div_sixteen_encl.neg
  exact cb_encl_of_neg hG gamma_seven_div_eight_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(25/8)`, from `Γ(25/8) = Γ(1/8) P` and `cos (π b / 2) = sin (pi / 16)`. -/
theorem cb_encl_25_8 :
    Encl (cb ((25 / 8 : ℚ) : ℝ))
      (2 * (7.5355457101 *
        (153 / 512)) *
        (0.19509032201612835))⁻¹
      (2 * (7.5318743068 *
        (153 / 512)) *
        (0.1950903220161282))⁻¹ := by
  have hG : Real.Gamma ((25 / 8 : ℚ) : ℝ) =
      Real.Gamma (1 / 8) *
        ((153 / 512 : ℚ) : ℝ) := by
    rw [show ((25 / 8 : ℚ) : ℝ) = (1 / 8) + ((3 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((25 / 8 : ℚ) : ℝ) / 2) = Real.sin (Real.pi / 16) := by
    rw [show Real.pi * ((25 / 8 : ℚ) : ℝ) / 2 = Real.pi * ((50 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((50 : ℤ) % 64 : ℤ) : ℝ) = ((50 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 50 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((25 / 8 : ℚ) : ℝ) / 2))
      (0.1950903220161282) (0.19509032201612835) := by
    rw [hC]
    exact sin_pi_div_sixteen_encl
  exact cb_encl_of_pos hG gamma_one_div_eight_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(13/4)`, from `Γ(13/4) = Γ(1/4) P` and `cos (π b / 2) = sin (pi / 8)`. -/
theorem cb_encl_13_4 :
    Encl (cb ((13 / 4 : ℚ) : ℝ))
      (2 * (3.6269331496 *
        (45 / 64)) *
        (0.3826834323650898))⁻¹
      (2 * (3.6233998446 *
        (45 / 64)) *
        (0.38268343236508975))⁻¹ := by
  have hG : Real.Gamma ((13 / 4 : ℚ) : ℝ) =
      Real.Gamma (1 / 4) *
        ((45 / 64 : ℚ) : ℝ) := by
    rw [show ((13 / 4 : ℚ) : ℝ) = (1 / 4) + ((3 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((13 / 4 : ℚ) : ℝ) / 2) = Real.sin (Real.pi / 8) := by
    rw [show Real.pi * ((13 / 4 : ℚ) : ℝ) / 2 = Real.pi * ((52 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((52 : ℤ) % 64 : ℤ) : ℝ) = ((52 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 52 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((13 / 4 : ℚ) : ℝ) / 2))
      (0.38268343236508975) (0.3826834323650898) := by
    rw [hC]
    exact sin_pi_div_eight_encl
  exact cb_encl_of_pos hG gamma_one_div_four_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(7/2)`, from `Γ(7/2) = Γ(1/2) P` and `cos (π b / 2) = cos (pi / 4)`. -/
theorem cb_encl_7_2 :
    Encl (cb ((7 / 2 : ℚ) : ℝ))
      (2 * (1.7724539486260285 *
        (15 / 8)) *
        (0.70710678118654755))⁻¹
      (2 * (1.7724536665312298 *
        (15 / 8)) *
        (0.7071067811865475))⁻¹ := by
  have hG : Real.Gamma ((7 / 2 : ℚ) : ℝ) =
      Real.Gamma (1 / 2) *
        ((15 / 8 : ℚ) : ℝ) := by
    rw [show ((7 / 2 : ℚ) : ℝ) = (1 / 2) + ((3 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((7 / 2 : ℚ) : ℝ) / 2) = Real.cos (Real.pi / 4) := by
    rw [show Real.pi * ((7 / 2 : ℚ) : ℝ) / 2 = Real.pi * ((56 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((56 : ℤ) % 64 : ℤ) : ℝ) = ((56 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 56 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((7 / 2 : ℚ) : ℝ) / 2))
      (0.7071067811865475) (0.70710678118654755) := by
    rw [hC]
    exact cos_pi_div_four_encl
  exact cb_encl_of_pos hG gamma_one_half_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(15/4)`, from `Γ(15/4) = Γ(3/4) P` and `cos (π b / 2) = cos (pi / 8)`. -/
theorem cb_encl_15_4 :
    Encl (cb ((15 / 4 : ℚ) : ℝ))
      (2 * ((3.141593 * 1.4142135623730951 / 3.6233998446) *
        (231 / 64)) *
        (0.9238795325112868))⁻¹
      (2 * ((3.141592 * 1.414213562373095 / 3.6269331496) *
        (231 / 64)) *
        (0.9238795325112867))⁻¹ := by
  have hG : Real.Gamma ((15 / 4 : ℚ) : ℝ) =
      Real.Gamma (3 / 4) *
        ((231 / 64 : ℚ) : ℝ) := by
    rw [show ((15 / 4 : ℚ) : ℝ) = (3 / 4) + ((3 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((15 / 4 : ℚ) : ℝ) / 2) = Real.cos (Real.pi / 8) := by
    rw [show Real.pi * ((15 / 4 : ℚ) : ℝ) / 2 = Real.pi * ((60 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((60 : ℤ) % 64 : ℤ) : ℝ) = ((60 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 60 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((15 / 4 : ℚ) : ℝ) / 2))
      (0.9238795325112867) (0.9238795325112868) := by
    rw [hC]
    exact cos_pi_div_eight_encl
  exact cb_encl_of_pos hG gamma_three_div_four_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(4)`, from `Γ(4) = Γ(1) P` and `cos (π b / 2) = 1`. -/
theorem cb_encl_4 :
    Encl (cb ((4 : ℚ) : ℝ))
      (2 * (1 *
        (6)) *
        (1))⁻¹
      (2 * (1 *
        (6)) *
        (1))⁻¹ := by
  have hG : Real.Gamma ((4 : ℚ) : ℝ) =
      Real.Gamma 1 *
        ((6 : ℚ) : ℝ) := by
    rw [show ((4 : ℚ) : ℝ) = 1 + ((3 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((4 : ℚ) : ℝ) / 2) = 1 := by
    rw [show Real.pi * ((4 : ℚ) : ℝ) / 2 = Real.pi * ((64 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((64 : ℤ) % 64 : ℤ) : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 0 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((4 : ℚ) : ℝ) / 2))
      (1) (1) := by
    rw [hC]
    exact Encl.of_eq' (by norm_num)
  exact cb_encl_of_pos hG gamma_one_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(17/4)`, from `Γ(17/4) = Γ(1/4) P` and `cos (π b / 2) = cos (pi / 8)`. -/
theorem cb_encl_17_4 :
    Encl (cb ((17 / 4 : ℚ) : ℝ))
      (2 * (3.6269331496 *
        (585 / 256)) *
        (0.9238795325112868))⁻¹
      (2 * (3.6233998446 *
        (585 / 256)) *
        (0.9238795325112867))⁻¹ := by
  have hG : Real.Gamma ((17 / 4 : ℚ) : ℝ) =
      Real.Gamma (1 / 4) *
        ((585 / 256 : ℚ) : ℝ) := by
    rw [show ((17 / 4 : ℚ) : ℝ) = (1 / 4) + ((4 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((17 / 4 : ℚ) : ℝ) / 2) = Real.cos (Real.pi / 8) := by
    rw [show Real.pi * ((17 / 4 : ℚ) : ℝ) / 2 = Real.pi * ((68 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((68 : ℤ) % 64 : ℤ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 4 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((17 / 4 : ℚ) : ℝ) / 2))
      (0.9238795325112867) (0.9238795325112868) := by
    rw [hC]
    exact cos_pi_div_eight_encl
  exact cb_encl_of_pos hG gamma_one_div_four_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(9/2)`, from `Γ(9/2) = Γ(1/2) P` and `cos (π b / 2) = cos (pi / 4)`. -/
theorem cb_encl_9_2 :
    Encl (cb ((9 / 2 : ℚ) : ℝ))
      (2 * (1.7724539486260285 *
        (105 / 16)) *
        (0.70710678118654755))⁻¹
      (2 * (1.7724536665312298 *
        (105 / 16)) *
        (0.7071067811865475))⁻¹ := by
  have hG : Real.Gamma ((9 / 2 : ℚ) : ℝ) =
      Real.Gamma (1 / 2) *
        ((105 / 16 : ℚ) : ℝ) := by
    rw [show ((9 / 2 : ℚ) : ℝ) = (1 / 2) + ((4 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((9 / 2 : ℚ) : ℝ) / 2) = Real.cos (Real.pi / 4) := by
    rw [show Real.pi * ((9 / 2 : ℚ) : ℝ) / 2 = Real.pi * ((72 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((72 : ℤ) % 64 : ℤ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 8 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((9 / 2 : ℚ) : ℝ) / 2))
      (0.7071067811865475) (0.70710678118654755) := by
    rw [hC]
    exact cos_pi_div_four_encl
  exact cb_encl_of_pos hG gamma_one_half_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(19/4)`, from `Γ(19/4) = Γ(3/4) P` and `cos (π b / 2) = sin (pi / 8)`. -/
theorem cb_encl_19_4 :
    Encl (cb ((19 / 4 : ℚ) : ℝ))
      (2 * ((3.141593 * 1.4142135623730951 / 3.6233998446) *
        (3465 / 256)) *
        (0.3826834323650898))⁻¹
      (2 * ((3.141592 * 1.414213562373095 / 3.6269331496) *
        (3465 / 256)) *
        (0.38268343236508975))⁻¹ := by
  have hG : Real.Gamma ((19 / 4 : ℚ) : ℝ) =
      Real.Gamma (3 / 4) *
        ((3465 / 256 : ℚ) : ℝ) := by
    rw [show ((19 / 4 : ℚ) : ℝ) = (3 / 4) + ((4 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((19 / 4 : ℚ) : ℝ) / 2) = Real.sin (Real.pi / 8) := by
    rw [show Real.pi * ((19 / 4 : ℚ) : ℝ) / 2 = Real.pi * ((76 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((76 : ℤ) % 64 : ℤ) : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 12 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((19 / 4 : ℚ) : ℝ) / 2))
      (0.38268343236508975) (0.3826834323650898) := by
    rw [hC]
    exact sin_pi_div_eight_encl
  exact cb_encl_of_pos hG gamma_three_div_four_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(39/8)`, from `Γ(39/8) = Γ(7/8) P` and `cos (π b / 2) = sin (pi / 16)`. -/
theorem cb_encl_39_8 :
    Encl (cb ((39 / 8 : ℚ) : ℝ))
      (2 * ((3.141593 / (0.38268343236508975 * 7.5318743068)) *
        (74865 / 4096)) *
        (0.19509032201612835))⁻¹
      (2 * ((3.141592 / (0.3826834323650898 * 7.5355457101)) *
        (74865 / 4096)) *
        (0.1950903220161282))⁻¹ := by
  have hG : Real.Gamma ((39 / 8 : ℚ) : ℝ) =
      Real.Gamma (7 / 8) *
        ((74865 / 4096 : ℚ) : ℝ) := by
    rw [show ((39 / 8 : ℚ) : ℝ) = (7 / 8) + ((4 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((39 / 8 : ℚ) : ℝ) / 2) = Real.sin (Real.pi / 16) := by
    rw [show Real.pi * ((39 / 8 : ℚ) : ℝ) / 2 = Real.pi * ((78 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((78 : ℤ) % 64 : ℤ) : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 14 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((39 / 8 : ℚ) : ℝ) / 2))
      (0.1950903220161282) (0.19509032201612835) := by
    rw [hC]
    exact sin_pi_div_sixteen_encl
  exact cb_encl_of_pos hG gamma_seven_div_eight_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(79/16)`, from `Γ(79/16) = Γ(15/16) P` and `cos (π b / 2) = sin (pi / 32)`. -/
theorem cb_encl_79_16 :
    Encl (cb ((79 / 16 : ℚ) : ℝ))
      (2 * ((3.141593 / (0.1950903220161282 * 15.4792747642)) *
        (1376865 / 65536)) *
        (0.09801714032956075))⁻¹
      (2 * ((3.141592 / (0.19509032201612835 * 15.4830469818)) *
        (1376865 / 65536)) *
        (0.09801714032956045))⁻¹ := by
  have hG : Real.Gamma ((79 / 16 : ℚ) : ℝ) =
      Real.Gamma (15 / 16) *
        ((1376865 / 65536 : ℚ) : ℝ) := by
    rw [show ((79 / 16 : ℚ) : ℝ) = (15 / 16) + ((4 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((79 / 16 : ℚ) : ℝ) / 2) = Real.sin (Real.pi / 32) := by
    rw [show Real.pi * ((79 / 16 : ℚ) : ℝ) / 2 = Real.pi * ((79 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((79 : ℤ) % 64 : ℤ) : ℝ) = ((15 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 15 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((79 / 16 : ℚ) : ℝ) / 2))
      (0.09801714032956045) (0.09801714032956075) := by
    rw [hC]
    exact sin_pi_div_thirtytwo_encl
  exact cb_encl_of_pos hG gamma_fifteen_div_sixteen_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(81/16)`, from `Γ(81/16) = Γ(1/16) P` and `cos (π b / 2) = -sin (pi / 32)`. -/
theorem cb_encl_81_16 :
    Encl (cb ((81 / 16 : ℚ) : ℝ))
      (2 * (15.4792747642 *
        (1786785 / 1048576)) *
        (-0.09801714032956045))⁻¹
      (2 * (15.4830469818 *
        (1786785 / 1048576)) *
        (-0.09801714032956075))⁻¹ := by
  have hG : Real.Gamma ((81 / 16 : ℚ) : ℝ) =
      Real.Gamma (1 / 16) *
        ((1786785 / 1048576 : ℚ) : ℝ) := by
    rw [show ((81 / 16 : ℚ) : ℝ) = (1 / 16) + ((5 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((81 / 16 : ℚ) : ℝ) / 2) = -Real.sin (Real.pi / 32) := by
    rw [show Real.pi * ((81 / 16 : ℚ) : ℝ) / 2 = Real.pi * ((81 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((81 : ℤ) % 64 : ℤ) : ℝ) = ((17 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 17 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((81 / 16 : ℚ) : ℝ) / 2))
      (-0.09801714032956075) (-0.09801714032956045) := by
    rw [hC]
    exact sin_pi_div_thirtytwo_encl.neg
  exact cb_encl_of_neg hG gamma_one_div_sixteen_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(271/16)`, from `Γ(271/16) = Γ(15/16) P` and `cos (π b / 2) = sin (pi / 32)`. -/
theorem cb_encl_271_16 :
    Encl (cb ((271 / 16 : ℚ) : ℝ))
      (2 * ((3.141593 / (0.1950903220161282 * 15.4792747642)) *
        (311448772974012393334492943690625 / 18446744073709551616)) *
        (0.09801714032956075))⁻¹
      (2 * ((3.141592 / (0.19509032201612835 * 15.4830469818)) *
        (311448772974012393334492943690625 / 18446744073709551616)) *
        (0.09801714032956045))⁻¹ := by
  have hG : Real.Gamma ((271 / 16 : ℚ) : ℝ) =
      Real.Gamma (15 / 16) *
        ((311448772974012393334492943690625 / 18446744073709551616 : ℚ) : ℝ) := by
    rw [show ((271 / 16 : ℚ) : ℝ) = (15 / 16) + ((16 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((271 / 16 : ℚ) : ℝ) / 2) = Real.sin (Real.pi / 32) := by
    rw [show Real.pi * ((271 / 16 : ℚ) : ℝ) / 2 = Real.pi * ((271 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((271 : ℤ) % 64 : ℤ) : ℝ) = ((15 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 15 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((271 / 16 : ℚ) : ℝ) / 2))
      (0.09801714032956045) (0.09801714032956075) := by
    rw [hC]
    exact sin_pi_div_thirtytwo_encl
  exact cb_encl_of_pos hG gamma_fifteen_div_sixteen_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(273/16)`, from `Γ(273/16) = Γ(1/16) P` and `cos (π b / 2) = -sin (pi / 32)`. -/
theorem cb_encl_273_16 :
    Encl (cb ((273 / 16 : ℚ) : ℝ))
      (2 * (15.4792747642 *
        (475335913967856663068053412330625 / 295147905179352825856)) *
        (-0.09801714032956045))⁻¹
      (2 * (15.4830469818 *
        (475335913967856663068053412330625 / 295147905179352825856)) *
        (-0.09801714032956075))⁻¹ := by
  have hG : Real.Gamma ((273 / 16 : ℚ) : ℝ) =
      Real.Gamma (1 / 16) *
        ((475335913967856663068053412330625 / 295147905179352825856 : ℚ) : ℝ) := by
    rw [show ((273 / 16 : ℚ) : ℝ) = (1 / 16) + ((17 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((273 / 16 : ℚ) : ℝ) / 2) = -Real.sin (Real.pi / 32) := by
    rw [show Real.pi * ((273 / 16 : ℚ) : ℝ) / 2 = Real.pi * ((273 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((273 : ℤ) % 64 : ℤ) : ℝ) = ((17 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 17 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((273 / 16 : ℚ) : ℝ) / 2))
      (-0.09801714032956075) (-0.09801714032956045) := by
    rw [hC]
    exact sin_pi_div_thirtytwo_encl.neg
  exact cb_encl_of_neg hG gamma_one_div_sixteen_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(137/8)`, from `Γ(137/8) = Γ(1/8) P` and `cos (π b / 2) = -sin (pi / 16)`. -/
theorem cb_encl_137_8 :
    Encl (cb ((137 / 8 : ℚ) : ℝ))
      (2 * (7.5318743068 *
        (8882310923828665183606370625 / 2251799813685248)) *
        (-0.1950903220161282))⁻¹
      (2 * (7.5355457101 *
        (8882310923828665183606370625 / 2251799813685248)) *
        (-0.19509032201612835))⁻¹ := by
  have hG : Real.Gamma ((137 / 8 : ℚ) : ℝ) =
      Real.Gamma (1 / 8) *
        ((8882310923828665183606370625 / 2251799813685248 : ℚ) : ℝ) := by
    rw [show ((137 / 8 : ℚ) : ℝ) = (1 / 8) + ((17 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((137 / 8 : ℚ) : ℝ) / 2) = -Real.sin (Real.pi / 16) := by
    rw [show Real.pi * ((137 / 8 : ℚ) : ℝ) / 2 = Real.pi * ((274 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((274 : ℤ) % 64 : ℤ) : ℝ) = ((18 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 18 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((137 / 8 : ℚ) : ℝ) / 2))
      (-0.19509032201612835) (-0.1950903220161282) := by
    rw [hC]
    exact sin_pi_div_sixteen_encl.neg
  exact cb_encl_of_neg hG gamma_one_div_eight_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(69/4)`, from `Γ(69/4) = Γ(1/4) P` and `cos (π b / 2) = -sin (pi / 8)`. -/
theorem cb_encl_69_4 :
    Encl (cb ((69 / 4 : ℚ) : ℝ))
      (2 * (3.6233998446 *
        (200200021673987500790625 / 17179869184)) *
        (-0.38268343236508975))⁻¹
      (2 * (3.6269331496 *
        (200200021673987500790625 / 17179869184)) *
        (-0.3826834323650898))⁻¹ := by
  have hG : Real.Gamma ((69 / 4 : ℚ) : ℝ) =
      Real.Gamma (1 / 4) *
        ((200200021673987500790625 / 17179869184 : ℚ) : ℝ) := by
    rw [show ((69 / 4 : ℚ) : ℝ) = (1 / 4) + ((17 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((69 / 4 : ℚ) : ℝ) / 2) = -Real.sin (Real.pi / 8) := by
    rw [show Real.pi * ((69 / 4 : ℚ) : ℝ) / 2 = Real.pi * ((276 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((276 : ℤ) % 64 : ℤ) : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 20 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((69 / 4 : ℚ) : ℝ) / 2))
      (-0.3826834323650898) (-0.38268343236508975) := by
    rw [hC]
    exact sin_pi_div_eight_encl.neg
  exact cb_encl_of_neg hG gamma_one_div_four_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(35/2)`, from `Γ(35/2) = Γ(1/2) P` and `cos (π b / 2) = -cos (pi / 4)`. -/
theorem cb_encl_35_2 :
    Encl (cb ((35 / 2 : ℚ) : ℝ))
      (2 * (1.7724536665312298 *
        (6332659870762850625 / 131072)) *
        (-0.7071067811865475))⁻¹
      (2 * (1.7724539486260285 *
        (6332659870762850625 / 131072)) *
        (-0.70710678118654755))⁻¹ := by
  have hG : Real.Gamma ((35 / 2 : ℚ) : ℝ) =
      Real.Gamma (1 / 2) *
        ((6332659870762850625 / 131072 : ℚ) : ℝ) := by
    rw [show ((35 / 2 : ℚ) : ℝ) = (1 / 2) + ((17 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((35 / 2 : ℚ) : ℝ) / 2) = -Real.cos (Real.pi / 4) := by
    rw [show Real.pi * ((35 / 2 : ℚ) : ℝ) / 2 = Real.pi * ((280 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((280 : ℤ) % 64 : ℤ) : ℝ) = ((24 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 24 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((35 / 2 : ℚ) : ℝ) / 2))
      (-0.70710678118654755) (-0.7071067811865475) := by
    rw [hC]
    exact cos_pi_div_four_encl.neg
  exact cb_encl_of_neg hG gamma_one_half_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(71/4)`, from `Γ(71/4) = Γ(3/4) P` and `cos (π b / 2) = -cos (pi / 8)`. -/
theorem cb_encl_71_4 :
    Encl (cb ((71 / 4 : ℚ) : ℝ))
      (2 * ((3.141592 * 1.414213562373095 / 3.6269331496) *
        (2442358029135994033939875 / 17179869184)) *
        (-0.9238795325112867))⁻¹
      (2 * ((3.141593 * 1.4142135623730951 / 3.6233998446) *
        (2442358029135994033939875 / 17179869184)) *
        (-0.9238795325112868))⁻¹ := by
  have hG : Real.Gamma ((71 / 4 : ℚ) : ℝ) =
      Real.Gamma (3 / 4) *
        ((2442358029135994033939875 / 17179869184 : ℚ) : ℝ) := by
    rw [show ((71 / 4 : ℚ) : ℝ) = (3 / 4) + ((17 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((71 / 4 : ℚ) : ℝ) / 2) = -Real.cos (Real.pi / 8) := by
    rw [show Real.pi * ((71 / 4 : ℚ) : ℝ) / 2 = Real.pi * ((284 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((284 : ℤ) % 64 : ℤ) : ℝ) = ((28 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 28 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((71 / 4 : ℚ) : ℝ) / 2))
      (-0.9238795325112868) (-0.9238795325112867) := by
    rw [hC]
    exact cos_pi_div_eight_encl.neg
  exact cb_encl_of_neg hG gamma_three_div_four_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(18)`, from `Γ(18) = Γ(1) P` and `cos (π b / 2) = -1`. -/
theorem cb_encl_18 :
    Encl (cb ((18 : ℚ) : ℝ))
      (2 * (1 *
        (355687428096000)) *
        (-1))⁻¹
      (2 * (1 *
        (355687428096000)) *
        (-1))⁻¹ := by
  have hG : Real.Gamma ((18 : ℚ) : ℝ) =
      Real.Gamma 1 *
        ((355687428096000 : ℚ) : ℝ) := by
    rw [show ((18 : ℚ) : ℝ) = 1 + ((17 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((18 : ℚ) : ℝ) / 2) = -1 := by
    rw [show Real.pi * ((18 : ℚ) : ℝ) / 2 = Real.pi * ((288 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((288 : ℤ) % 64 : ℤ) : ℝ) = ((32 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 32 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((18 : ℚ) : ℝ) / 2))
      (-1) (-1) := by
    rw [hC]
    exact Encl.of_eq' (by norm_num)
  exact cb_encl_of_neg hG gamma_one_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(73/4)`, from `Γ(73/4) = Γ(1/4) P` and `cos (π b / 2) = -cos (pi / 8)`. -/
theorem cb_encl_73_4 :
    Encl (cb ((73 / 4 : ℚ) : ℝ))
      (2 * (3.6233998446 *
        (13813801495505137554553125 / 68719476736)) *
        (-0.9238795325112867))⁻¹
      (2 * (3.6269331496 *
        (13813801495505137554553125 / 68719476736)) *
        (-0.9238795325112868))⁻¹ := by
  have hG : Real.Gamma ((73 / 4 : ℚ) : ℝ) =
      Real.Gamma (1 / 4) *
        ((13813801495505137554553125 / 68719476736 : ℚ) : ℝ) := by
    rw [show ((73 / 4 : ℚ) : ℝ) = (1 / 4) + ((18 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((73 / 4 : ℚ) : ℝ) / 2) = -Real.cos (Real.pi / 8) := by
    rw [show Real.pi * ((73 / 4 : ℚ) : ℝ) / 2 = Real.pi * ((292 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((292 : ℤ) % 64 : ℤ) : ℝ) = ((36 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 36 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((73 / 4 : ℚ) : ℝ) / 2))
      (-0.9238795325112868) (-0.9238795325112867) := by
    rw [hC]
    exact cos_pi_div_eight_encl.neg
  exact cb_encl_of_neg hG gamma_one_div_four_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(37/2)`, from `Γ(37/2) = Γ(1/2) P` and `cos (π b / 2) = -cos (pi / 4)`. -/
theorem cb_encl_37_2 :
    Encl (cb ((37 / 2 : ℚ) : ℝ))
      (2 * (1.7724536665312298 *
        (221643095476699771875 / 262144)) *
        (-0.7071067811865475))⁻¹
      (2 * (1.7724539486260285 *
        (221643095476699771875 / 262144)) *
        (-0.70710678118654755))⁻¹ := by
  have hG : Real.Gamma ((37 / 2 : ℚ) : ℝ) =
      Real.Gamma (1 / 2) *
        ((221643095476699771875 / 262144 : ℚ) : ℝ) := by
    rw [show ((37 / 2 : ℚ) : ℝ) = (1 / 2) + ((18 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((37 / 2 : ℚ) : ℝ) / 2) = -Real.cos (Real.pi / 4) := by
    rw [show Real.pi * ((37 / 2 : ℚ) : ℝ) / 2 = Real.pi * ((296 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((296 : ℤ) % 64 : ℤ) : ℝ) = ((40 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 40 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((37 / 2 : ℚ) : ℝ) / 2))
      (-0.70710678118654755) (-0.7071067811865475) := by
    rw [hC]
    exact cos_pi_div_four_encl.neg
  exact cb_encl_of_neg hG gamma_one_half_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(75/4)`, from `Γ(75/4) = Γ(3/4) P` and `cos (π b / 2) = -sin (pi / 8)`. -/
theorem cb_encl_75_4 :
    Encl (cb ((75 / 4 : ℚ) : ℝ))
      (2 * ((3.141592 * 1.414213562373095 / 3.6269331496) *
        (173407420068655576409731125 / 68719476736)) *
        (-0.38268343236508975))⁻¹
      (2 * ((3.141593 * 1.4142135623730951 / 3.6233998446) *
        (173407420068655576409731125 / 68719476736)) *
        (-0.3826834323650898))⁻¹ := by
  have hG : Real.Gamma ((75 / 4 : ℚ) : ℝ) =
      Real.Gamma (3 / 4) *
        ((173407420068655576409731125 / 68719476736 : ℚ) : ℝ) := by
    rw [show ((75 / 4 : ℚ) : ℝ) = (3 / 4) + ((18 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((75 / 4 : ℚ) : ℝ) / 2) = -Real.sin (Real.pi / 8) := by
    rw [show Real.pi * ((75 / 4 : ℚ) : ℝ) / 2 = Real.pi * ((300 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((300 : ℤ) % 64 : ℤ) : ℝ) = ((44 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 44 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((75 / 4 : ℚ) : ℝ) / 2))
      (-0.3826834323650898) (-0.38268343236508975) := by
    rw [hC]
    exact sin_pi_div_eight_encl.neg
  exact cb_encl_of_neg hG gamma_three_div_four_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(151/8)`, from `Γ(151/8) = Γ(7/8) P` and `cos (π b / 2) = -sin (pi / 16)`. -/
theorem cb_encl_151_8 :
    Encl (cb ((151 / 8 : ℚ) : ℝ))
      (2 * ((3.141592 / (0.3826834323650898 * 7.5355457101)) *
        (73528130272043384691139436675625 / 18014398509481984)) *
        (-0.1950903220161282))⁻¹
      (2 * ((3.141593 / (0.38268343236508975 * 7.5318743068)) *
        (73528130272043384691139436675625 / 18014398509481984)) *
        (-0.19509032201612835))⁻¹ := by
  have hG : Real.Gamma ((151 / 8 : ℚ) : ℝ) =
      Real.Gamma (7 / 8) *
        ((73528130272043384691139436675625 / 18014398509481984 : ℚ) : ℝ) := by
    rw [show ((151 / 8 : ℚ) : ℝ) = (7 / 8) + ((18 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((151 / 8 : ℚ) : ℝ) / 2) = -Real.sin (Real.pi / 16) := by
    rw [show Real.pi * ((151 / 8 : ℚ) : ℝ) / 2 = Real.pi * ((302 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((302 : ℤ) % 64 : ℤ) : ℝ) = ((46 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 46 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((151 / 8 : ℚ) : ℝ) / 2))
      (-0.19509032201612835) (-0.1950903220161282) := by
    rw [hC]
    exact sin_pi_div_sixteen_encl.neg
  exact cb_encl_of_neg hG gamma_seven_div_eight_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

/-- `c(153/8)`, from `Γ(153/8) = Γ(1/8) P` and `cos (π b / 2) = sin (pi / 16)`. -/
theorem cb_encl_153_8 :
    Encl (cb ((153 / 8 : ℚ) : ℝ))
      (2 * (7.5355457101 *
        (176447106501856433872340552465625 / 144115188075855872)) *
        (0.19509032201612835))⁻¹
      (2 * (7.5318743068 *
        (176447106501856433872340552465625 / 144115188075855872)) *
        (0.1950903220161282))⁻¹ := by
  have hG : Real.Gamma ((153 / 8 : ℚ) : ℝ) =
      Real.Gamma (1 / 8) *
        ((176447106501856433872340552465625 / 144115188075855872 : ℚ) : ℝ) := by
    rw [show ((153 / 8 : ℚ) : ℝ) = (1 / 8) + ((19 : ℕ) : ℝ) by norm_num,
      gamma_add_nat_eq _ (by norm_num)]
    congr 1
    norm_num [Finset.prod_range_succ]
  have hC : Real.cos (Real.pi * ((153 / 8 : ℚ) : ℝ) / 2) = Real.sin (Real.pi / 16) := by
    rw [show Real.pi * ((153 / 8 : ℚ) : ℝ) / 2 = Real.pi * ((306 : ℤ) : ℝ) / 32 by
        push_cast; ring,
      cos_pi_mul_div_thirtytwo_periodic,
      show (((306 : ℤ) % 64 : ℤ) : ℝ) = ((50 : ℕ) : ℝ) by norm_num,
      cos_pi_mul_div_thirtytwo_eq 50 (by norm_num)]
    rfl
  have hCe : Encl (Real.cos (Real.pi * ((153 / 8 : ℚ) : ℝ) / 2))
      (0.1950903220161282) (0.19509032201612835) := by
    rw [hC]
    exact sin_pi_div_sixteen_encl
  exact cb_encl_of_pos hG gamma_one_div_eight_encl (by norm_num) (by norm_num) hCe
    (by norm_num)

end HomSob
end RiemannMasullo
