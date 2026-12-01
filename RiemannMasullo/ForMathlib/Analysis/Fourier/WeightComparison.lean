module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Comparison of power weights on the line

Elementary comparisons between the weights `(η² + τ²)^σ` and `|τ|^{2σ}`, and between the
integrals `∫ g |τ|^t` for different orders `t`. Everything here is about real functions.

* `finiteGap_weight_le`, `finiteGap_integral_le`: for `0 < η ≤ 1` and `-1 ≤ δ ≤ 1`,
  `(η² + τ²)^{2+δ} ≤ |τ|^{2(2+δ)} + (2 + δ) 2^{max δ 0} η² (2 + τ⁴)`, pointwise and integrated
  against `‖U τ‖²`.
* `finiteGap_inv_weight_le`, `finiteGap_integral_inv_le`: `τ⁴ / (η² + τ²)^{2+δ} ≤ |τ|^{-2δ}`.
* `integral_mul_abs_rpow_le_chord`: `t ↦ ∫ g |τ|^t` lies below its chords (convexity in the
  order), with the forms `integral_pair_le_max` and `integral_mul_abs_rpow_le_max`.
* `integral_mul_abs_rpow_le_holder`: `t ↦ ∫ g |τ|^t` is log-convex (Hölder), with the
  corollaries `integral_mul_abs_rpow_two_mul_le_holder` and
  `integral_mul_abs_rpow_neg_two_mul_le_holder` between the orders `0` and `±2`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set

namespace RiemannMasullo

/-! ## Pointwise facts -/

/-- Off the origin, almost every point of the line. -/
private lemma ae_ne_zero_real : ∀ᵐ τ : ℝ, τ ≠ 0 := by
  rw [ae_iff]; simp

/-- Weighted AM-GM for powers of one positive number:
`x^{w₁ a + w₂ b} ≤ w₁ x^a + w₂ x^b`. -/
private lemma rpow_wmean_le {x : ℝ} (hx : 0 < x) {w₁ w₂ : ℝ} (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (a b : ℝ) :
    x ^ (w₁ * a + w₂ * b) ≤ w₁ * x ^ a + w₂ * x ^ b := by
  have := Real.geom_mean_le_arith_mean2_weighted h1 h2 (Real.rpow_nonneg hx.le a)
    (Real.rpow_nonneg hx.le b) hw
  rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx] at this
  convert this using 2; ring

/-! ## Finite gaps -/

/-- The finite-gap weight bound: for `0 < η ≤ 1`, `-1 ≤ δ ≤ 1` and every `τ`,
`(η² + τ²)^{2+δ} ≤ |τ|^{2(2+δ)} + (2 + δ) 2^{max δ 0} η² (2 + τ⁴)`. -/
theorem finiteGap_weight_le {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : -1 ≤ δ) (hδ1 : δ ≤ 1)
    (τ : ℝ) :
    (η ^ 2 + τ ^ 2) ^ (2 + δ) ≤
      |τ| ^ (2 * (2 + δ)) + (2 + δ) * 2 ^ max δ 0 * η ^ 2 * (2 + τ ^ 4) := by
  set σ := 2 + δ with hσ
  have hB : 0 < η ^ 2 + τ ^ 2 := by positivity
  have hA : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hAσ : |τ| ^ (2 * σ) = (τ ^ 2) ^ σ := by
    rw [Real.rpow_mul (abs_nonneg τ), Real.rpow_two, sq_abs]
  -- Bernoulli's inequality: `B^σ - σ η² B^{σ-1} ≤ A^σ` with `A = τ²`, `B = η² + τ²`.
  have hbern : (η ^ 2 + τ ^ 2) ^ σ - σ * η ^ 2 * (η ^ 2 + τ ^ 2) ^ (σ - 1) ≤ (τ ^ 2) ^ σ := by
    have hs : -1 ≤ -(η ^ 2) / (η ^ 2 + τ ^ 2) := by
      rw [neg_div, neg_le_neg_iff, div_le_one hB]; linarith
    have h := one_add_mul_self_le_rpow_one_add hs (p := σ) (by linarith)
    have h1 : 1 + -(η ^ 2) / (η ^ 2 + τ ^ 2) = τ ^ 2 / (η ^ 2 + τ ^ 2) := by
      field_simp; ring
    have hBσ : 0 < (η ^ 2 + τ ^ 2) ^ σ := Real.rpow_pos_of_pos hB σ
    rw [h1, Real.div_rpow hA hB.le, le_div_iff₀ hBσ] at h
    rw [Real.rpow_sub_one hB.ne']
    calc _ = (1 + σ * (-(η ^ 2) / (η ^ 2 + τ ^ 2))) * (η ^ 2 + τ ^ 2) ^ σ := by
            field_simp; ring
      _ ≤ _ := h
  have hp0 : 0 ≤ σ - 1 := by linarith
  have hsum : (η ^ 2) ^ (σ - 1) + (τ ^ 2) ^ (σ - 1) ≤ 2 + τ ^ 4 := by
    have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
    have h1 : (η ^ 2) ^ (σ - 1) ≤ 1 := Real.rpow_le_one (sq_nonneg η) hη2 hp0
    have h2 : (τ ^ 2) ^ (σ - 1) ≤ 1 + τ ^ 4 := by
      rcases le_total (τ ^ 2) 1 with h | h
      · have := Real.rpow_le_one hA h hp0
        have : 0 ≤ τ ^ 4 := by positivity
        linarith
      · have h' : (τ ^ 2) ^ (σ - 1) ≤ (τ ^ 2) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h (by linarith)
        rw [Real.rpow_two, ← pow_mul] at h'
        norm_num at h'
        linarith
    linarith
  have hpow : (η ^ 2 + τ ^ 2) ^ (σ - 1) ≤
      2 ^ max δ 0 * ((η ^ 2) ^ (σ - 1) + (τ ^ 2) ^ (σ - 1)) := by
    rcases le_total δ 0 with hd | hd
    · rw [max_eq_right hd, Real.rpow_zero, one_mul]
      exact Real.rpow_add_le_add_rpow (sq_nonneg η) hA hp0 (by linarith)
    · rw [max_eq_left hd]
      have hp1 : 1 ≤ σ - 1 := by linarith
      have hcv := (convexOn_rpow hp1).2 (mem_Ici.2 (sq_nonneg η)) (mem_Ici.2 hA)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hcv
      have h2 : (2 : ℝ) ^ (σ - 1) = 2 ^ δ * 2 := by
        rw [show σ - 1 = δ + 1 by rw [hσ]; ring, Real.rpow_add (by norm_num), Real.rpow_one]
      calc (η ^ 2 + τ ^ 2) ^ (σ - 1)
          = (2 * (1 / 2 * η ^ 2 + 1 / 2 * τ ^ 2)) ^ (σ - 1) := by ring_nf
        _ = 2 ^ (σ - 1) * (1 / 2 * η ^ 2 + 1 / 2 * τ ^ 2) ^ (σ - 1) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 ^ (σ - 1) * (1 / 2 * (η ^ 2) ^ (σ - 1) + 1 / 2 * (τ ^ 2) ^ (σ - 1)) :=
            mul_le_mul_of_nonneg_left hcv (by positivity)
        _ = _ := by rw [h2]; ring
  have hc : 0 ≤ σ * η ^ 2 := mul_nonneg (by linarith) (sq_nonneg η)
  calc (η ^ 2 + τ ^ 2) ^ σ ≤ (τ ^ 2) ^ σ + σ * η ^ 2 * (η ^ 2 + τ ^ 2) ^ (σ - 1) := by linarith
    _ ≤ (τ ^ 2) ^ σ + σ * η ^ 2 * (2 ^ max δ 0 * (2 + τ ^ 4)) := by
        gcongr
        exact hpow.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by rw [hAσ]; ring

set_option linter.unusedVariables false in
/-- The dual weight bound: `τ⁴ / (η² + τ²)^{2+δ} ≤ |τ|^{-2δ}` for `τ ≠ 0`, `δ ≥ -2`. -/
theorem finiteGap_inv_weight_le {η δ : ℝ} (hη : 0 < η) (hδ : -2 ≤ δ) {τ : ℝ} (hτ : τ ≠ 0) :
    τ ^ 4 / (η ^ 2 + τ ^ 2) ^ (2 + δ) ≤ |τ| ^ (-2 * δ) := by
  have hx : 0 < |τ| := abs_pos.2 hτ
  have hσ : 0 ≤ 2 + δ := by linarith
  have h4 : τ ^ 4 = |τ| ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  have hlow : |τ| ^ (2 * (2 + δ)) ≤ (η ^ 2 + τ ^ 2) ^ (2 + δ) := by
    rw [Real.rpow_mul hx.le, Real.rpow_two, sq_abs]
    exact Real.rpow_le_rpow (sq_nonneg τ) (by nlinarith [sq_nonneg η]) hσ
  have hpos : 0 < |τ| ^ (2 * (2 + δ)) := Real.rpow_pos_of_pos hx _
  calc τ ^ 4 / (η ^ 2 + τ ^ 2) ^ (2 + δ) ≤ τ ^ 4 / |τ| ^ (2 * (2 + δ)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hlow
    _ = |τ| ^ (-2 * δ) := by
        rw [h4, ← Real.rpow_sub hx]; congr 1; ring

-- The right-hand side is parenthesized so that each integral binds separately.
/-- Integrated form of `finiteGap_weight_le`. -/
theorem finiteGap_integral_le {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : -1 ≤ δ) (hδ1 : δ ≤ 1)
    {U : ℝ → ℂ} (hU : AEStronglyMeasurable U)
    (h₁ : Integrable fun τ ↦ ‖U τ‖ ^ 2 * |τ| ^ (2 * (2 + δ)))
    (h₂ : Integrable fun τ ↦ ‖U τ‖ ^ 2 * (2 + τ ^ 4)) :
    Integrable (fun τ ↦ ‖U τ‖ ^ 2 * (η ^ 2 + τ ^ 2) ^ (2 + δ)) ∧
      ∫ τ, ‖U τ‖ ^ 2 * (η ^ 2 + τ ^ 2) ^ (2 + δ) ≤
        (∫ τ, ‖U τ‖ ^ 2 * |τ| ^ (2 * (2 + δ))) +
          (2 + δ) * 2 ^ max δ 0 * η ^ 2 * ∫ τ, ‖U τ‖ ^ 2 * (2 + τ ^ 4) := by
  set C := (2 + δ) * 2 ^ max δ 0 * η ^ 2 with hC
  have hpt : ∀ τ, ‖U τ‖ ^ 2 * (η ^ 2 + τ ^ 2) ^ (2 + δ) ≤
      ‖U τ‖ ^ 2 * |τ| ^ (2 * (2 + δ)) + C * (‖U τ‖ ^ 2 * (2 + τ ^ 4)) := fun τ ↦ by
    have := finiteGap_weight_le hη hη1 hδ hδ1 τ
    calc _ ≤ ‖U τ‖ ^ 2 * (|τ| ^ (2 * (2 + δ)) + C * (2 + τ ^ 4)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hbd := h₁.add (h₂.const_mul C)
  have hmeas : AEStronglyMeasurable fun τ ↦ ‖U τ‖ ^ 2 * (η ^ 2 + τ ^ 2) ^ (2 + δ) :=
    (hU.norm.pow 2).mul (Measurable.aestronglyMeasurable (by fun_prop))
  have hint : Integrable fun τ ↦ ‖U τ‖ ^ 2 * (η ^ 2 + τ ^ 2) ^ (2 + δ) :=
    hbd.mono' hmeas (Filter.Eventually.of_forall fun τ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt τ)
  refine ⟨hint, ?_⟩
  calc _ ≤ ∫ τ, (‖U τ‖ ^ 2 * |τ| ^ (2 * (2 + δ)) + C * (‖U τ‖ ^ 2 * (2 + τ ^ 4))) :=
        integral_mono hint hbd hpt
    _ = _ := by rw [integral_add h₁ (h₂.const_mul C), integral_const_mul]

/-- Integrated form of `finiteGap_inv_weight_le`. -/
theorem finiteGap_integral_inv_le {η δ : ℝ} (hη : 0 < η) (hδ : -2 ≤ δ)
    {U : ℝ → ℂ} (hU : AEStronglyMeasurable U)
    (h : Integrable fun τ ↦ ‖U τ‖ ^ 2 * |τ| ^ (-2 * δ)) :
    Integrable (fun τ ↦ ‖U τ‖ ^ 2 * (τ ^ 4 / (η ^ 2 + τ ^ 2) ^ (2 + δ))) ∧
      ∫ τ, ‖U τ‖ ^ 2 * (τ ^ 4 / (η ^ 2 + τ ^ 2) ^ (2 + δ)) ≤ ∫ τ, ‖U τ‖ ^ 2 * |τ| ^ (-2 * δ) := by
  have hpt : ∀ τ, ‖U τ‖ ^ 2 * (τ ^ 4 / (η ^ 2 + τ ^ 2) ^ (2 + δ)) ≤
      ‖U τ‖ ^ 2 * |τ| ^ (-2 * δ) := fun τ ↦ by
    rcases eq_or_ne τ 0 with rfl | hτ
    · have : (0 : ℝ) ^ 4 / (η ^ 2 + 0 ^ 2) ^ (2 + δ) = 0 := by simp
      rw [this, mul_zero]; positivity
    · exact mul_le_mul_of_nonneg_left (finiteGap_inv_weight_le hη hδ hτ) (by positivity)
  have hmeas : AEStronglyMeasurable fun τ ↦ ‖U τ‖ ^ 2 * (τ ^ 4 / (η ^ 2 + τ ^ 2) ^ (2 + δ)) :=
    (hU.norm.pow 2).mul (Measurable.aestronglyMeasurable (by fun_prop))
  have hint : Integrable fun τ ↦ ‖U τ‖ ^ 2 * (τ ^ 4 / (η ^ 2 + τ ^ 2) ^ (2 + δ)) :=
    h.mono' hmeas (Filter.Eventually.of_forall fun τ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt τ)
  exact ⟨hint, integral_mono hint h hpt⟩

/-! ## Convexity in the order -/

/-- The common core of the convexity and Hölder statements: if `t = w₁ a + w₂ b` is a convex
combination, then `∫ g |τ|^t` is finite and at most `w₁ ∫ g |τ|^a + w₂ ∫ g |τ|^b`. -/
private lemma integral_mul_abs_rpow_le_wmean {g : ℝ → ℝ} (hg : ∀ τ, 0 ≤ g τ)
    (hgm : AEStronglyMeasurable g) {a b t w₁ w₂ : ℝ} (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (ht : t = w₁ * a + w₂ * b)
    (ha : Integrable fun τ ↦ g τ * |τ| ^ a) (hb : Integrable fun τ ↦ g τ * |τ| ^ b) :
    Integrable (fun τ ↦ g τ * |τ| ^ t) ∧
      ∫ τ, g τ * |τ| ^ t ≤ w₁ * (∫ τ, g τ * |τ| ^ a) + w₂ * ∫ τ, g τ * |τ| ^ b := by
  have hae : ∀ᵐ τ : ℝ, g τ * |τ| ^ t ≤ w₁ * (g τ * |τ| ^ a) + w₂ * (g τ * |τ| ^ b) := by
    filter_upwards [ae_ne_zero_real] with τ hτ
    have := rpow_wmean_le (abs_pos.2 hτ) h1 h2 hw a b
    rw [ht]
    calc g τ * |τ| ^ (w₁ * a + w₂ * b) ≤ g τ * (w₁ * |τ| ^ a + w₂ * |τ| ^ b) :=
          mul_le_mul_of_nonneg_left this (hg τ)
      _ = _ := by ring
  have hbd := (ha.const_mul w₁).add (hb.const_mul w₂)
  have hmeas : AEStronglyMeasurable fun τ ↦ g τ * |τ| ^ t :=
    hgm.mul (Measurable.aestronglyMeasurable (by fun_prop))
  have hint : Integrable fun τ ↦ g τ * |τ| ^ t :=
    hbd.mono' hmeas (by
      filter_upwards [hae] with τ hτ
      rw [Real.norm_of_nonneg (mul_nonneg (hg τ) (Real.rpow_nonneg (abs_nonneg τ) _))]
      exact hτ)
  refine ⟨hint, ?_⟩
  calc ∫ τ, g τ * |τ| ^ t ≤ ∫ τ, (w₁ * (g τ * |τ| ^ a) + w₂ * (g τ * |τ| ^ b)) :=
        integral_mono_ae hint hbd hae
    _ = _ := by rw [integral_add (ha.const_mul w₁) (hb.const_mul w₂), integral_const_mul,
          integral_const_mul]

-- The right-hand side is parenthesized so that each integral binds separately.
/-- Convexity of `t ↦ ∫ g |τ|^t`: for `a ≤ t ≤ b` and `g ≥ 0`, with the two end integrals
finite, the middle one is finite and below the chord. -/
theorem integral_mul_abs_rpow_le_chord {g : ℝ → ℝ} (hg : ∀ τ, 0 ≤ g τ)
    (hgm : AEStronglyMeasurable g) {a b t : ℝ} (hab : a < b) (hat : a ≤ t) (htb : t ≤ b)
    (ha : Integrable fun τ ↦ g τ * |τ| ^ a) (hb : Integrable fun τ ↦ g τ * |τ| ^ b) :
    Integrable (fun τ ↦ g τ * |τ| ^ t) ∧
      ∫ τ, g τ * |τ| ^ t ≤
        (b - t) / (b - a) * (∫ τ, g τ * |τ| ^ a) + (t - a) / (b - a) * ∫ τ, g τ * |τ| ^ b := by
  have hba : 0 < b - a := by linarith
  refine integral_mul_abs_rpow_le_wmean hg hgm (div_nonneg (by linarith) hba.le)
    (div_nonneg (by linarith) hba.le) ?_ ?_ ha hb
  · field_simp; ring
  · field_simp; ring

-- The right-hand side is parenthesized so that each integral binds separately.
/-- The form the certificate uses: two weights of opposite exponent sign and a constant. For
`δa ≤ δ ≤ δb`, `P δ = ∫ gP |τ|^{-2δ}`, `R δ = ∫ gR |τ|^{2δ}`:
`P δ - 2B + R δ ≤ max (P δa - 2B + R δa) (P δb - 2B + R δb)`. -/
theorem integral_pair_le_max {gP gR : ℝ → ℝ} (hP : ∀ τ, 0 ≤ gP τ) (hR : ∀ τ, 0 ≤ gR τ)
    (hPm : AEStronglyMeasurable gP) (hRm : AEStronglyMeasurable gR)
    {δa δb δ : ℝ} (hab : δa < δb) (h1 : δa ≤ δ) (h2 : δ ≤ δb) (B : ℝ)
    (hPa : Integrable fun τ ↦ gP τ * |τ| ^ (-2 * δa))
    (hPb : Integrable fun τ ↦ gP τ * |τ| ^ (-2 * δb))
    (hRa : Integrable fun τ ↦ gR τ * |τ| ^ (2 * δa))
    (hRb : Integrable fun τ ↦ gR τ * |τ| ^ (2 * δb)) :
    (Integrable fun τ ↦ gP τ * |τ| ^ (-2 * δ)) ∧ (Integrable fun τ ↦ gR τ * |τ| ^ (2 * δ)) ∧
      (∫ τ, gP τ * |τ| ^ (-2 * δ)) - 2 * B + ∫ τ, gR τ * |τ| ^ (2 * δ) ≤
        max ((∫ τ, gP τ * |τ| ^ (-2 * δa)) - 2 * B + ∫ τ, gR τ * |τ| ^ (2 * δa))
            ((∫ τ, gP τ * |τ| ^ (-2 * δb)) - 2 * B + ∫ τ, gR τ * |τ| ^ (2 * δb)) := by
  have hd : 0 < δb - δa := by linarith
  set l := (δb - δ) / (δb - δa) with hl
  set m := (δ - δa) / (δb - δa) with hm
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hm0 : 0 ≤ m := div_nonneg (by linarith) hd.le
  have hlm : l + m = 1 := by rw [hl, hm]; field_simp; ring
  obtain ⟨hPi, hPle⟩ := integral_mul_abs_rpow_le_wmean hP hPm hl0 hm0 hlm
    (a := -2 * δa) (b := -2 * δb) (t := -2 * δ) (by rw [hl, hm]; field_simp; ring) hPa hPb
  obtain ⟨hRi, hRle⟩ := integral_mul_abs_rpow_le_wmean hR hRm hl0 hm0 hlm
    (a := 2 * δa) (b := 2 * δb) (t := 2 * δ) (by rw [hl, hm]; field_simp; ring) hRa hRb
  refine ⟨hPi, hRi, ?_⟩
  set Pa := ∫ τ, gP τ * |τ| ^ (-2 * δa)
  set Pb := ∫ τ, gP τ * |τ| ^ (-2 * δb)
  set Ra := ∫ τ, gR τ * |τ| ^ (2 * δa)
  set Rb := ∫ τ, gR τ * |τ| ^ (2 * δb)
  have hB : l * (2 * B) + m * (2 * B) = 2 * B := by rw [← add_mul, hlm, one_mul]
  calc _ ≤ l * (Pa - 2 * B + Ra) + m * (Pb - 2 * B + Rb) := by
        have e : l * (Pa - 2 * B + Ra) + m * (Pb - 2 * B + Rb) =
            l * Pa + m * Pb - (l + m) * (2 * B) + (l * Ra + m * Rb) := by ring
        rw [e, hlm]; linarith
    _ ≤ l * max (Pa - 2 * B + Ra) (Pb - 2 * B + Rb) + m * max (Pa - 2 * B + Ra) (Pb - 2 * B + Rb) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hl0)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hm0)
    _ = _ := by rw [← add_mul, hlm, one_mul]

/-- The one-weight form: `∫ g |τ|^{2δ} ≤ max (∫ g |τ|^{2δa}) (∫ g |τ|^{2δb})`. -/
theorem integral_mul_abs_rpow_le_max {g : ℝ → ℝ} (hg : ∀ τ, 0 ≤ g τ)
    (hgm : AEStronglyMeasurable g) {δa δb δ : ℝ} (hab : δa < δb) (h1 : δa ≤ δ) (h2 : δ ≤ δb)
    (ha : Integrable fun τ ↦ g τ * |τ| ^ (2 * δa))
    (hb : Integrable fun τ ↦ g τ * |τ| ^ (2 * δb)) :
    Integrable (fun τ ↦ g τ * |τ| ^ (2 * δ)) ∧
      ∫ τ, g τ * |τ| ^ (2 * δ) ≤ max (∫ τ, g τ * |τ| ^ (2 * δa)) (∫ τ, g τ * |τ| ^ (2 * δb)) := by
  have hd : 0 < δb - δa := by linarith
  set l := (δb - δ) / (δb - δa) with hl
  set m := (δ - δa) / (δb - δa) with hm
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hm0 : 0 ≤ m := div_nonneg (by linarith) hd.le
  have hlm : l + m = 1 := by rw [hl, hm]; field_simp; ring
  obtain ⟨hi, hle⟩ := integral_mul_abs_rpow_le_wmean hg hgm hl0 hm0 hlm
    (a := 2 * δa) (b := 2 * δb) (t := 2 * δ) (by rw [hl, hm]; field_simp; ring) ha hb
  refine ⟨hi, hle.trans ?_⟩
  calc _ ≤ l * max (∫ τ, g τ * |τ| ^ (2 * δa)) (∫ τ, g τ * |τ| ^ (2 * δb)) +
        m * max (∫ τ, g τ * |τ| ^ (2 * δa)) (∫ τ, g τ * |τ| ^ (2 * δb)) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hl0)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hm0)
    _ = _ := by rw [← add_mul, hlm, one_mul]

/-! ## Hölder interpolation in the order -/

/-- Log-convexity: for `0 ≤ θ ≤ 1` and `g ≥ 0`,
`∫ g |τ|^{(1-θ)a + θb} ≤ (∫ g |τ|^a)^{1-θ} (∫ g |τ|^b)^θ`. -/
theorem integral_mul_abs_rpow_le_holder {g : ℝ → ℝ} (hg : ∀ τ, 0 ≤ g τ)
    (hgm : AEStronglyMeasurable g) {a b θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : Integrable fun τ ↦ g τ * |τ| ^ a) (hb : Integrable fun τ ↦ g τ * |τ| ^ b) :
    Integrable (fun τ ↦ g τ * |τ| ^ ((1 - θ) * a + θ * b)) ∧
      ∫ τ, g τ * |τ| ^ ((1 - θ) * a + θ * b) ≤
        (∫ τ, g τ * |τ| ^ a) ^ (1 - θ) * (∫ τ, g τ * |τ| ^ b) ^ θ := by
  have hθ' : 0 ≤ 1 - θ := by linarith
  obtain ⟨hint, -⟩ := integral_mul_abs_rpow_le_wmean hg hgm hθ' hθ0 (by ring) rfl ha hb
  refine ⟨hint, ?_⟩
  have hfa : ∀ τ, 0 ≤ g τ * |τ| ^ a := fun τ ↦ mul_nonneg (hg τ) (Real.rpow_nonneg (abs_nonneg τ) a)
  have hfb : ∀ τ, 0 ≤ g τ * |τ| ^ b := fun τ ↦ mul_nonneg (hg τ) (Real.rpow_nonneg (abs_nonneg τ) b)
  have hF : (fun τ ↦ g τ * |τ| ^ ((1 - θ) * a + θ * b)) =ᵐ[volume]
      fun τ ↦ (g τ * |τ| ^ a) ^ (1 - θ) * (g τ * |τ| ^ b) ^ θ := by
    filter_upwards [ae_ne_zero_real] with τ hτ
    have hx : 0 < |τ| := abs_pos.2 hτ
    rw [Real.mul_rpow (hg τ) (Real.rpow_nonneg hx.le _),
      Real.mul_rpow (hg τ) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
      ← Real.rpow_mul hx.le]
    calc g τ * |τ| ^ ((1 - θ) * a + θ * b)
        = g τ ^ ((1 - θ) + θ) * (|τ| ^ (a * (1 - θ)) * |τ| ^ (b * θ)) := by
          rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]; congr 2; ring
      _ = _ := by rw [Real.rpow_add' (hg τ) (by norm_num)]; ring
  rw [integral_congr_ae hF]
  have hint' := hint.congr hF
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun τ ↦
      mul_nonneg (Real.rpow_nonneg (hfa τ) _) (Real.rpow_nonneg (hfb τ) _))
      hint'.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfa) ha.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfb) hb.aestronglyMeasurable,
    ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ' (Integrable.lintegral_lt_top ha).ne)
      (ENNReal.rpow_ne_top_of_nonneg hθ0 (Integrable.lintegral_lt_top hb).ne)
  · calc ∫⁻ τ, ENNReal.ofReal ((g τ * |τ| ^ a) ^ (1 - θ) * (g τ * |τ| ^ b) ^ θ)
        = ∫⁻ τ, ENNReal.ofReal (g τ * |τ| ^ a) ^ (1 - θ) *
            ENNReal.ofReal (g τ * |τ| ^ b) ^ θ := by
          refine lintegral_congr fun τ ↦ ?_
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hfa τ) _),
            ENNReal.ofReal_rpow_of_nonneg (hfa τ) hθ', ENNReal.ofReal_rpow_of_nonneg (hfb τ) hθ0]
      _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le ha.aemeasurable.ennreal_ofReal
          hb.aemeasurable.ennreal_ofReal hθ' hθ0 (by ring)

/-- Hölder between the orders `0` and `2`: for `0 ≤ θ ≤ 1` and `g ≥ 0`,
`∫ g |τ|^{2θ} ≤ (∫ g)^{1-θ} (∫ g τ²)^θ`. -/
theorem integral_mul_abs_rpow_two_mul_le_holder {g : ℝ → ℝ} (hg : ∀ τ, 0 ≤ g τ)
    (hgm : AEStronglyMeasurable g) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h0 : Integrable g) (h2 : Integrable fun τ ↦ g τ * τ ^ 2) :
    Integrable (fun τ ↦ g τ * |τ| ^ (2 * θ)) ∧
      ∫ τ, g τ * |τ| ^ (2 * θ) ≤ (∫ τ, g τ) ^ (1 - θ) * (∫ τ, g τ * τ ^ 2) ^ θ := by
  have e0 : (fun τ ↦ g τ * |τ| ^ (0 : ℝ)) = g := by funext τ; simp
  have e2 : (fun τ ↦ g τ * |τ| ^ (2 : ℝ)) = fun τ ↦ g τ * τ ^ 2 := by
    funext τ; rw [Real.rpow_two, sq_abs]
  have ht : (1 - θ) * 0 + θ * 2 = 2 * θ := by ring
  have := integral_mul_abs_rpow_le_holder hg hgm hθ0 hθ1 (a := 0) (b := 2)
    (by rw [e0]; exact h0) (by rw [e2]; exact h2)
  rw [ht, e0, e2] at this
  exact this

/-- Hölder between the orders `0` and `-2`: for `0 ≤ θ ≤ 1` and `g ≥ 0`,
`∫ g |τ|^{-2θ} ≤ (∫ g)^{1-θ} (∫ g |τ|^{-2})^θ`. -/
theorem integral_mul_abs_rpow_neg_two_mul_le_holder {g : ℝ → ℝ} (hg : ∀ τ, 0 ≤ g τ)
    (hgm : AEStronglyMeasurable g) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h0 : Integrable g) (h2 : Integrable fun τ ↦ g τ * |τ| ^ (-2 : ℝ)) :
    Integrable (fun τ ↦ g τ * |τ| ^ (-2 * θ)) ∧
      ∫ τ, g τ * |τ| ^ (-2 * θ) ≤ (∫ τ, g τ) ^ (1 - θ) * (∫ τ, g τ * |τ| ^ (-2 : ℝ)) ^ θ := by
  have e0 : (fun τ ↦ g τ * |τ| ^ (0 : ℝ)) = g := by funext τ; simp
  have ht : (1 - θ) * 0 + θ * (-2) = -2 * θ := by ring
  have := integral_mul_abs_rpow_le_holder hg hgm hθ0 hθ1 (a := 0) (b := -2)
    (by rw [e0]; exact h0) h2
  rw [ht, e0] at this
  exact this

end RiemannMasullo
