module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernelBounds

set_option maxSynthPendingDepth 3

/-! # The adelic side of Theorem 10.4.3.5(2) at width zero and Sobolev order `s = 3`

At width zero and order `s = 3` every zero of the strip still keeps one jet, of order zero,
because `⌈(s - 1)/2⌉ = 1`, and the Riesz vectors of one angular type have Gram matrix
`⟨R_u, R_t⟩ = c k(u - t)` with `k = besselKernel (3/2) = 2|x| K₁(|x|)`. This file proves
`lineThree_flat_core`, the configuration-uniform near-constancy of the Mellin transform `M` of the
test next to a close pair of zeros, and `lineThree_spacing_core`, the bound
`|M'(γ)| ≤ C |γ' - γ|^{1/3}` that follows. `Sec4b_Isolated` derives from them that the open
statement at `α = 0`, `s = 3` implies these bounds. This file does not import `Sec4b_Isolated`.

The argument is that of `Sec4b_LineMid` with logarithms. The competitor `lineMid_lift` and the
dipole bounds `lineMidDipole_ge_far`, `lineMidDipole_ge_near` hold for `s ≤ 3` and are reused.
The two kernel bounds change at the endpoint: `k(0) - k(r) ≤ C₂ r² (1 + log |r|⁻¹)`
(`besselKernel_zero_sub_le_log`) and `k(a) - k(a + h) ≥ c₁ h a log a⁻¹`
(`besselKernel_sub_shift_ge_log`).
- Growth (`lineThree_growth`). For `t` outside the pair at distance `a` from it, the first term
  of `F(t) = ⟨R_t, ũ⟩ + ⟨R_t - R_p, u - ũ⟩` is at least `c₁ a log a⁻¹ / (2 C₂ |h| (1 + log |h|⁻¹))
  - 1`, and the second at most `O(a (1 + log a⁻¹)^{1/2} / (|h| log |h|⁻¹) + 1)`. Their ratio is
  `O((log a⁻¹)^{-1/2})`, so for `A₁ |h| ≤ a ≤ a₀` the second is at most a quarter of the first
  and `|F(t)| ≥ c_G a log a⁻¹ / (|h| log |h|⁻¹)` (`lineThree_growth_arith`).
- Near-constancy (`lineThree_flat_core`): `|M(t) - M(γ)| ≤ C B |h| log |h|⁻¹ / (a log a⁻¹)`.
- The scalar step (`lineThree_scalar`): at `a = |h|^{1/3}` the logarithms cancel,
  `|h| log |h|⁻¹ / (a log a⁻¹) = 3 a²`, and Taylor gives `|M'(γ)| ≤ C |h|^{1/3}`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory NumberField Set
open scoped NNReal ENNReal NumberField.AdeleRing Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## Real-variable steps -/

section Real

/-- `log y⁻¹ > 0` for `0 < y < 1`. -/
theorem lineThree_log_inv_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : 0 < Real.log y⁻¹ := by
  rw [Real.log_inv, neg_pos]
  exact Real.log_neg hy0 hy1

/-- The ratio of `y log y⁻¹` at two points of `(0, 1)` is positive. -/
theorem lineThree_ratio_pos {y z : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hz0 : 0 < z) (hz1 : z < 1) :
    0 < y * Real.log y⁻¹ / (z * Real.log z⁻¹) :=
  div_pos (mul_pos hy0 (lineThree_log_inv_pos hy0 hy1))
    (mul_pos hz0 (lineThree_log_inv_pos hz0 hz1))

/-- The growth of `x log x⁻¹`: for `0 < η ≤ a` with `log a⁻¹ ≥ 1`,
`a log a⁻¹ / (η log η⁻¹) ≥ (a/η)^{1/2} / 2`. With `q = (a/η)^{1/2}` this is
`log a⁻¹ + 2 log q ≤ 2 q log a⁻¹`, from `log q ≤ q - 1`. -/
theorem lineThree_ratio_ge {η a : ℝ} (hη : 0 < η) (hηa : η ≤ a) (ha : 1 ≤ Real.log a⁻¹) :
    Real.sqrt (a / η) / 2 ≤ a * Real.log a⁻¹ / (η * Real.log η⁻¹) := by
  have ha0 : 0 < a := hη.trans_le hηa
  set ya := Real.log a⁻¹ with hya
  set q := Real.sqrt (a / η) with hq
  have hr1 : 1 ≤ a / η := (one_le_div hη).mpr hηa
  have hq1 : 1 ≤ q := by
    rw [hq, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hr1
  have hqsq : q ^ 2 = a / η := Real.sq_sqrt (by positivity)
  have hlogq : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlogr : Real.log (a / η) = 2 * Real.log q := by
    rw [← hqsq, Real.log_pow]
    push_cast
    ring
  have hyη : Real.log η⁻¹ = ya + 2 * Real.log q := by
    rw [hya, ← hlogr, Real.log_inv, Real.log_inv, Real.log_div ha0.ne' hη.ne']
    ring
  have hyη0 : 0 < Real.log η⁻¹ := by
    rw [hyη]
    linarith
  rw [le_div_iff₀ (mul_pos hη hyη0), hyη]
  have ha_eq : a = q ^ 2 * η := by
    rw [hqsq]
    field_simp
  have h1 : ya + 2 * Real.log q ≤ 2 * q * ya := by nlinarith
  have h2 : 0 ≤ q * η / 2 := by positivity
  calc q / 2 * (η * (ya + 2 * Real.log q)) = q * η / 2 * (ya + 2 * Real.log q) := by ring
    _ ≤ q * η / 2 * (2 * q * ya) := mul_le_mul_of_nonneg_left h1 h2
    _ = a * ya := by
        rw [ha_eq]
        ring

/-- The arithmetic of the growth lemma at `s = 3`. There are `A₁ ≥ 1` and `a₁ ∈ (0, 1/2]` with
the following property. If `0 < D ≤ C₂ η² (1 + log η⁻¹)`, `A₁ η ≤ a ≤ a₁`, the leading term
`G ≥ c₁ η a log a⁻¹ / (2D)` and the error `X ≤ K + Q a (1 + log a⁻¹)^{1/2} η / (2D)`, then
`G - X ≥ (c₁ / (8 C₂)) a log a⁻¹ / (η log η⁻¹)`. The error has the same power of `a` as the
signal, and loses to it by the factor `(log a⁻¹)^{-1/2}`, which is small for small `a`. -/
theorem lineThree_growth_arith {c₁ C₂ K Q : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hK : 0 ≤ K)
    (hQ : 0 ≤ Q) :
    ∃ A₁ a₁ : ℝ, 1 ≤ A₁ ∧ 0 < a₁ ∧ a₁ ≤ 1 / 2 ∧ ∀ η a D G X : ℝ, 0 < η → 0 < D →
      D ≤ C₂ * η ^ 2 * (1 + Real.log η⁻¹) → A₁ * η ≤ a → a ≤ a₁ →
      c₁ * η * a * Real.log a⁻¹ / (2 * D) ≤ G →
      X ≤ K + Q * a * Real.sqrt (1 + Real.log a⁻¹) * η / (2 * D) →
      c₁ / (8 * C₂) * (a * Real.log a⁻¹ / (η * Real.log η⁻¹)) ≤ G - X := by
  set M := 16 * C₂ * K / c₁ with hM
  set Y := max 1 (32 * Q ^ 2 / c₁ ^ 2) with hY
  set A₁ := max 1 (4 * M ^ 2) with hA₁
  set a₁ := min (1 / 2) (Real.exp (-Y)) with ha₁
  refine ⟨A₁, a₁, le_max_left _ _, lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _,
    fun η a D G X hη hD hDle hAa ha hG hX ↦ ?_⟩
  have hηa : η ≤ a := (le_mul_of_one_le_left hη.le (le_max_left _ _)).trans hAa
  have ha0 : 0 < a := hη.trans_le hηa
  -- `log a⁻¹ ≥ Y ≥ 1` and `log η⁻¹ ≥ log a⁻¹`
  have hya : Y ≤ Real.log a⁻¹ := by
    rw [Real.log_inv, le_neg]
    exact (Real.log_le_iff_le_exp ha0).mpr (ha.trans (min_le_right _ _))
  have hya1 : 1 ≤ Real.log a⁻¹ := (le_max_left _ _).trans hya
  have hyη : Real.log a⁻¹ ≤ Real.log η⁻¹ := by
    rw [Real.log_inv, Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hη hηa
  have hratio := lineThree_ratio_ge hη hηa hya1
  set ya := Real.log a⁻¹ with hyadef
  set yη := Real.log η⁻¹ with hyηdef
  set ρ := a * ya / (η * yη) with hρ
  set Λ := c₁ * η * a * ya / (2 * D) with hΛ
  have hyη1 : 1 ≤ yη := hya1.trans hyη
  -- (1) the signal is at least `(c₁ / (4 C₂)) ρ`.
  have h2 : c₁ / (4 * C₂) * ρ ≤ Λ := by
    have hD2 : 2 * D ≤ 4 * C₂ * η ^ 2 * yη := by
      have : C₂ * η ^ 2 * (1 + yη) ≤ 2 * C₂ * η ^ 2 * yη := by
        have h0 : 0 ≤ C₂ * η ^ 2 := by positivity
        nlinarith
      linarith
    rw [hρ, hΛ, show c₁ / (4 * C₂) * (a * ya / (η * yη)) =
      c₁ * η * a * ya / (4 * C₂ * η ^ 2 * yη) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD2
  -- (2) the `a`-dependent error is at most `Λ / 4`.
  have h1 : Q * a * Real.sqrt (1 + ya) * η / (2 * D) ≤ Λ / 4 := by
    have hS0 := Real.sqrt_nonneg (1 + ya)
    have hS2 : Real.sqrt (1 + ya) ^ 2 = 1 + ya := Real.sq_sqrt (by linarith)
    have h32 : 32 * Q ^ 2 ≤ c₁ ^ 2 * ya := by
      have : 32 * Q ^ 2 / c₁ ^ 2 ≤ ya := (le_max_right _ _).trans hya
      rw [div_le_iff₀ (by positivity)] at this
      linarith [mul_comm ya (c₁ ^ 2)]
    have hQS : Q * Real.sqrt (1 + ya) ≤ c₁ * ya / 4 := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, hS2]
      nlinarith
    rw [hΛ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hQS (by positivity : 0 ≤ a * η * (2 * D * 4))
    nlinarith
  -- (3) the constant error is at most `Λ / 4`.
  have h3 : K ≤ Λ / 4 := by
    have hM0 : 0 ≤ M := by positivity
    have hsq : Real.sqrt A₁ ≤ Real.sqrt (a / η) :=
      Real.sqrt_le_sqrt ((le_div_iff₀ hη).mpr hAa)
    have h2M : 2 * M ≤ Real.sqrt A₁ := by
      rw [show 2 * M = Real.sqrt ((2 * M) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith [le_max_right 1 (4 * M ^ 2)])
    have hρM : M ≤ ρ := by linarith
    have : 4 * K ≤ c₁ / (4 * C₂) * ρ := by
      calc 4 * K = c₁ / (4 * C₂) * M := by rw [hM]; field_simp; ring
        _ ≤ _ := by gcongr
    linarith
  -- (4) combine.
  have h4 : c₁ / (8 * C₂) * ρ = (c₁ / (4 * C₂) * ρ) / 2 := by
    field_simp
    ring
  rw [h4]
  have hΛG : Λ ≤ G := hG
  linarith

/-- The scalar step at `s = 3`. If `M` has `|M'| ≤ B₁` and `M'` is Lipschitz with constant `B₂`,
and `|M(t) - M(γ)| ≤ K |h| log |h|⁻¹ / (|t - γ| log |t - γ|⁻¹)` for every `t` on the side of `γ`
away from `γ + h` with `A₁ |h| ≤ |t - γ| ≤ a₀`, then `|M'(γ)| ≤ C' |h|^{1/3}`, with `C'` depending
on `K, B₁, B₂, A₁, a₀` only. Take `|t - γ| = |h|^{1/3}`, where the ratio is `3 |h|^{2/3}`, and
Taylor; for large `|h|` use `B₁`. -/
theorem lineThree_scalar {K B₁ B₂ A₁ a₀ : ℝ} (hK : 0 ≤ K) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hA₁ : 0 < A₁) (ha₀ : 0 < a₀) :
    ∃ C' : ℝ, ∀ (M : ℝ → ℂ) (γ h : ℝ), h ≠ 0 → Differentiable ℝ M → (∀ ξ, ‖deriv M ξ‖ ≤ B₁) →
      (∀ a b, ‖deriv M a - deriv M b‖ ≤ B₂ * |a - b|) →
      (∀ t : ℝ, (t - γ) * h ≤ 0 → A₁ * |h| ≤ |t - γ| → |t - γ| ≤ a₀ →
        ‖M t - M γ‖ ≤ K * (|h| * Real.log |h|⁻¹ / (|t - γ| * Real.log |t - γ|⁻¹))) →
      ‖deriv M γ‖ ≤ C' * |h| ^ ((1 : ℝ) / 3) := by
  set θ : ℝ := 1 / 3 with hθ
  have hθ0 : 0 < θ := by norm_num
  set hs := min (min (A₁ ^ (-(3 / 2 : ℝ))) (a₀ ^ (3 : ℝ))) (1 / 2) with hhs
  have hhs0 : 0 < hs := lt_min (lt_min (Real.rpow_pos_of_pos hA₁ _)
    (Real.rpow_pos_of_pos ha₀ _)) (by norm_num)
  refine ⟨3 * K + B₂ + B₁ * hs ^ (-θ), fun M γ h hh hMd hM1 hM2 hflat ↦ ?_⟩
  have hη : 0 < |h| := abs_pos.mpr hh
  have hpow0 : 0 ≤ |h| ^ θ := Real.rpow_nonneg hη.le _
  by_cases hsmall : |h| ≤ hs
  · set d := |h| ^ θ with hd
    have hd0 : 0 < d := Real.rpow_pos_of_pos hη _
    -- `A₁ |h| ≤ d` and `d ≤ a₀`.
    have hA : A₁ * |h| ≤ d := by
      have h1 : |h| ^ (2 / 3 : ℝ) ≤ A₁⁻¹ := by
        have := Real.rpow_le_rpow hη.le ((hsmall.trans (min_le_left _ _)).trans (min_le_left _ _))
          (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rwa [← Real.rpow_mul hA₁.le, show -(3 / 2 : ℝ) * (2 / 3) = -1 by norm_num,
          Real.rpow_neg_one] at this
      have h2 : |h| = |h| ^ (2 / 3 : ℝ) * d := by
        rw [hd, ← Real.rpow_add hη, show (2 / 3 : ℝ) + θ = 1 by rw [hθ]; norm_num, Real.rpow_one]
      calc A₁ * |h| = A₁ * |h| ^ (2 / 3 : ℝ) * d := by rw [mul_assoc, ← h2]
        _ ≤ A₁ * A₁⁻¹ * d := by gcongr
        _ = d := by rw [mul_inv_cancel₀ hA₁.ne', one_mul]
    have ha : d ≤ a₀ := by
      have := Real.rpow_le_rpow hη.le ((hsmall.trans (min_le_left _ _)).trans (min_le_right _ _))
        hθ0.le
      rwa [← Real.rpow_mul ha₀.le, show (3 : ℝ) * θ = 1 by rw [hθ]; norm_num,
        Real.rpow_one] at this
    -- `|h| = d³` and `log d⁻¹ = θ log |h|⁻¹`, so the ratio is `3 d²`.
    have hh1 : |h| < 1 := (hsmall.trans (min_le_right _ _)).trans_lt (by norm_num)
    have hL : 0 < Real.log |h|⁻¹ := lineThree_log_inv_pos hη hh1
    have hcube : |h| = d ^ 3 := by
      rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul hη.le,
        show θ * ((3 : ℕ) : ℝ) = 1 by rw [hθ]; norm_num, Real.rpow_one]
    have hlogd : Real.log d⁻¹ = θ * Real.log |h|⁻¹ := by
      rw [hd, Real.log_inv, Real.log_inv, Real.log_rpow hη]
      ring
    have hratio : |h| * Real.log |h|⁻¹ / (d * Real.log d⁻¹) = 3 * d ^ 2 := by
      rw [hlogd]
      generalize Real.log |h|⁻¹ = L at hL ⊢
      rw [hcube, hθ]
      field_simp
    -- The point `t = γ - sign(h) d` on the far side.
    obtain ⟨e, he, hte⟩ : ∃ e : ℝ, |e| = d ∧ e * h ≤ 0 := by
      rcases lt_or_gt_of_ne hh with hneg | hpos
      · exact ⟨d, abs_of_pos hd0, mul_nonpos_of_nonneg_of_nonpos hd0.le hneg.le⟩
      · exact ⟨-d, by rw [abs_neg, abs_of_pos hd0], by nlinarith⟩
    have hfl := hflat (γ + e) (by rw [add_sub_cancel_left]; exact hte)
      (by rw [add_sub_cancel_left, he]; exact hA) (by rw [add_sub_cancel_left, he]; exact ha)
    rw [add_sub_cancel_left, he, hratio] at hfl
    have htay := lineMid_taylor hMd hM2 γ e
    rw [← sq_abs e, he] at htay
    have hsum : d * ‖deriv M γ‖ ≤ K * (3 * d ^ 2) + B₂ * d ^ 2 := by
      calc d * ‖deriv M γ‖ = ‖(e : ℂ) * deriv M γ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he]
        _ = ‖(M (γ + e) - M γ) - (M (γ + e) - M γ - (e : ℂ) * deriv M γ)‖ := by
            congr 1; ring
        _ ≤ ‖M (γ + e) - M γ‖ + ‖M (γ + e) - M γ - (e : ℂ) * deriv M γ‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add hfl htay
    have h1 : ‖deriv M γ‖ ≤ (3 * K + B₂) * d := by
      have h2 : d * ‖deriv M γ‖ ≤ d * ((3 * K + B₂) * d) := by nlinarith
      exact le_of_mul_le_mul_left h2 hd0
    calc ‖deriv M γ‖ ≤ (3 * K + B₂) * d := h1
      _ ≤ (3 * K + B₂ + B₁ * hs ^ (-θ)) * d := by
          have : 0 ≤ B₁ * hs ^ (-θ) := mul_nonneg hB₁ (Real.rpow_nonneg hhs0.le _)
          nlinarith
  · push Not at hsmall
    have h1 : 1 ≤ hs ^ (-θ) * |h| ^ θ := by
      rw [Real.rpow_neg hhs0.le, ← div_eq_inv_mul, ← Real.div_rpow hη.le hhs0.le]
      exact Real.one_le_rpow ((one_le_div hhs0).mpr hsmall.le) hθ0.le
    calc ‖deriv M γ‖ ≤ B₁ := hM1 γ
      _ ≤ B₁ * (hs ^ (-θ) * |h| ^ θ) := le_mul_of_one_le_right hB₁ h1
      _ = (B₁ * hs ^ (-θ)) * |h| ^ θ := by ring
      _ ≤ (3 * K + B₂ + B₁ * hs ^ (-θ)) * |h| ^ θ := by
          apply mul_le_mul_of_nonneg_right _ hpow0
          linarith

end Real

/-! ## The adelic side -/

section Adelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

set_option maxHeartbeats 800000 in
/-- Growth of the transform of the lift outside a close pair, at the endpoint `s = 3` (Lemmas 3.1
and 3.2 of the proof on #7406, with logarithms). At width zero and order `s = 3` there are
`c_G > 0`, `A₁ ≥ 1` and `a₀ ∈ (0, 1)`, depending on `δ` only, with the following property. Let
`j, j'` be jets of one type at ordinates `γ ≠ γ'` with `|γ' - γ| ≤ δ/4`, and every other jet of
that type at distance at least `δ` from `γ`. Then the transform
`F(t) = ∫ S_a x_j · χ_ω e^{(ti) L}` satisfies
`|F(t)| ≥ c_G a log a⁻¹ / (|γ' - γ| log |γ' - γ|⁻¹)` at every `t` at distance
`a ∈ [A₁ |γ' - γ|, a₀]` beyond `γ` (on the side away from `γ'`), and likewise beyond `γ'`. -/
theorem lineThree_growth (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : 0 ≤ s)
    (hs3 : s = 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ cG A₁ a₀ : ℝ, 0 < cG ∧ 1 ≤ A₁ ∧ 0 < a₀ ∧ a₀ < 1 ∧
      ∀ j j' : SpectralStripJetIndex χ a 0 s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ δ / 4 →
      (∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → δ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      (∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| → |t - j.val.2.2.1| ≤ a₀ →
        cG * (|t - j.val.2.2.1| * Real.log |t - j.val.2.2.1|⁻¹ /
            (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹)) ≤
          ‖∫ g, ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val g *
            (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽‖) ∧
      (∀ t : ℝ, 0 ≤ (t - j'.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j'.val.2.2.1| → |t - j'.val.2.2.1| ≤ a₀ →
        cG * (|t - j'.val.2.2.1| * Real.log |t - j'.val.2.2.1|⁻¹ /
            (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹)) ≤
          ‖∫ g, ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val g *
            (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽‖) := by
  subst hs3
  have hs1 : (1 : ℝ) < 3 := by norm_num
  have hσ : (1 : ℝ) / 2 < 3 / 2 := by norm_num
  obtain ⟨C₂, hC₂, hK2⟩ := besselKernel_zero_sub_le_log
  obtain ⟨c₁, hc₁, hK1⟩ := besselKernel_sub_shift_ge_log
  obtain ⟨Ce, Cs, hCe, hCs, hlift⟩ := lineMid_lift a hα hI hs hs1 le_rfl χ hχ x f hb hδ
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = besselKernel (3 / 2) := ⟨_, rfl⟩
  have hk0 : 0 < k 0 := hk ▸ besselKernel_pos hσ 0
  set K := 1 + Real.sqrt C₂ * ((Real.sqrt (k 0))⁻¹ + (Real.sqrt Real.pi)⁻¹ * (Cs * (2 * k 0)⁻¹))
    with hKdef
  set Q := Real.sqrt C₂ * (Real.sqrt Real.pi)⁻¹ * Ce with hQdef
  have hK : 0 ≤ K := by positivity
  have hQ : 0 ≤ Q := by positivity
  obtain ⟨A₁, a₁, hA₁, ha₁, ha₁2, harith⟩ := lineThree_growth_arith hc₁ hC₂ hK hQ
  set a₀ := min (δ / 8) a₁ with ha₀
  have ha₀0 : 0 < a₀ := lt_min (by positivity) ha₁
  have ha₀1 : a₀ ≤ 1 / 2 := (min_le_right _ _).trans ha₁2
  refine ⟨c₁ / (8 * C₂), A₁, a₀, by positivity, hA₁, ha₀0, by linarith,
    fun j j' hsame hne hclose hiso ↦ ?_⟩
  obtain ⟨hD, v, hv_pair, hvγ, hvγ', hdist⟩ := hlift j j' hsame hne hclose hiso
  rw [← hk] at hD hdist
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (lineTwoScalar F : ℝ) := ⟨_, rfl⟩
  rw [← hcdef] at hdist
  have hc : 0 < c := hcdef ▸ lineTwoScalar_pos
  set γ := j.val.2.2.1 with hγ
  set γ' := j'.val.2.2.1 with hγ'
  set h := γ' - γ with hh
  obtain ⟨R, hR⟩ : ∃ R : ℝ → W(3), R = lineSobRiesz hs1 (χ j.val.1) := ⟨_, rfl⟩
  rw [← hR] at hv_pair hvγ hvγ'
  obtain ⟨u, hu⟩ : ∃ u : W(3), u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal
      (x j)).val := ⟨_, rfl⟩
  rw [← hu] at hvγ hvγ' hdist
  rw [← hu]
  have hF (t : ℝ) : ∫ g, u g * (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) *
      (L g : ℂ))) ∂μ𝔽 = ⟪R t, u⟫_ℂ := by
    rw [hR, lineMid_riesz_eq_integral]
  simp only [hF]
  have hη : 0 < |h| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set D := k 0 - k h with hDdef
  set W := Ce * |h| * (2 * D)⁻¹ + Cs * (2 * k 0)⁻¹ with hW
  have hW0 : 0 ≤ W := by positivity
  -- The error term.
  have herr (p t : ℝ) (hap0 : 0 < |t - p|) (hap : |t - p| ≤ 1) : ‖⟪R t - R p, u - v⟫_ℂ‖ ≤
      (K - 1) + Q * |t - p| * Real.sqrt (1 + Real.log |t - p|⁻¹) * |h| / (2 * D) := by
    set ad := |t - p| with had
    have hlog0 : 0 ≤ Real.log ad⁻¹ := by
      rw [Real.log_inv, neg_nonneg]
      exact Real.log_nonpos hap0.le hap
    set ℓ := 1 + Real.log ad⁻¹ with hℓ
    have hℓ0 : 0 ≤ ℓ := by linarith
    have hRR : ‖R t - R p‖ ^ 2 = 2 * c * (k 0 - k (t - p)) := by
      rw [hR, hcdef, hk, lineMid_riesz_sub_norm_sq]
    have hka : k 0 - k (t - p) ≤ C₂ * ad ^ 2 * ℓ := by
      have := hK2 (t - p) (abs_pos.mp hap0) hap
      rw [← hk, ← sq_abs] at this
      exact this
    -- `ad² ℓ ≤ ad ≤ 1`, from `log ad⁻¹ ≤ ad⁻¹ - 1`.
    have hadℓ : ad ^ 2 * ℓ ≤ 1 := by
      have hlog : Real.log ad⁻¹ ≤ ad⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hap0)
      have h1 : ad ^ 2 * ℓ ≤ ad ^ 2 * ad⁻¹ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h2 : ad ^ 2 * ad⁻¹ = ad := by field_simp
      linarith
    set S := Real.sqrt ℓ with hS
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hSsq : S ^ 2 = ℓ := Real.sq_sqrt hℓ0
    have hadS : ad * S ≤ 1 := by
      refine (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).mp ?_
      rw [mul_pow, hSsq, one_pow]
      exact hadℓ
    -- `‖R t - R p‖ ‖u - v‖ ≤ √C₂ ad ℓ^{1/2} (k(0)^{-1/2} + π^{-1/2} W)`.
    set β₀ := (Real.sqrt (k 0))⁻¹ with hβ₀
    set β₁ := (Real.sqrt Real.pi)⁻¹ with hβ₁
    have hβ₀sq : β₀ ^ 2 = (k 0)⁻¹ := by rw [hβ₀, inv_pow, Real.sq_sqrt hk0.le]
    have hβ₁sq : β₁ ^ 2 = Real.pi⁻¹ := by rw [hβ₁, inv_pow, Real.sq_sqrt Real.pi_pos.le]
    have hβ₀0 : 0 ≤ β₀ := by positivity
    have hβ₁0 : 0 ≤ β₁ := by positivity
    have hX : ‖R t - R p‖ * ‖u - v‖ ≤ Real.sqrt C₂ * (ad * S) * (β₀ + β₁ * W) := by
      have hr0 : 0 ≤ Real.sqrt C₂ * (ad * S) * (β₀ + β₁ * W) := by positivity
      refine (pow_le_pow_iff_left₀ (by positivity) hr0 two_ne_zero).mp ?_
      calc (‖R t - R p‖ * ‖u - v‖) ^ 2 = (2 * c * (k 0 - k (t - p))) * ‖u - v‖ ^ 2 := by
            rw [mul_pow, hRR]
        _ ≤ (2 * c * (C₂ * ad ^ 2 * ℓ)) *
              ((2 * c * k 0)⁻¹ + (2 * Real.pi * c)⁻¹ * W ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hka (by positivity)) hdist (sq_nonneg _)
              (by positivity)
        _ = C₂ * ad ^ 2 * ℓ * ((k 0)⁻¹ + Real.pi⁻¹ * W ^ 2) := by
            field_simp
        _ ≤ C₂ * ad ^ 2 * ℓ * (β₀ + β₁ * W) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (β₀ + β₁ * W) ^ 2 = β₀ ^ 2 + 2 * β₀ * β₁ * W + β₁ ^ 2 * W ^ 2 := by ring
            rw [this, hβ₀sq, hβ₁sq]
            have : 0 ≤ 2 * β₀ * β₁ * W := by positivity
            linarith only [this]
        _ = (Real.sqrt C₂ * (ad * S) * (β₀ + β₁ * W)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₂.le, hSsq]
            ring
    have hinner := norm_inner_le_norm (𝕜 := ℂ) (R t - R p) (u - v)
    have hsplit : Real.sqrt C₂ * (ad * S) * (β₀ + β₁ * W) =
        ad * S * (Real.sqrt C₂ * (β₀ + β₁ * (Cs * (2 * k 0)⁻¹))) +
          Q * ad * S * |h| / (2 * D) := by
      rw [hW, hQdef, hβ₁]
      field_simp
      ring
    have hP0 : 0 ≤ Real.sqrt C₂ * (β₀ + β₁ * (Cs * (2 * k 0)⁻¹)) := by positivity
    have hKP : K - 1 = Real.sqrt C₂ * (β₀ + β₁ * (Cs * (2 * k 0)⁻¹)) := by
      rw [hKdef, hβ₀, hβ₁]; ring
    have hle : ad * S * (Real.sqrt C₂ * (β₀ + β₁ * (Cs * (2 * k 0)⁻¹))) ≤ K - 1 := by
      rw [hKP]; exact mul_le_of_le_one_left hP0 hadS
    linarith only [hinner, hX, hsplit, hle]
  -- The growth at one point.
  have key (p t : ℝ) (hp : ⟪R p, u - v⟫_ℂ = 0) (hβ : lineMidBump hδ (t - γ - h / 2) = 1)
      (hA : A₁ * |h| ≤ |t - p|) (ha : |t - p| ≤ a₀)
      (hdip : (2 * D)⁻¹ * (k |t - p| - k (|t - p| + |h|)) - 1 ≤
        |lineMidDipole (3 / 2) h γ t|) :
      c₁ / (8 * C₂) * (|t - p| * Real.log |t - p|⁻¹ / (|h| * Real.log |h|⁻¹)) ≤
        ‖⟪R t, u⟫_ℂ‖ := by
    set ad := |t - p| with had
    have ha1 : ad ≤ 1 := ha.trans (ha₀1.trans (by norm_num))
    have haa : ad ≤ a₁ := ha.trans (min_le_right _ _)
    have hηa : |h| ≤ ad := (le_mul_of_one_le_left hη.le hA₁).trans hA
    have had0 : 0 < ad := hη.trans_le hηa
    have hDle : D ≤ C₂ * |h| ^ 2 * (1 + Real.log |h|⁻¹) := by
      have := hK2 h (abs_pos.mp hη) (hηa.trans ha1)
      rw [← hk, ← sq_abs] at this
      exact this
    have hsplit : ⟪R t, u⟫_ℂ = ⟪R t, v⟫_ℂ + ⟪R t - R p, u - v⟫_ℂ := by
      rw [inner_sub_left, hp, sub_zero, inner_sub_right]
      ring
    have hv : ‖⟪R t, v⟫_ℂ‖ = |lineMidDipole (3 / 2) h γ t| := by
      rw [hv_pair, hβ, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hG : c₁ * |h| * ad * Real.log ad⁻¹ / (2 * D) ≤ (2 * D)⁻¹ * (k ad - k (ad + |h|)) := by
      have h1 := hK1 ad |h| hη hηa ha1
      rw [← hk] at h1
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have herr' := herr p t had0 ha1
    have hmain := harith |h| ad D ((2 * D)⁻¹ * (k ad - k (ad + |h|)))
      (1 + ‖⟪R t - R p, u - v⟫_ℂ‖) hη hD hDle hA haa hG (by linarith only [herr'])
    have htri : ‖⟪R t, v⟫_ℂ‖ ≤ ‖⟪R t, u⟫_ℂ‖ + ‖⟪R t - R p, u - v⟫_ℂ‖ := by
      have h1 := norm_sub_le (⟪R t, u⟫_ℂ) (⟪R t - R p, u - v⟫_ℂ)
      have h2 : ⟪R t, u⟫_ℂ - ⟪R t - R p, u - v⟫_ℂ = ⟪R t, v⟫_ℂ := by
        rw [hsplit, add_sub_cancel_right]
      rwa [h2] at h1
    linarith only [hmain, htri, hv, hdip]
  have hβ_far (t : ℝ) (ht : (t - γ) * h ≤ 0) (ha : |t - γ| ≤ a₀) :
      lineMidBump hδ (t - γ - h / 2) = 1 := by
    refine lineMidBump_eq_one hδ hclose ?_
    rw [sub_eq_add_neg (t - γ), lineMid_abs_add_of_mul_nonneg (by nlinarith), abs_neg, abs_div,
      abs_two]
    have : a₀ ≤ δ / 8 := min_le_left _ _
    linarith
  have hβ_near (t : ℝ) (ht : 0 ≤ (t - γ') * h) (ha : |t - γ'| ≤ a₀) :
      lineMidBump hδ (t - γ - h / 2) = 1 := by
    refine lineMidBump_eq_one hδ hclose ?_
    rw [show t - γ - h / 2 = (t - γ') + h / 2 by rw [hh]; ring,
      lineMid_abs_add_of_mul_nonneg (by nlinarith), abs_div, abs_two]
    have : a₀ ≤ δ / 8 := min_le_left _ _
    linarith
  refine ⟨fun t ht hA ha ↦ ?_, fun t ht hA ha ↦ ?_⟩
  · refine key γ t hvγ (hβ_far t ht ha) hA ha ?_
    have h1 := lineMidDipole_ge_far (h := h) (γ := γ) hσ ht
    rw [← hk] at h1
    exact (sub_le_self _ zero_le_one).trans (h1.trans (le_abs_self _))
  · refine key γ' t hvγ' (hβ_near t ht ha) hA ha ?_
    have ht' : 0 ≤ (t - γ - h) * h := by rw [show t - γ - h = t - γ' by rw [hh]; ring]; exact ht
    have h1 := lineMidDipole_ge_near (h := h) (γ := γ) hσ ht'
    rw [← hk, show t - γ - h = t - γ' by rw [hh]; ring] at h1
    exact h1

/-- Theorem 1 of the proof on #7406 at the endpoint `s = 3`, the near-constancy of the Mellin
transform at a close pair, with constants uniform in the configuration. At width zero and order
`s = 3` there are `C`, `A₁ ≥ 1` and `a₀ ∈ (0, 1)`, chosen before the bound `B` and the jets (in
the proof they depend on `δ` only), with the following property. Let `j, j'` be jets of one
angular type at ordinates `γ ≠ γ'` with `|γ' - γ| ≤ δ/4`, and let every other jet of that type be
at distance at least `δ` from `γ`. If the row of `j` is at most `B`, then for `t` beyond `γ` (on
the side away from `γ'`) and for `t` beyond `γ'` (on the side away from `γ`), at distance `a`
between `A₁ |γ' - γ|` and `a₀` from the nearer of the two,
`|M(t) - M(γ)| ≤ C B |γ' - γ| log |γ' - γ|⁻¹ / (a log a⁻¹)`, where `M = lineMellin (χ ω) φ`.
Reconstruction: Theorem 1 of the proof on #7406 at `s = 3`, transferred to `W(0, 3)` as in its
§7, with the kernel bounds at `σ = 3/2` (`besselKernel_zero_sub_le_log`,
`besselKernel_sub_shift_ge_log`). The paper gives no estimate for the geometric component
(p. 472). The growth of the transform of the lift is `lineThree_growth`, and the transform of
`A(φ) u - M(γ) u` is `(M(t) - M(γ)) F(t)`, bounded by the row (`lineMid_output_le`,
`lineMid_jet_norm_ge`). -/
theorem lineThree_flat_core (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hα0 : α = 0) (hs3 : s = 3) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C A₁ a₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₁ ∧ 0 < a₀ ∧ a₀ < 1 ∧
      ∀ (B : ℝ) (j j' : SpectralStripJetIndex χ a α s),
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ δ / 4 →
      (∀ l : SpectralStripJetIndex χ a α s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → δ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val -
          lineMellin (χ j.val.1) φ j.val.2.2.1 •
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ B →
      (∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| → |t - j.val.2.2.1| ≤ a₀ →
        ‖lineMellin (χ j.val.1) φ t - lineMellin (χ j.val.1) φ j.val.2.2.1‖ ≤
          C * B * (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹ /
            (|t - j.val.2.2.1| * Real.log |t - j.val.2.2.1|⁻¹))) ∧
      (∀ t : ℝ, 0 ≤ (t - j'.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j'.val.2.2.1| → |t - j'.val.2.2.1| ≤ a₀ →
        ‖lineMellin (χ j.val.1) φ t - lineMellin (χ j.val.1) φ j.val.2.2.1‖ ≤
          C * B * (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹ /
            (|t - j'.val.2.2.1| * Real.log |t - j'.val.2.2.1|⁻¹))) := by
  subst hα0
  have hs1 : 1 < s := by rw [hs3]; norm_num
  obtain ⟨cG, A₁, a₀, hcG, hA₁, ha₀, ha₀1, hgrowth⟩ :=
    lineThree_growth a hα hI hs hs3 χ hχ x f hb hδ
  refine ⟨1 / cG, A₁, a₀, by positivity, hA₁, ha₀, ha₀1,
    fun B j j' hsame hne hclose hiso hrow ↦ ?_⟩
  obtain ⟨hg1, hg2⟩ := hgrowth j j' hsame hne hclose hiso
  have hlow := lineMid_jet_norm_ge a hα hI hs hs1 hs3.le χ f hb.2 j
  have hY (t : ℝ) := (lineMid_output_le hI hs hs1 φ (χ j.val.1) j.val.2.2.1 t
    ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val).trans
    ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrow)
  have hη : 0 < |j'.val.2.2.1 - j.val.2.2.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hρ (d : ℝ) (hA : A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ d) (ha : d ≤ a₀) :
      0 < d * Real.log d⁻¹ /
        (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹) := by
    have hηd : |j'.val.2.2.1 - j.val.2.2.1| ≤ d := (le_mul_of_one_le_left hη.le hA₁).trans hA
    have hd1 : d < 1 := ha.trans_lt ha₀1
    exact lineThree_ratio_pos (hη.trans_le hηd) hd1 hη (hηd.trans_lt hd1)
  have hinv (d : ℝ) : (d * Real.log d⁻¹ /
      (|j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹))⁻¹ =
      |j'.val.2.2.1 - j.val.2.2.1| * Real.log |j'.val.2.2.1 - j.val.2.2.1|⁻¹ /
        (d * Real.log d⁻¹) := inv_div _ _
  refine ⟨fun t ht hA ha ↦ ?_, fun t ht hA ha ↦ ?_⟩
  · rw [← hinv]
    exact lineMid_norm_le_of_mul hcG (hρ _ hA ha) (hY t) (hg1 t ht hA ha)
  · rw [← hinv]
    exact lineMid_norm_le_of_mul hcG (hρ _ hA ha) (hY t) (hg2 t ht hA ha)

/-- Corollary 5.1 of the proof on #7406 on the adelic side at the endpoint `s = 3`: under the
hypotheses of `lineThree_flat_core`, `|M'(γ)| ≤ C |γ' - γ|^{1/3}`, with `C` depending on `δ`, `B`
and the test only.
Reconstruction: the scalar step `lineThree_scalar` applied to the near-constancy
`lineThree_flat_core`, with the bounds on `M'` and its Lipschitz constant of
`lineMid_mellin_bounds`. At `|t - γ| = |γ' - γ|^{1/3}` the logarithms of the near-constancy
cancel, so the exponent is the one of `lineMid_spacing_core` at `s = 3`, without a logarithm. -/
theorem lineThree_spacing_core (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hα0 : α = 0) (hs3 : s = 3) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ C : ℝ, ∀ j j' : SpectralStripJetIndex χ a α s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ δ / 4 →
      (∀ l : SpectralStripJetIndex χ a α s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → δ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val -
          lineMellin (χ j.val.1) φ j.val.2.2.1 •
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ B →
      ‖deriv (lineMellin (χ j.val.1) φ) j.val.2.2.1‖ ≤
        C * |j'.val.2.2.1 - j.val.2.2.1| ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, A₁, a₀, hC, hA₁, ha₀, ha₀1, hflat⟩ :=
    lineThree_flat_core a hα hI hs hα0 hs3 φ χ hχ x f hb hδ
  obtain ⟨B₁, B₂, hB₁, hB₂, hM⟩ := lineMid_mellin_bounds (F := F) φ
  obtain ⟨C', hC'⟩ := lineThree_scalar (mul_nonneg hC (le_max_right B 0)) hB₁ hB₂
    (zero_lt_one.trans_le hA₁) ha₀
  refine ⟨C', fun j j' hsame hne hclose hiso hrow ↦ ?_⟩
  have h1 := (hflat B j j' hsame hne hclose hiso hrow).1
  have hη : 0 < |j'.val.2.2.1 - j.val.2.2.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  refine hC' (lineMellin (χ j.val.1) φ) j.val.2.2.1 (j'.val.2.2.1 - j.val.2.2.1)
    (sub_ne_zero.mpr hne) (hM _).1 (hM _).2.1 (hM _).2.2 fun t ht hA ha ↦ ?_
  have hηd : |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| :=
    (le_mul_of_one_le_left hη.le hA₁).trans hA
  have hd1 : |t - j.val.2.2.1| < 1 := ha.trans_lt ha₀1
  refine (h1 t ht hA ha).trans (mul_le_mul_of_nonneg_right ?_
    (lineThree_ratio_pos hη (hηd.trans_lt hd1) (hη.trans_le hηd) hd1).le)
  exact mul_le_mul_of_nonneg_left (le_max_left B 0) hC

end Adelic

end RiemannMasullo
