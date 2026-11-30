module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The Gagliardo seminorm of an even function of logarithmic size

`lintegral_sq_sub_div_sq_le_of_log` bounds the double integral
`∫∫ |g(t) - g(u)|² / (t - u)² dt du` (the Gagliardo form of the `Ḣ^{1/2}` seminorm) of an even
function `g` that vanishes on `[-r, r]`, has `|g'(x)| ≤ M / x` for `x > 0`, is at most
`M x^{-1/4}` on `(0, 1]` and decays like `M e^{-x/2}` beyond `1`: the bound is
`C M² (1 + log r⁻¹)` with a universal `C`. A function like `log |x|` on `[r, 1]` has seminorm
of exactly this size, so the bound is the right order. The evenness matters: an odd function of
logarithmic size has seminorm of order `(log r⁻¹)³`.

The proof reduces to the positive quadrant by evenness (`lintegral_le_two_mul_setLIntegral_Ioi`).
On `(0, 2]²` the bound `|g p - g q| ≤ M |log p - log q|`
(`abs_sub_le_mul_abs_log_sub_of_deriv_le`) and the substitution `q = p t` give
`M² log(2/r) ∫_0^∞ log² t / (t - 1)² dt`. Where one variable exceeds `2` the decay of `g` and
`g'` give `O(M²)`.

It is used by `BesselCutoffLog` for the `H^{3/2}` bound on the logarithmically cut-off Bessel
dipole (#7406, `s = 3`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace RiemannMasullo

section LogGagliardo

/-- Log-Lipschitz bound: if `|g'(x)| ≤ M / x` on `(0, ∞)`, then
`|g p - g q| ≤ M |log p - log q|` for `p, q > 0`. -/
theorem abs_sub_le_mul_abs_log_sub_of_deriv_le {g g' : ℝ → ℝ} {M : ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt g (g' x) x) (hb : ∀ x, 0 < x → |g' x| ≤ M / x)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : |g p - g q| ≤ M * |Real.log p - Real.log q| := by
  set G : ℝ → ℝ := fun s ↦ g (Real.exp s) with hGdef
  have hG : ∀ s, HasDerivAt G (g' (Real.exp s) * Real.exp s) s := fun s ↦
    (hd _ (Real.exp_pos s)).comp s (Real.hasDerivAt_exp s)
  have hGb : ∀ s, ‖g' (Real.exp s) * Real.exp s‖ ≤ M := by
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
    calc |g' (Real.exp s)| * Real.exp s ≤ M / Real.exp s * Real.exp s :=
          mul_le_mul_of_nonneg_right (hb _ (Real.exp_pos s)) (Real.exp_pos s).le
      _ = M := div_mul_cancel₀ _ (Real.exp_pos s).ne'
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := G)
    (fun s _ ↦ (hG s).hasDerivWithinAt) (fun s _ ↦ hGb s) convex_univ (mem_univ (Real.log q))
    (mem_univ (Real.log p))
  simpa only [hGdef, Real.exp_log hp, Real.exp_log hq, Real.norm_eq_abs] using h

/-- For `F ≤ G ∘ |·|`, `∫⁻ F ≤ 2 ∫⁻_{x > 0} G`. -/
theorem lintegral_le_two_mul_setLIntegral_Ioi {F G : ℝ → ℝ≥0∞}
    (hFG : ∀ x, F x ≤ G |x|) : ∫⁻ x, F x ≤ 2 * ∫⁻ x in Ioi 0, G x := by
  have hpos : ∫⁻ x in Ioi 0, G |x| = ∫⁻ x in Ioi 0, G x :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos (mem_Ioi.mp hx)]
  have hneg : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, G |x| ≤ ∫⁻ x in Ioi 0, G x := by
    rw [compl_Ioi, ← lintegral_indicator measurableSet_Iic,
      ← lintegral_neg_eq_self ((Iic (0 : ℝ)).indicator fun x ↦ G |x|)]
    calc ∫⁻ x, (Iic (0 : ℝ)).indicator (fun x ↦ G |x|) (-x)
        ≤ ∫⁻ x, (Ici (0 : ℝ)).indicator G x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : 0 ≤ x
          · rw [indicator_of_mem (mem_Iic.mpr (by linarith)),
              indicator_of_mem (mem_Ici.mpr hx), abs_neg, abs_of_nonneg hx]
          · rw [indicator_of_notMem (by simp only [mem_Iic]; linarith)]
            exact bot_le
      _ = ∫⁻ x in Ici 0, G x := lintegral_indicator measurableSet_Ici _
      _ = ∫⁻ x in Ioi 0, G x := setLIntegral_congr Ioi_ae_eq_Ici.symm
  calc ∫⁻ x, F x ≤ ∫⁻ x, G |x| := lintegral_mono hFG
    _ = (∫⁻ x in Ioi 0, G |x|) + ∫⁻ x in (Ioi (0 : ℝ))ᶜ, G |x| :=
        (lintegral_add_compl (fun x ↦ G |x|) measurableSet_Ioi).symm
    _ ≤ (∫⁻ x in Ioi 0, G x) + ∫⁻ x in Ioi 0, G x := add_le_add hpos.le hneg
    _ = 2 * ∫⁻ x in Ioi 0, G x := by rw [two_mul]

/-- Scaling: `∫⁻ F = p ∫⁻ t, F (p t)` for `p > 0`. -/
theorem lintegral_eq_ofReal_mul_lintegral_comp_mul {F : ℝ → ℝ≥0∞} (hF : Measurable F) {p : ℝ}
    (hp : 0 < p) : ∫⁻ x, F x = ENNReal.ofReal p * ∫⁻ t, F (p * t) := by
  have h : ∫⁻ t, F (p * t) = ENNReal.ofReal |p⁻¹| * ∫⁻ x, F x := by
    rw [← lintegral_map hF (measurable_const_mul p), Real.map_volume_mul_left hp.ne',
      lintegral_smul_measure, smul_eq_mul]
  rw [h, ← mul_assoc, abs_of_pos (inv_pos.mpr hp), ← ENNReal.ofReal_mul hp.le,
    mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

/-- `log² t / (t - 1)²` is integrable on `(0, ∞)`, in `ℝ≥0∞`. -/
theorem lintegral_log_sq_div_sq_lt_top :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.log t ^ 2 / (t - 1) ^ 2) < ∞ := by
  -- The majorant, piece by piece.
  have h1 : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), Real.log t ^ 2 / (t - 1) ^ 2 ≤ 64 * t ^ (-(1 / 2) : ℝ) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hl : 0 ≤ Real.log t⁻¹ := Real.log_nonneg (one_le_inv₀ ht0 |>.mpr (by linarith [ht.2]))
    have hle := Real.log_le_rpow_div (x := t⁻¹) (ε := 1 / 4) (by positivity) (by norm_num)
    have hsq : Real.log t ^ 2 ≤ 16 * t ^ (-(1 / 2) : ℝ) := by
      rw [← neg_sq, ← Real.log_inv]
      have e : (t⁻¹ ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 = 16 * t ^ (-(1 / 2) : ℝ) := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
        norm_num
        ring
      calc Real.log t⁻¹ ^ 2 ≤ (t⁻¹ ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 :=
            pow_le_pow_left₀ hl hle 2
        _ = _ := e
    have hden : 1 / 4 ≤ (t - 1) ^ 2 := by nlinarith [ht.2]
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ t ^ (-(1 / 2) : ℝ) := by positivity
    nlinarith
  have h2 : ∀ t ∈ Ioc (1 / 2 : ℝ) 2, Real.log t ^ 2 / (t - 1) ^ 2 ≤ 4 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hab : |Real.log t| ≤ 2 * |t - 1| := by
      rcases le_or_gt 1 t with h | h
      · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (by linarith)]
        linarith [Real.log_le_sub_one_of_pos ht0]
      · have hl := Real.one_sub_inv_le_log_of_pos ht0
        have hlneg : Real.log t < 0 := Real.log_neg ht0 h
        rw [abs_of_neg hlneg, abs_of_neg (by linarith)]
        have hinv : t⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ ht0 (by norm_num)]; linarith [ht.1]
        have : 1 - t⁻¹ ≥ 2 * (t - 1) := by
          have : t⁻¹ - 1 ≤ 2 * (1 - t) := by
            have e : t⁻¹ - 1 = t⁻¹ * (1 - t) := by field_simp
            rw [e]
            exact mul_le_mul_of_nonneg_right hinv (by linarith)
          linarith
        linarith
    rcases eq_or_ne t 1 with rfl | hne
    · simp
    · have hpos : 0 < (t - 1) ^ 2 := by
        have : t - 1 ≠ 0 := sub_ne_zero.mpr hne
        positivity
      rw [div_le_iff₀ hpos]
      have := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs, mul_pow, sq_abs] at this
      linarith
  have h3 : ∀ t ∈ Ioi (2 : ℝ), Real.log t ^ 2 / (t - 1) ^ 2 ≤ 64 * t ^ (-(3 / 2) : ℝ) := by
    intro t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    have hl : 0 ≤ Real.log t := Real.log_nonneg (by linarith [mem_Ioi.mp ht])
    have hle := Real.log_le_rpow_div (x := t) (ε := 1 / 4) ht0.le (by norm_num)
    have hsq : Real.log t ^ 2 ≤ 16 * t ^ (1 / 2 : ℝ) := by
      have e : (t ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 = 16 * t ^ (1 / 2 : ℝ) := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        norm_num
        ring
      calc Real.log t ^ 2 ≤ (t ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 := pow_le_pow_left₀ hl hle 2
        _ = _ := e
    have hden : t ^ 2 / 4 ≤ (t - 1) ^ 2 := by nlinarith [mem_Ioi.mp ht]
    have hden0 : 0 < (t - 1) ^ 2 := by nlinarith [mem_Ioi.mp ht]
    have e2 : t ^ (1 / 2 : ℝ) = t ^ (-(3 / 2) : ℝ) * t ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
      norm_num
    rw [div_le_iff₀ hden0]
    have hp : 0 ≤ t ^ (-(3 / 2) : ℝ) := by positivity
    calc Real.log t ^ 2 ≤ 16 * t ^ (1 / 2 : ℝ) := hsq
      _ = 64 * t ^ (-(3 / 2) : ℝ) * (t ^ 2 / 4) := by rw [e2]; ring
      _ ≤ 64 * t ^ (-(3 / 2) : ℝ) * (t - 1) ^ 2 := by gcongr
  -- The three pieces are finite.
  have i1 : IntegrableOn (fun t : ℝ ↦ 64 * t ^ (-(1 / 2) : ℝ)) (Ioc 0 (1 / 2)) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).1.const_mul 64)
  have i3 : IntegrableOn (fun t : ℝ ↦ 64 * t ^ (-(3 / 2) : ℝ)) (Ioi 2) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 64
  have hsub : Ioi (0 : ℝ) ⊆ (Ioc 0 (1 / 2) ∪ Ioc (1 / 2) 2) ∪ Ioi 2 := by
    intro t ht
    simp only [mem_union, mem_Ioc, mem_Ioi] at ht ⊢
    by_cases a : t ≤ 1 / 2
    · exact Or.inl (Or.inl ⟨ht, a⟩)
    · by_cases b : t ≤ 2
      · exact Or.inl (Or.inr ⟨by linarith, b⟩)
      · exact Or.inr (by linarith)
  set f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.log t ^ 2 / (t - 1) ^ 2) with hf
  calc ∫⁻ t in Ioi (0 : ℝ), f t
      ≤ ∫⁻ t in (Ioc 0 (1 / 2) ∪ Ioc (1 / 2) 2) ∪ Ioi 2, f t := lintegral_mono_set hsub
    _ ≤ (∫⁻ t in Ioc 0 (1 / 2), f t) + (∫⁻ t in Ioc (1 / 2) 2, f t) + ∫⁻ t in Ioi 2, f t := by
        refine (lintegral_union_le _ _ _).trans (add_le_add_left ?_ _)
        exact lintegral_union_le _ _ _
    _ ≤ (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (64 * t ^ (-(1 / 2) : ℝ))) +
          (∫⁻ _t in Ioc (1 / 2 : ℝ) 2, ENNReal.ofReal 4) +
          ∫⁻ t in Ioi (2 : ℝ), ENNReal.ofReal (64 * t ^ (-(3 / 2) : ℝ)) :=
        add_le_add (add_le_add
          (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal (h1 t ht))
          (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal (h2 t ht)))
          (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ENNReal.ofReal_le_ofReal (h3 t ht))
    _ < ∞ := by
        refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨i1.lintegral_lt_top, ?_⟩,
          i3.lintegral_lt_top⟩
        rw [setLIntegral_const, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `∫_a^b dp / p = log (b / a)`, in `ℝ≥0∞`, for `0 < a ≤ b`. -/
theorem setLIntegral_Icc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ p in Icc a b, ENNReal.ofReal p⁻¹ = ENNReal.ofReal (Real.log (b / a)) := by
  have hint : IntegrableOn (fun p : ℝ ↦ p⁻¹) (Icc a b) :=
    (continuousOn_inv₀.mono fun p (hp : p ∈ Icc a b) ↦ (ha.trans_le hp.1).ne').integrableOn_compact
      isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun p hp ↦
      inv_nonneg.mpr (ha.trans_le hp.1).le)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

/-- `min 1 (4 / x²) ≤ 8 / (1 + x²)`, so it is integrable. -/
theorem lintegral_min_one_four_div_sq_lt_top :
    ∫⁻ x : ℝ, ENNReal.ofReal (min 1 (4 / x ^ 2)) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_)
    (integrable_inv_one_add_sq.const_mul 8).lintegral_lt_top
  have hx : 0 < 1 + x ^ 2 := by positivity
  rcases le_or_gt (x ^ 2) 4 with h | h
  · refine (min_le_left _ _).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hx]
    linarith
  · refine (min_le_right _ _).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hx]
    linarith

/-- `H p q = H q p` for the Gagliardo integrand. -/
private theorem gagliardo_symm (g : ℝ → ℝ) (p q : ℝ) :
    (g p - g q) ^ 2 / (p - q) ^ 2 = (g q - g p) ^ 2 / (q - p) ^ 2 := by
  rw [← neg_sub (g p), ← neg_sub p, neg_sq, neg_sq]

/-- The integrand at `(t, u)` is at most the integrand at `(|t|, |u|)` for an even function. -/
private theorem gagliardo_abs_le {g : ℝ → ℝ} (hev : ∀ x, g (-x) = g x) (t u : ℝ) :
    (g t - g u) ^ 2 / (t - u) ^ 2 ≤ (g |t| - g |u|) ^ 2 / (|t| - |u|) ^ 2 := by
  have ha : ∀ x, g x = g |x| := fun x ↦ by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hev]
  rw [ha t, ha u]
  rcases eq_or_ne |t| |u| with h | h
  · rw [h, sub_self, zero_pow two_ne_zero, zero_div, zero_div]
  · have h1 : 0 < (|t| - |u|) ^ 2 := by
      have : |t| - |u| ≠ 0 := sub_ne_zero.mpr h
      positivity
    have h2 : (|t| - |u|) ^ 2 ≤ (t - u) ^ 2 := by
      rw [← sq_abs (|t| - |u|), ← sq_abs (t - u)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub t u) 2
    exact div_le_div_of_nonneg_left (sq_nonneg _) h1 h2

/-- The far region: for `q > 2` and `0 < p`, the integrand is at most
`8 g(p)²/q² + 8 g(q)²/q² · 1[p ≤ q/2] + M² e^{-q/2} min(1, 4/(p - q)²)`. -/
private theorem gagliardo_far_le {g g' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    (hd1 : ∀ x, 1 ≤ x → |g' x| ≤ M * Real.exp (-x / 2))
    (hg1 : ∀ x, 1 ≤ x → |g x| ≤ M * Real.exp (-x / 2)) {p q : ℝ} (hp : 0 < p) (hq : 2 < q) :
    ENNReal.ofReal ((g p - g q) ^ 2 / (p - q) ^ 2) ≤
      ENNReal.ofReal (8 / q ^ 2 * g p ^ 2) +
        (Iic (q / 2)).indicator (fun _ ↦ ENNReal.ofReal (8 * g q ^ 2 / q ^ 2)) p +
        ENNReal.ofReal (M ^ 2 * Real.exp (-q / 2)) * ENNReal.ofReal (min 1 (4 / (p - q) ^ 2)) := by
  have hq0 : 0 < q := by linarith
  rcases le_or_gt p (q / 2) with hpq | hpq
  · rw [indicator_of_mem (mem_Iic.mpr hpq)]
    refine le_trans ?_ (le_add_of_le_left le_rfl)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hden : q ^ 2 / 4 ≤ (p - q) ^ 2 := by nlinarith
    have hden0 : 0 < q ^ 2 / 4 := by positivity
    calc (g p - g q) ^ 2 / (p - q) ^ 2 ≤ (2 * g p ^ 2 + 2 * g q ^ 2) / (q ^ 2 / 4) := by
          refine div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (g p + g q)]) hden0 hden
      _ = 8 / q ^ 2 * g p ^ 2 + 8 * g q ^ 2 / q ^ 2 := by field_simp; ring
  · refine le_trans ?_ (le_add_of_nonneg_left bot_le)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq1 : 1 ≤ q / 2 := by linarith
    have hE : Real.exp (-q / 4) ^ 2 = Real.exp (-q / 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    -- the mean value bound
    have hmvt : |g p - g q| ≤ M * Real.exp (-q / 4) * |p - q| := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := g) (f' := g')
        (s := Ici (q / 2)) (C := M * Real.exp (-q / 4))
        (fun x hx ↦ (hd x (by linarith [mem_Ici.mp hx])).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs]
          refine (hd1 x (hq1.trans hx)).trans (mul_le_mul_of_nonneg_left ?_ hM)
          exact Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hx]))
        (convex_Ici _) (mem_Ici.mpr (by linarith : q / 2 ≤ q)) (mem_Ici.mpr hpq.le)
      simpa only [Real.norm_eq_abs] using h
    have hsup : |g p - g q| ≤ 2 * (M * Real.exp (-q / 4)) := by
      have a1 : |g p| ≤ M * Real.exp (-q / 4) :=
        (hg1 p (by linarith)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) hM)
      have a2 : |g q| ≤ M * Real.exp (-q / 4) :=
        (hg1 q (by linarith)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) hM)
      linarith [abs_sub (g p) (g q)]
    rcases eq_or_ne p q with rfl | hne
    · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      positivity
    · have hd0 : 0 < (p - q) ^ 2 := by
        have : p - q ≠ 0 := sub_ne_zero.mpr hne
        positivity
      have b1 : (g p - g q) ^ 2 ≤ M ^ 2 * Real.exp (-q / 2) * (p - q) ^ 2 := by
        rw [← sq_abs (g p - g q), ← hE, ← sq_abs (p - q)]
        calc |g p - g q| ^ 2 ≤ (M * Real.exp (-q / 4) * |p - q|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hmvt 2
          _ = _ := by ring
      have b2 : (g p - g q) ^ 2 ≤ 4 * (M ^ 2 * Real.exp (-q / 2)) := by
        rw [← sq_abs (g p - g q), ← hE]
        calc |g p - g q| ^ 2 ≤ (2 * (M * Real.exp (-q / 4))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hsup 2
          _ = _ := by ring
      rw [mul_min_of_nonneg _ _ (by positivity), mul_one, le_min_iff]
      constructor
      · rw [div_le_iff₀ hd0]; exact b1
      · rw [div_le_iff₀ hd0, mul_div_assoc', div_mul_cancel₀ _ hd0.ne']; linarith

/-- The square integral over `(0, ∞)` of a function of size `M x^{-1/4}` on `(0, 1]` and
`M e^{-x/2}` beyond `1`. -/
private theorem setLIntegral_Ioi_sq_le_aux {g : ℝ → ℝ} {M : ℝ}
    (hgs : ∀ x, 0 < x → x ≤ 1 → |g x| ≤ M * x ^ (-(1 / 4) : ℝ))
    (hg1 : ∀ x, 1 ≤ x → |g x| ≤ M * Real.exp (-x / 2)) :
    ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (g p ^ 2) ≤ ENNReal.ofReal (M ^ 2) *
      ((∫⁻ p in Ioc (0 : ℝ) 1, ENNReal.ofReal (p ^ (-(1 / 2) : ℝ))) +
        ∫⁻ p in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-p))) := by
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := fun x hx ↦ by
    rcases le_or_gt x 1 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  calc ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (g p ^ 2)
      ≤ ∫⁻ p in Ioc 0 1 ∪ Ioi 1, ENNReal.ofReal (g p ^ 2) := lintegral_mono_set hsub
    _ ≤ (∫⁻ p in Ioc (0 : ℝ) 1, ENNReal.ofReal (g p ^ 2)) +
          ∫⁻ p in Ioi (1 : ℝ), ENNReal.ofReal (g p ^ 2) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ p in Ioc (0 : ℝ) 1, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (p ^ (-(1 / 2) : ℝ))) +
          ∫⁻ p in Ioi (1 : ℝ), ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.exp (-p)) := by
        refine add_le_add (setLIntegral_mono' measurableSet_Ioc fun p hp ↦ ?_)
          (setLIntegral_mono' measurableSet_Ioi fun p hp ↦ ?_)
        · rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := hgs p hp.1 hp.2
          have e : (p ^ (-(1 / 4) : ℝ)) ^ 2 = p ^ (-(1 / 2) : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp.1.le]; norm_num
          calc g p ^ 2 = |g p| ^ 2 := (sq_abs _).symm
            _ ≤ (M * p ^ (-(1 / 4) : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
            _ = M ^ 2 * p ^ (-(1 / 2) : ℝ) := by rw [mul_pow, e]
        · rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := hg1 p (mem_Ioi.mp hp).le
          have e : Real.exp (-p / 2) ^ 2 = Real.exp (-p) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          calc g p ^ 2 = |g p| ^ 2 := (sq_abs _).symm
            _ ≤ (M * Real.exp (-p / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
            _ = M ^ 2 * Real.exp (-p) := by rw [mul_pow, e]
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp), ← mul_add]

/-- The square integral of an even function of size `M x^{-1/4}` on `(0, 1]` and `M e^{-x/2}`
beyond `1` is at most `C M²`, for a universal `C`. -/
theorem lintegral_sq_le_of_log_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (g : ℝ → ℝ), (∀ x, g (-x) = g x) →
      (∀ x, 0 < x → x ≤ 1 → |g x| ≤ M * x ^ (-(1 / 4) : ℝ)) →
      (∀ x, 1 ≤ x → |g x| ≤ M * Real.exp (-x / 2)) →
      ∫⁻ x, ENNReal.ofReal (g x ^ 2) ≤ ENNReal.ofReal (C * M ^ 2) := by
  set G2 := (∫⁻ p in Ioc (0 : ℝ) 1, ENNReal.ofReal (p ^ (-(1 / 2) : ℝ))) +
    ∫⁻ p in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-p)) with hG2
  have hG2_lt : G2 < ∞ := ENNReal.add_lt_top.mpr
    ⟨(intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).1.lintegral_lt_top,
      (integrableOn_exp_neg_Ioi 1).lintegral_lt_top⟩
  refine ⟨2 * G2.toReal, by positivity, fun M g hev hgs hg1 ↦ ?_⟩
  have h := lintegral_le_two_mul_setLIntegral_Ioi (F := fun x ↦ ENNReal.ofReal (g x ^ 2))
    (G := fun x ↦ ENNReal.ofReal (g x ^ 2)) fun x ↦ by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, hev]
  have h2 : (2 : ℝ≥0∞) * ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (g p ^ 2) ≤
      2 * (ENNReal.ofReal (M ^ 2) * G2) := by
    gcongr; exact setLIntegral_Ioi_sq_le_aux hgs hg1
  refine h.trans (h2.trans (le_of_eq ?_))
  conv_lhs => rw [← ENNReal.ofReal_toReal hG2_lt.ne]
  rw [← ENNReal.ofReal_mul (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The Gagliardo bound for an even function of logarithmic size. There is a universal `C` such
that, if `g` is continuous and even, vanishes on `[-r, r]` (`0 < r ≤ 1`), has a derivative with
`|g'(x)| ≤ M / x` for `x > 0` and `|g'(x)| ≤ M e^{-x/2}` for `x ≥ 1`, and satisfies
`|g(x)| ≤ M x^{-1/4}` on `(0, 1]` and `|g(x)| ≤ M e^{-x/2}` for `x ≥ 1`, then
`∫∫ |g(t) - g(u)|² / (t - u)² ≤ C M² (1 + log r⁻¹)`. -/
theorem lintegral_sq_sub_div_sq_le_of_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r M : ℝ) (g g' : ℝ → ℝ), 0 < r → r ≤ 1 → 0 ≤ M → Continuous g →
      (∀ x, g (-x) = g x) → (∀ x, |x| ≤ r → g x = 0) →
      (∀ x, 0 < x → HasDerivAt g (g' x) x) → (∀ x, 0 < x → |g' x| ≤ M / x) →
      (∀ x, 1 ≤ x → |g' x| ≤ M * Real.exp (-x / 2)) →
      (∀ x, 0 < x → x ≤ 1 → |g x| ≤ M * x ^ (-(1 / 4) : ℝ)) →
      (∀ x, 1 ≤ x → |g x| ≤ M * Real.exp (-x / 2)) →
      ∫⁻ t, ∫⁻ u, ENNReal.ofReal ((g t - g u) ^ 2 / (t - u) ^ 2) ≤
        ENNReal.ofReal (C * M ^ 2 * (1 + Real.log r⁻¹)) := by
  -- The constants.
  set Kκ := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.log t ^ 2 / (t - 1) ^ 2) with hKκ
  have hKκ_lt : Kκ < ∞ := lintegral_log_sq_div_sq_lt_top
  set Km := ∫⁻ x : ℝ, ENNReal.ofReal (min 1 (4 / x ^ 2)) with hKm
  have hKm_lt : Km < ∞ := lintegral_min_one_four_div_sq_lt_top
  set Q2 := ∫⁻ q in Ioi (2 : ℝ), ENNReal.ofReal (q ^ (-2 : ℝ)) with hQ2
  have hQ2_lt : Q2 < ∞ := (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).lintegral_lt_top
  set G2 := (∫⁻ p in Ioc (0 : ℝ) 1, ENNReal.ofReal (p ^ (-(1 / 2) : ℝ))) +
    ∫⁻ p in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-p)) with hG2
  have hG2_lt : G2 < ∞ := ENNReal.add_lt_top.mpr
    ⟨(intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).1.lintegral_lt_top,
      (integrableOn_exp_neg_Ioi 1).lintegral_lt_top⟩
  set C₂ := Q2 * (8 * G2 + 16 + 8 * Km) with hC₂
  have hC₂_lt : C₂ < ∞ := ENNReal.mul_lt_top hQ2_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hG2_lt, by simp⟩,
      ENNReal.mul_lt_top (by simp) hKm_lt⟩)
  refine ⟨4 * (Kκ.toReal + 2 * C₂.toReal), by positivity, ?_⟩
  intro r M g g' hr hr1 hM hg hev hzero hd hdb hd1 hgs hg1
  set H : ℝ → ℝ → ℝ≥0∞ := fun p q ↦ ENNReal.ofReal ((g p - g q) ^ 2 / (p - q) ^ 2) with hHdef
  have hHm : Measurable (Function.uncurry H) :=
    ((((hg.measurable.comp measurable_fst).sub (hg.measurable.comp measurable_snd)).pow_const
      2).div ((measurable_fst.sub measurable_snd).pow_const 2)).ennreal_ofReal
  have hHm1 (p : ℝ) : Measurable (H p) := hHm.comp (measurable_const.prodMk measurable_id)
  have hHm2 (q : ℝ) : Measurable fun p ↦ H p q := hHm.comp (measurable_id.prodMk measurable_const)
  have hHs (p q : ℝ) : H p q = H q p := by simp only [hHdef, gagliardo_symm g p q]
  -- Step 1: reduction to the positive quadrant.
  have hInner (p : ℝ) : Measurable fun p ↦ ∫⁻ q in Ioi 0, H p q :=
    hHm.lintegral_prod_right'
  have step1 : ∫⁻ t, ∫⁻ u, H t u ≤ 4 * ∫⁻ p in Ioi 0, ∫⁻ q in Ioi 0, H p q := by
    have h1 : ∀ t, ∫⁻ u, H t u ≤ 2 * ∫⁻ q in Ioi 0, H |t| q := fun t ↦
      lintegral_le_two_mul_setLIntegral_Ioi fun u ↦
        ENNReal.ofReal_le_ofReal (gagliardo_abs_le hev t u)
    calc ∫⁻ t, ∫⁻ u, H t u ≤ ∫⁻ t, 2 * ∫⁻ q in Ioi 0, H |t| q := lintegral_mono h1
      _ ≤ 2 * ∫⁻ p in Ioi 0, 2 * ∫⁻ q in Ioi 0, H p q :=
          lintegral_le_two_mul_setLIntegral_Ioi fun t ↦ le_rfl
      _ = 4 * ∫⁻ p in Ioi 0, ∫⁻ q in Ioi 0, H p q := by
          rw [lintegral_const_mul' _ _ (by simp), ← mul_assoc]; norm_num
  -- Step 2: the far region `q > 2`.
  set Γ := ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (g p ^ 2) with hΓ
  have hΓle : Γ ≤ ENNReal.ofReal (M ^ 2) * G2 := setLIntegral_Ioi_sq_le_aux hgs hg1
  have hexp (q : ℝ) (hq : 0 < q) : Real.exp (-q / 2) ≤ 8 * q ^ (-2 : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := q / 2) (by positivity) 2
    have e : q ^ (-2 : ℝ) = (q ^ 2)⁻¹ := by rw [Real.rpow_neg hq.le]; norm_cast
    rw [e, show -q / 2 = -(q / 2) by ring, Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (8 * (q ^ 2)⁻¹)⁻¹ = (q / 2) ^ 2 / (Nat.factorial 2) := by
          simp [Nat.factorial]; field_simp; ring
      _ ≤ Real.exp (q / 2) := h
  have hfar (q : ℝ) (hq : 2 < q) : ∫⁻ p in Ioi 0, H p q ≤
      ENNReal.ofReal (8 / q ^ 2) * Γ + ENNReal.ofReal (4 * g q ^ 2 / q) +
        ENNReal.ofReal (M ^ 2 * Real.exp (-q / 2)) * Km := by
    have hq0 : 0 < q := by linarith
    have m1 : Measurable fun p : ℝ ↦ ENNReal.ofReal (8 / q ^ 2 * g p ^ 2) :=
      (measurable_const.mul (hg.measurable.pow_const 2)).ennreal_ofReal
    have m2 : Measurable ((Iic (q / 2)).indicator fun _ : ℝ ↦
        ENNReal.ofReal (8 * g q ^ 2 / q ^ 2)) := measurable_const.indicator measurableSet_Iic
    have e1 : ∫⁻ p in Ioi 0, ENNReal.ofReal (8 / q ^ 2 * g p ^ 2) = ENNReal.ofReal (8 / q ^ 2) * Γ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ENNReal.ofReal_mul (by positivity)
    have e2 : ∫⁻ p in Ioi 0, (Iic (q / 2)).indicator (fun _ ↦ ENNReal.ofReal (8 * g q ^ 2 / q ^ 2)) p
        = ENNReal.ofReal (4 * g q ^ 2 / q) := by
      rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic, setLIntegral_const,
        Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    have e3 : ∫⁻ p in Ioi 0, ENNReal.ofReal (M ^ 2 * Real.exp (-q / 2)) *
        ENNReal.ofReal (min 1 (4 / (p - q) ^ 2)) ≤ ENNReal.ofReal (M ^ 2 * Real.exp (-q / 2)) * Km := by
      refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hKm,
        lintegral_sub_right_eq_self (fun x : ℝ ↦ ENNReal.ofReal (min 1 (4 / x ^ 2))) q]
    calc ∫⁻ p in Ioi 0, H p q ≤ ∫⁻ p in Ioi 0, (ENNReal.ofReal (8 / q ^ 2 * g p ^ 2) +
          (Iic (q / 2)).indicator (fun _ ↦ ENNReal.ofReal (8 * g q ^ 2 / q ^ 2)) p +
          ENNReal.ofReal (M ^ 2 * Real.exp (-q / 2)) * ENNReal.ofReal (min 1 (4 / (p - q) ^ 2))) :=
          setLIntegral_mono' measurableSet_Ioi fun p hp ↦ gagliardo_far_le hM hd hd1 hg1 hp hq
      _ = (∫⁻ p in Ioi 0, ENNReal.ofReal (8 / q ^ 2 * g p ^ 2)) +
          (∫⁻ p in Ioi 0, (Iic (q / 2)).indicator (fun _ ↦ ENNReal.ofReal (8 * g q ^ 2 / q ^ 2)) p) +
          ∫⁻ p in Ioi 0, ENNReal.ofReal (M ^ 2 * Real.exp (-q / 2)) *
            ENNReal.ofReal (min 1 (4 / (p - q) ^ 2)) := by
          have m12 : Measurable fun p : ℝ ↦ ENNReal.ofReal (8 / q ^ 2 * g p ^ 2) +
              (Iic (q / 2)).indicator (fun _ ↦ ENNReal.ofReal (8 * g q ^ 2 / q ^ 2)) p := m1.add m2
          rw [lintegral_add_left m12, lintegral_add_left m1]
      _ ≤ _ := by rw [e1, e2]; exact add_le_add le_rfl e3
  have hR2 : ∫⁻ q in Ioi 2, ∫⁻ p in Ioi 0, H p q ≤ ENNReal.ofReal (M ^ 2) * C₂ := by
    set X := 8 * Γ + ENNReal.ofReal (M ^ 2) * 16 + ENNReal.ofReal (M ^ 2) * 8 * Km with hX
    calc ∫⁻ q in Ioi 2, ∫⁻ p in Ioi 0, H p q
        ≤ ∫⁻ q in Ioi (2 : ℝ), ENNReal.ofReal (q ^ (-2 : ℝ)) * X := by
          refine setLIntegral_mono' measurableSet_Ioi fun q hq ↦ (hfar q hq).trans ?_
          have hq2 : 2 < q := hq
          have hq0 : 0 < q := by linarith
          have hqr : 0 ≤ q ^ (-2 : ℝ) := by positivity
          have a1 : ENNReal.ofReal (8 / q ^ 2) * Γ = ENNReal.ofReal (q ^ (-2 : ℝ)) * (8 * Γ) := by
            rw [← mul_assoc, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp,
              ← ENNReal.ofReal_mul hqr, Real.rpow_neg hq0.le]
            congr 2
            norm_cast
            field_simp
          have a2 : ENNReal.ofReal (4 * g q ^ 2 / q) ≤
              ENNReal.ofReal (q ^ (-2 : ℝ)) * (ENNReal.ofReal (M ^ 2) * 16) := by
            rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hqr]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : g q ^ 2 ≤ M ^ 2 * Real.exp (-q) := by
              have h := hg1 q (by linarith)
              have e : Real.exp (-q / 2) ^ 2 = Real.exp (-q) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              calc g q ^ 2 = |g q| ^ 2 := (sq_abs _).symm
                _ ≤ (M * Real.exp (-q / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
                _ = M ^ 2 * Real.exp (-q) := by rw [mul_pow, e]
            have h2 : Real.exp (-q) ≤ Real.exp (-q / 2) := Real.exp_le_exp.mpr (by linarith)
            have h3 := hexp q hq0
            have h4 : 4 * g q ^ 2 / q ≤ 2 * g q ^ 2 := by
              rw [div_le_iff₀ hq0]; nlinarith [sq_nonneg (g q)]
            calc 4 * g q ^ 2 / q ≤ 2 * g q ^ 2 := h4
              _ ≤ 2 * (M ^ 2 * (8 * q ^ (-2 : ℝ))) := by
                  have : 0 ≤ M ^ 2 := by positivity
                  nlinarith
              _ = q ^ (-2 : ℝ) * (M ^ 2 * 16) := by ring
          have a3 : ENNReal.ofReal (M ^ 2 * Real.exp (-q / 2)) * Km ≤
              ENNReal.ofReal (q ^ (-2 : ℝ)) * (ENNReal.ofReal (M ^ 2) * 8 * Km) := by
            have h3 := hexp q hq0
            have hle : M ^ 2 * Real.exp (-q / 2) ≤ q ^ (-2 : ℝ) * (M ^ 2 * 8) :=
              calc M ^ 2 * Real.exp (-q / 2) ≤ M ^ 2 * (8 * q ^ (-2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left h3 (by positivity)
                _ = q ^ (-2 : ℝ) * (M ^ 2 * 8) := by ring
            calc ENNReal.ofReal (M ^ 2 * Real.exp (-q / 2)) * Km
                ≤ ENNReal.ofReal (q ^ (-2 : ℝ) * (M ^ 2 * 8)) * Km := by gcongr
              _ = ENNReal.ofReal (q ^ (-2 : ℝ)) * (ENNReal.ofReal (M ^ 2) * 8 * Km) := by
                rw [ENNReal.ofReal_mul hqr, ENNReal.ofReal_mul (by positivity),
                  show ENNReal.ofReal 8 = 8 by simp]
                ring
          calc _ ≤ ENNReal.ofReal (q ^ (-2 : ℝ)) * (8 * Γ) +
                ENNReal.ofReal (q ^ (-2 : ℝ)) * (ENNReal.ofReal (M ^ 2) * 16) +
                ENNReal.ofReal (q ^ (-2 : ℝ)) * (ENNReal.ofReal (M ^ 2) * 8 * Km) := by
                rw [a1]; exact add_le_add (add_le_add le_rfl a2) a3
            _ = ENNReal.ofReal (q ^ (-2 : ℝ)) * X := by rw [hX]; ring
      _ = Q2 * X := lintegral_mul_const _ (measurable_id.pow_const _).ennreal_ofReal
      _ ≤ Q2 * (ENNReal.ofReal (M ^ 2) * (8 * G2 + 16 + 8 * Km)) := by
          gcongr
          rw [hX]
          calc 8 * Γ + ENNReal.ofReal (M ^ 2) * 16 + ENNReal.ofReal (M ^ 2) * 8 * Km
              ≤ 8 * (ENNReal.ofReal (M ^ 2) * G2) + ENNReal.ofReal (M ^ 2) * 16 +
                  ENNReal.ofReal (M ^ 2) * 8 * Km := by gcongr
            _ = ENNReal.ofReal (M ^ 2) * (8 * G2 + 16 + 8 * Km) := by ring
      _ = ENNReal.ofReal (M ^ 2) * C₂ := by rw [hC₂]; ring
  -- Step 3: the near region `(0, 2]²`, by the substitution `q = p t`.
  set κ : ℝ → ℝ := fun t ↦ Real.log t ^ 2 / (t - 1) ^ 2 with hκ
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun p t ↦ ENNReal.ofReal (M ^ 2 * κ t) * ENNReal.ofReal p⁻¹ *
    (if p ≤ 2 ∧ r ≤ max p (p * t) ∧ p * t ≤ 2 then 1 else 0) with hΦ
  have hΦm : Measurable (Function.uncurry Φ) := by
    have hs : MeasurableSet {z : ℝ × ℝ | z.1 ≤ 2 ∧ r ≤ max z.1 (z.1 * z.2) ∧ z.1 * z.2 ≤ 2} :=
      (measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_le measurable_const (measurable_fst.max (measurable_fst.mul
          measurable_snd))).inter (measurableSet_le (measurable_fst.mul measurable_snd)
          measurable_const))
    refine ((measurable_const.mul ((((measurable_snd.log).pow_const 2).div
      ((measurable_snd.sub measurable_const).pow_const 2)))).ennreal_ofReal.mul
      measurable_fst.inv.ennreal_ofReal).mul ?_
    exact Measurable.ite hs measurable_const measurable_const
  have hnear (p : ℝ) (hp : 0 < p) :
      ∫⁻ q in Ioi 0, (if p ≤ 2 ∧ q ≤ 2 then H p q else 0) ≤ ∫⁻ t in Ioi 0, Φ p t := by
    by_cases hp2 : p ≤ 2
    swap
    · simp only [hp2, false_and, ite_false, lintegral_const, zero_mul]
      exact bot_le
    set F : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator fun q ↦ if q ≤ 2 then H p q else 0 with hF
    have hFm : Measurable F :=
      (Measurable.ite measurableSet_Iic (hHm1 p) measurable_const).indicator measurableSet_Ioi
    have hpt (t : ℝ) : F (p * t) ≤ (Ioi (0 : ℝ)).indicator
        (fun t ↦ ENNReal.ofReal (M ^ 2 * κ t) * ENNReal.ofReal (p⁻¹ ^ 2) *
          (if p ≤ 2 ∧ r ≤ max p (p * t) ∧ p * t ≤ 2 then 1 else 0)) t := by
      rcases le_or_gt t 0 with ht | ht
      · rw [hF, indicator_of_notMem (by simp only [mem_Ioi, not_lt]; nlinarith)]
        exact bot_le
      rw [hF, indicator_of_mem (mem_Ioi.mpr (mul_pos hp ht)), indicator_of_mem (mem_Ioi.mpr ht)]
      by_cases hpt2 : p * t ≤ 2
      swap
      · simp only [hpt2, ite_false]; exact bot_le
      simp only [hpt2, ite_true]
      by_cases hrm : r ≤ max p (p * t)
      · simp only [hp2, hrm, and_self, ite_true, mul_one]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases eq_or_ne t 1 with rfl | ht1
        · simp [hκ]
        have hlip := abs_sub_le_mul_abs_log_sub_of_deriv_le hd hdb hp (mul_pos hp ht)
        rw [Real.log_mul hp.ne' ht.ne', sub_add_cancel_left, abs_neg] at hlip
        have hden : (p - p * t) ^ 2 = p ^ 2 * (t - 1) ^ 2 := by ring
        have hden0 : 0 < p ^ 2 * (t - 1) ^ 2 := by
          have : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
          positivity
        rw [hden, div_le_iff₀ hden0]
        have hsq : (g p - g (p * t)) ^ 2 ≤ M ^ 2 * Real.log t ^ 2 := by
          rw [← sq_abs (g p - g (p * t)), ← sq_abs (Real.log t), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        have e : M ^ 2 * κ t * p⁻¹ ^ 2 * (p ^ 2 * (t - 1) ^ 2) = M ^ 2 * Real.log t ^ 2 := by
          have : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
          simp only [hκ]
          field_simp
        rw [e]
        exact hsq
      · push Not at hrm
        have h1 : g p = 0 := hzero p (by rw [abs_of_pos hp]; exact (le_max_left _ _).trans hrm.le)
        have h2 : g (p * t) = 0 :=
          hzero _ (by rw [abs_of_pos (mul_pos hp ht)]; exact (le_max_right _ _).trans hrm.le)
        simp only [hHdef, h1, h2, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_div, ENNReal.ofReal_zero]
        exact bot_le
    calc ∫⁻ q in Ioi 0, (if p ≤ 2 ∧ q ≤ 2 then H p q else 0) = ∫⁻ q, F q := by
          rw [hF, lintegral_indicator measurableSet_Ioi]
          simp only [hp2, true_and]
      _ = ENNReal.ofReal p * ∫⁻ t, F (p * t) := lintegral_eq_ofReal_mul_lintegral_comp_mul hFm hp
      _ ≤ ENNReal.ofReal p * ∫⁻ t, (Ioi (0 : ℝ)).indicator
            (fun t ↦ ENNReal.ofReal (M ^ 2 * κ t) * ENNReal.ofReal (p⁻¹ ^ 2) *
              (if p ≤ 2 ∧ r ≤ max p (p * t) ∧ p * t ≤ 2 then 1 else 0)) t := by
          gcongr with t; exact hpt t
      _ = ∫⁻ t in Ioi 0, Φ p t := by
          rw [lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          simp only [hΦ]
          rw [show ENNReal.ofReal p⁻¹ = ENNReal.ofReal p * ENNReal.ofReal (p⁻¹ ^ 2) by
            rw [← ENNReal.ofReal_mul hp.le]; congr 1; field_simp]
          ring
  have hR1 : ∫⁻ p in Ioi 0, ∫⁻ q in Ioi 0, (if p ≤ 2 ∧ q ≤ 2 then H p q else 0) ≤
      ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.log (2 / r)) * Kκ := by
    calc ∫⁻ p in Ioi 0, ∫⁻ q in Ioi 0, (if p ≤ 2 ∧ q ≤ 2 then H p q else 0)
        ≤ ∫⁻ p in Ioi 0, ∫⁻ t in Ioi 0, Φ p t :=
          setLIntegral_mono' measurableSet_Ioi fun p hp ↦ hnear p hp
      _ = ∫⁻ t in Ioi 0, ∫⁻ p in Ioi 0, Φ p t := lintegral_lintegral_swap hΦm.aemeasurable
      _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.log (2 / r)) *
            ENNReal.ofReal (κ t) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := ht
          set m := max 1 t with hm
          have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
          have hpt (p : ℝ) (hp : p ∈ Ioi (0 : ℝ)) : Φ p t ≤ ENNReal.ofReal (M ^ 2 * κ t) *
              (Icc (r / m) (2 / m)).indicator (fun p ↦ ENNReal.ofReal p⁻¹) p := by
            have hp0 : 0 < p := hp
            simp only [hΦ]
            split_ifs with h
            · rw [mul_one, indicator_of_mem]
              have hmax : max p (p * t) = p * m := by
                rw [hm, mul_max_of_nonneg _ _ hp0.le, mul_one]
              rw [hmax] at h
              refine ⟨(div_le_iff₀ hm0).mpr (by linarith [h.2.1]), (le_div_iff₀ hm0).mpr ?_⟩
              rw [← hmax]
              exact max_le h.1 h.2.2
            · rw [mul_zero]; exact bot_le
          calc ∫⁻ p in Ioi 0, Φ p t ≤ ∫⁻ p in Ioi 0, ENNReal.ofReal (M ^ 2 * κ t) *
                (Icc (r / m) (2 / m)).indicator (fun p ↦ ENNReal.ofReal p⁻¹) p :=
                setLIntegral_mono' measurableSet_Ioi hpt
            _ ≤ ∫⁻ p, ENNReal.ofReal (M ^ 2 * κ t) *
                (Icc (r / m) (2 / m)).indicator (fun p ↦ ENNReal.ofReal p⁻¹) p :=
                setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (M ^ 2 * κ t) * ENNReal.ofReal (Real.log (2 / r)) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_indicator measurableSet_Icc,
                  setLIntegral_Icc_inv (div_pos hr hm0)
                    (div_le_div_of_nonneg_right (by linarith) hm0.le)]
                congr 3
                field_simp
            _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
      _ = ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.log (2 / r)) * Kκ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top)]
  -- Step 4: assembly.
  have hA (p : ℝ) : ∫⁻ q in Ioi 0, H p q ≤
      (∫⁻ q in Ioi 0, (if p ≤ 2 ∧ q ≤ 2 then H p q else 0)) +
        (∫⁻ q in Ioi 0, (Ioi 2).indicator (H p) q) +
        (Ioi 2).indicator (fun p ↦ ∫⁻ q in Ioi 0, H p q) p := by
    have m1 : Measurable fun q ↦ if p ≤ 2 ∧ q ≤ 2 then H p q else 0 := by
      by_cases hp : p ≤ 2
      · simp only [hp, true_and]; exact Measurable.ite measurableSet_Iic (hHm1 p) measurable_const
      · simp only [hp, false_and, ite_false]; exact measurable_const
    have m2 : Measurable ((Ioi 2).indicator (H p)) := (hHm1 p).indicator measurableSet_Ioi
    have m12 : Measurable fun q ↦ (if p ≤ 2 ∧ q ≤ 2 then H p q else 0) +
        (Ioi 2).indicator (H p) q := m1.add m2
    have e3 : ∫⁻ q in Ioi 0, (Ioi 2).indicator (fun p ↦ H p q) p =
        (Ioi 2).indicator (fun p ↦ ∫⁻ q in Ioi 0, H p q) p := by
      by_cases hp : p ∈ Ioi (2 : ℝ)
      · simp only [indicator_of_mem hp]
      · simp only [indicator_of_notMem hp, lintegral_const, zero_mul]
    rw [← e3, ← lintegral_add_left m1, ← lintegral_add_left m12]
    refine lintegral_mono fun q ↦ ?_
    by_cases h : p ≤ 2 ∧ q ≤ 2
    · simp only [h, and_self, ite_true]
      exact le_add_right (le_add_right le_rfl)
    · simp only [h, ite_false, zero_add]
      rcases not_and_or.mp h with hp | hq
      · rw [indicator_of_mem (mem_Ioi.mpr (not_le.mp hp))]; exact le_add_self
      · rw [indicator_of_mem (mem_Ioi.mpr (not_le.mp hq))]; exact le_add_right le_rfl
  have hmA : Measurable fun p ↦ ∫⁻ q in Ioi 0, (if p ≤ 2 ∧ q ≤ 2 then H p q else 0) := by
    refine Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦
      if z.1 ≤ 2 ∧ z.2 ≤ 2 then H z.1 z.2 else 0) ?_
    exact Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)) hHm measurable_const
  have hmB : Measurable fun p ↦ ∫⁻ q in Ioi 0, (Ioi 2).indicator (H p) q := by
    refine Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦
      (Ioi 2).indicator (H z.1) z.2) ?_
    have : (fun z : ℝ × ℝ ↦ (Ioi 2).indicator (H z.1) z.2) =
        (Prod.snd ⁻¹' Ioi 2).indicator (Function.uncurry H) := by
      funext z; simp [indicator, Function.uncurry]
    rw [this]
    exact hHm.indicator (measurable_snd measurableSet_Ioi)
  have hB : ∫⁻ p in Ioi 0, ∫⁻ q in Ioi 0, (Ioi 2).indicator (H p) q ≤
      ∫⁻ q in Ioi 2, ∫⁻ p in Ioi 0, H p q := by
    have hm : Measurable (Function.uncurry fun p q ↦ (Ioi (2 : ℝ)).indicator (H p) q) := by
      have : (Function.uncurry fun p q ↦ (Ioi (2 : ℝ)).indicator (H p) q) =
          (Prod.snd ⁻¹' Ioi 2).indicator (Function.uncurry H) := by
        funext z; simp [indicator, Function.uncurry]
      rw [this]
      exact hHm.indicator (measurable_snd measurableSet_Ioi)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc ∫⁻ q in Ioi 0, ∫⁻ p in Ioi 0, (Ioi 2).indicator (H p) q
        = ∫⁻ q in Ioi 0, (Ioi 2).indicator (fun q ↦ ∫⁻ p in Ioi 0, H p q) q := by
          refine lintegral_congr fun q ↦ ?_
          by_cases hq : q ∈ Ioi (2 : ℝ)
          · simp only [indicator_of_mem hq]
          · simp only [indicator_of_notMem hq, lintegral_const, zero_mul]
      _ ≤ ∫⁻ q, (Ioi 2).indicator (fun q ↦ ∫⁻ p in Ioi 0, H p q) q := setLIntegral_le_lintegral _ _
      _ = ∫⁻ q in Ioi 2, ∫⁻ p in Ioi 0, H p q := lintegral_indicator measurableSet_Ioi _
  have hC : ∫⁻ p in Ioi 0, (Ioi 2).indicator (fun p ↦ ∫⁻ q in Ioi 0, H p q) p ≤
      ∫⁻ q in Ioi 2, ∫⁻ p in Ioi 0, H p q := by
    calc _ ≤ ∫⁻ p, (Ioi 2).indicator (fun p ↦ ∫⁻ q in Ioi 0, H p q) p :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ p in Ioi 2, ∫⁻ q in Ioi 0, H p q := lintegral_indicator measurableSet_Ioi _
      _ = ∫⁻ q in Ioi 2, ∫⁻ p in Ioi 0, H p q := by
          refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ hHs x y
  have hquad : ∫⁻ p in Ioi 0, ∫⁻ q in Ioi 0, H p q ≤
      ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.log (2 / r)) * Kκ +
        2 * (ENNReal.ofReal (M ^ 2) * C₂) := by
    calc ∫⁻ p in Ioi 0, ∫⁻ q in Ioi 0, H p q
        ≤ ∫⁻ p in Ioi 0, ((∫⁻ q in Ioi 0, (if p ≤ 2 ∧ q ≤ 2 then H p q else 0)) +
            (∫⁻ q in Ioi 0, (Ioi 2).indicator (H p) q) +
            (Ioi 2).indicator (fun p ↦ ∫⁻ q in Ioi 0, H p q) p) := lintegral_mono hA
      _ = (∫⁻ p in Ioi 0, ∫⁻ q in Ioi 0, (if p ≤ 2 ∧ q ≤ 2 then H p q else 0)) +
            (∫⁻ p in Ioi 0, ∫⁻ q in Ioi 0, (Ioi 2).indicator (H p) q) +
            ∫⁻ p in Ioi 0, (Ioi 2).indicator (fun p ↦ ∫⁻ q in Ioi 0, H p q) p := by
          have hmAB : Measurable fun p ↦ (∫⁻ q in Ioi 0, (if p ≤ 2 ∧ q ≤ 2 then H p q else 0)) +
              ∫⁻ q in Ioi 0, (Ioi 2).indicator (H p) q := hmA.add hmB
          rw [lintegral_add_left hmAB, lintegral_add_left hmA]
      _ ≤ _ := by
          rw [two_mul, ← add_assoc]
          exact add_le_add (add_le_add hR1 (hB.trans hR2)) (hC.trans hR2)
  -- The constants.
  set K := Kκ.toReal with hK
  set C := C₂.toReal with hC
  have hKr : Kκ = ENNReal.ofReal K := (ENNReal.ofReal_toReal hKκ_lt.ne).symm
  have hCr : C₂ = ENNReal.ofReal C := (ENNReal.ofReal_toReal hC₂_lt.ne).symm
  have hL0 : 0 ≤ Real.log r⁻¹ := Real.log_nonneg (one_le_inv₀ hr |>.mpr hr1)
  have hlog2 : 0 ≤ Real.log (2 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  have hL : Real.log (2 / r) ≤ 1 + Real.log r⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul two_ne_zero (inv_ne_zero hr.ne')]
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have e : 4 * (ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.log (2 / r)) * Kκ +
      2 * (ENNReal.ofReal (M ^ 2) * C₂)) =
      ENNReal.ofReal (4 * (M ^ 2 * Real.log (2 / r) * K + 2 * (M ^ 2 * C))) := by
    rw [hKr, hCr, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
    simp
  calc ∫⁻ t, ∫⁻ u, ENNReal.ofReal ((g t - g u) ^ 2 / (t - u) ^ 2) ≤
        4 * (ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.log (2 / r)) * Kκ +
          2 * (ENNReal.ofReal (M ^ 2) * C₂)) := step1.trans (by gcongr)
    _ = ENNReal.ofReal (4 * (M ^ 2 * Real.log (2 / r) * K + 2 * (M ^ 2 * C))) := e
    _ ≤ ENNReal.ofReal (4 * (K + 2 * C) * M ^ 2 * (1 + Real.log r⁻¹)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hM2 : 0 ≤ M ^ 2 := by positivity
        have a1 : M ^ 2 * Real.log (2 / r) * K ≤ M ^ 2 * (1 + Real.log r⁻¹) * K := by gcongr
        have a2 : M ^ 2 * C ≤ M ^ 2 * C * (1 + Real.log r⁻¹) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        nlinarith

end LogGagliardo

end RiemannMasullo
