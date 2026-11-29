module
public import RiemannMasullo.Ch11_ShellStructure.Sec3_RationalFixedBoxRows
public import RiemannMasullo.ForMathlib.Analysis.Fourier.StripLaplace
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Uniform bounds for the normalized packet rows on the closed stage

On the ambient logarithmic `L²`, the normalized row `packetRow X T p n` has norm of the order of
`1 / |∏_{q ∈ T} (1 - q^{-it_n})|`, which is large where the lattice of `p` comes close to one of
the earlier lattices. On the closed stage it is bounded uniformly in `p` and `n`.

The proof is by complex analysis, with no lower bound for linear forms in logarithms. A smooth
stage vector `F` comes from an empty-stage profile `g` with
`L_F(z) = (∏_{q ∈ T} (1 - q^{-z})) · L_g(z)` for the two-sided Laplace transform `L`. Both are
holomorphic and bounded on the strip `|re z| ≤ 1/8`. On its two edges each Euler factor has
modulus at least `|1 - q^{∓1/8}|`, at every height, and `L_F` is bounded there by `‖F‖`. So the
Phragmén–Lindelöf principle bounds `L_g` on the imaginary axis, where it is the row. Density
extends the bound to the closed stage.
-/

public noncomputable section
open Filter MeasureTheory Set Function FourierTransform Complex
open scoped FourierTransform SchwartzMap Topology
namespace RiemannMasullo.RationalPacket

/-- The new factor subtracts a translate of the damped profile. -/
private theorem uniformRows_dampedStage_insert (T : Finset ℕ) {p : ℕ} (hp : 0 < p)
    (hmem : p ∉ T) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dampedStage (insert p T) f x = dampedStage T f x - dampedStage T f (x + Real.log p) := by
  rw [dampedStage_apply, dampedStage_apply, dampedStage_apply, stage_insert T hp hmem f x,
    mul_sub, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring_nf

/-- Translation multiplies the two-sided Laplace transform by an exponential. -/
private theorem uniformRows_laplace_translate (u : ℝ → ℂ) (c : ℝ) (z : ℂ) :
    ∫ x : ℝ, u (x + c) * cexp (z * x) = cexp (-(z * c)) * ∫ x : ℝ, u x * cexp (z * x) := by
  rw [← integral_const_mul,
    ← integral_add_right_eq_self (fun y : ℝ ↦ cexp (-(z * c)) * (u y * cexp (z * y))) c]
  congr 1
  ext x
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- The finite Euler product of the earlier primes, in the Laplace variable. -/
private def uniformRowsEuler (T : Finset ℕ) (z : ℂ) : ℂ :=
  ∏ q ∈ T, (1 - cexp (-(z * Real.log q)))

/-- Translating an integrable Laplace integrand keeps it integrable. -/
private theorem uniformRows_integrable_translate {u : ℝ → ℂ} {z : ℂ}
    (hi : Integrable fun x : ℝ ↦ u x * cexp (z * x)) (c : ℝ) :
    Integrable fun x : ℝ ↦ u (x + c) * cexp (z * x) := by
  refine ((hi.comp_add_right c).const_mul (cexp (-(z * c)))).congr (ae_of_all _ fun x ↦ ?_)
  simp only
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- The Laplace transform of the damped stage is the Euler product times that of the empty
stage, wherever the latter integrand is integrable. -/
private theorem uniformRows_laplace_stage (T : Finset ℕ) (hT : ∀ q ∈ T, 1 ≤ q)
    (f : 𝓢(ℝ, ℂ)) {z : ℂ}
    (hi : Integrable fun x : ℝ ↦ dampedStage ∅ f x * cexp (z * x)) :
    (Integrable fun x : ℝ ↦ dampedStage T f x * cexp (z * x)) ∧
      bilateralLaplace (dampedStage T f) z =
        uniformRowsEuler T z * bilateralLaplace (dampedStage ∅ f) z := by
  induction T using Finset.induction_on with
  | empty => exact ⟨hi, by simp [uniformRowsEuler]⟩
  | insert p T hp ih =>
    obtain ⟨hiT, hLT⟩ := ih (fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))
    have hp1 : 0 < p := hT p (Finset.mem_insert_self p T)
    have htr := uniformRows_integrable_translate hiT (Real.log p)
    have heq : (fun x : ℝ ↦ dampedStage (insert p T) f x * cexp (z * x)) =
        fun x ↦ dampedStage T f x * cexp (z * x) -
          dampedStage T f (x + Real.log p) * cexp (z * x) := by
      funext x
      rw [uniformRows_dampedStage_insert T hp1 hp f x, sub_mul]
    refine ⟨by rw [heq]; exact hiT.sub htr, ?_⟩
    have hL : bilateralLaplace (dampedStage (insert p T) f) z =
        ∫ x : ℝ, dampedStage (insert p T) f x * cexp (z * x) := rfl
    have hLT' : bilateralLaplace (dampedStage T f) z =
        ∫ x : ℝ, dampedStage T f x * cexp (z * x) := rfl
    rw [hL, heq, integral_sub hiT htr, uniformRows_laplace_translate, ← hLT', hLT]
    simp only [uniformRowsEuler, Finset.prod_insert hp]
    ring

/-- A stage that vanishes below `c` lies in the weighted space of `StripLaplace` with
weight `exp (|x| / 4)` after damping. -/
private theorem uniformRows_memLp_weighted {T : Finset ℕ} {f : 𝓢(ℝ, ℂ)} {c : ℝ}
    (hm : MemLp (stage T f) 2 volume) (hz : ∀ x, x < c → stage T f x = 0) :
    MemLp (fun x : ℝ ↦ Real.exp (1/4 * |x|) • dampedStage T f x) 2 := by
  have hd : dampedStage T f = fun x ↦ (Real.exp (-x/2) : ℂ) * stage T f x :=
    funext (dampedStage_apply T f)
  rw [hd]
  refine (hm.const_smul (Real.exp (3/4 * |c|))).of_le ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (1/4 * |x|)).aestronglyMeasurable.smul
      ((by fun_prop : Continuous fun x : ℝ ↦ (Real.exp (-x/2) : ℂ)).aestronglyMeasurable.mul
        hm.aestronglyMeasurable)
  · by_cases hx : x < c
    · simp [hz x hx]
    · have hcx : c ≤ x := not_lt.mp hx
      simp only [Pi.smul_apply, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      rw [← mul_assoc, ← Real.exp_add]
      gcongr
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
        nlinarith [abs_nonneg c]
      · rw [abs_of_neg h, abs_of_neg (hcx.trans_lt h)]
        linarith

/-- The fixed window `exp |a| · exp (-(3/8)|x|)` is square integrable. -/
private theorem uniformRows_window_memLp (a : ℝ) :
    MemLp (fun x : ℝ ↦ ((Real.exp |a| * Real.exp (-(3/8 * |x|)) : ℝ) : ℂ)) 2 := by
  have hi := (integrable_exp_neg_mul_abs (c := 3/4) (by norm_num)).const_mul
    (Real.exp |a| ^ 2)
  refine (memLp_two_iff_integrable_sq_norm
    (by fun_prop : Continuous fun x : ℝ ↦
      ((Real.exp |a| * Real.exp (-(3/8 * |x|)) : ℝ) : ℂ)).aestronglyMeasurable).mpr
    (hi.congr (ae_of_all _ fun x ↦ ?_))
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity :
    0 < Real.exp |a| * Real.exp (-(3/8 * |x|))), mul_pow]
  rw [← Real.exp_nat_mul (-(3/8 * |x|))]
  norm_num
  ring_nf

/-- The window as a vector of logarithmic `L²`. -/
private def uniformRowsWindow (a : ℝ) : LogL2 := (uniformRows_window_memLp a).toLp _

/-- The Lp norm of an `L²` vector as the square root of the integral of its square. -/
private theorem uniformRows_norm_eq (G : LogL2) :
    (∫ x, ‖G x‖ ^ (2:ℝ)) ^ (1 / (2:ℝ)) = ‖G‖ := by
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (Lp.memLp G),
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

/-- On the strip `|re z| ≤ 1/8`, the Laplace transform of a damped vector supported above `a`
is bounded by the norm of the vector, with a constant depending only on `a`. -/
private theorem uniformRows_laplace_le (a : ℝ) (F : LogL2)
    (hF : ∀ᵐ x ∂volume, x < a → F x = 0) {z : ℂ} (hz : |z.re| ≤ 1/8) :
    ‖∫ x : ℝ, (Real.exp (-x/2) : ℂ) * F x * cexp (z * x)‖ ≤
      ‖uniformRowsWindow a‖ * ‖F‖ := by
  let W := uniformRowsWindow a
  have hW : (W : ℝ → ℂ) =ᵐ[volume] fun x ↦ ((Real.exp |a| * Real.exp (-(3/8 * |x|)) : ℝ) : ℂ) :=
    (uniformRows_window_memLp a).coeFn_toLp
  have hint : Integrable (fun x ↦ ‖W x‖ * ‖F x‖) := by
    have h := (Lp.memLp W).norm.integrable_mul (Lp.memLp F).norm (p := 2) (q := 2)
    exact h
  have hbound : ∀ᵐ x ∂volume,
      ‖(Real.exp (-x/2) : ℂ) * F x * cexp (z * x)‖ ≤ ‖W x‖ * ‖F x‖ := by
    filter_upwards [hF, hW] with x hx hWx
    by_cases hxa : x < a
    · simp [hx hxa]
    · have hax : a ≤ x := not_lt.mp hxa
      rw [hWx, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < Real.exp |a| * Real.exp (-(3/8 * |x|)))]
      have hre : (z * (x : ℂ)).re = z.re * x := by simp
      rw [hre]
      have key : Real.exp (-x/2) * Real.exp (z.re * x) ≤
          Real.exp |a| * Real.exp (-(3/8 * |x|)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 := abs_le.mp hz
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
          nlinarith [abs_nonneg a]
        · have ha : a < 0 := hax.trans_lt h
          rw [abs_of_neg h, abs_of_neg ha]
          nlinarith
      rw [show Real.exp (-x/2) * ‖F x‖ * Real.exp (z.re * x) =
        (Real.exp (-x/2) * Real.exp (z.re * x)) * ‖F x‖ by ring]
      exact mul_le_mul_of_nonneg_right key (norm_nonneg _)
  calc ‖∫ x : ℝ, (Real.exp (-x/2) : ℂ) * F x * cexp (z * x)‖
      ≤ ∫ x, ‖W x‖ * ‖F x‖ := norm_integral_le_of_norm_le hint hbound
    _ ≤ (∫ x, ‖W x‖ ^ (2:ℝ)) ^ (1 / (2:ℝ)) * (∫ x, ‖F x‖ ^ (2:ℝ)) ^ (1 / (2:ℝ)) :=
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
          (by simpa using Lp.memLp W) (by simpa using Lp.memLp F)
    _ = ‖W‖ * ‖F‖ := by rw [uniformRows_norm_eq, uniformRows_norm_eq]

/-- The lower bound for the Euler product on the vertical line of real part `σ`. -/
private def uniformRowsEulerLower (T : Finset ℕ) (σ : ℝ) : ℝ :=
  ∏ q ∈ T, |1 - Real.exp (-(σ * Real.log q))|

private theorem uniformRows_euler_norm_ge (T : Finset ℕ) (z : ℂ) :
    uniformRowsEulerLower T z.re ≤ ‖uniformRowsEuler T z‖ := by
  rw [uniformRowsEuler, norm_prod, uniformRowsEulerLower]
  gcongr with q _
  have h := abs_norm_sub_norm_le (1 : ℂ) (cexp (-(z * Real.log q)))
  have hre : (-(z * (Real.log q : ℂ))).re = -(z.re * Real.log q) := by
    rw [Complex.neg_re, Complex.re_mul_ofReal]
  rwa [norm_one, Complex.norm_exp, hre] at h

private theorem uniformRows_eulerLower_pos (T : Finset ℕ) (hT : ∀ q ∈ T, 1 < q) {σ : ℝ}
    (hσ : σ ≠ 0) : 0 < uniformRowsEulerLower T σ := by
  apply Finset.prod_pos
  intro q hq
  apply abs_pos.mpr
  intro h
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hT q hq)
  have h1 : Real.exp (-(σ * Real.log q)) = 1 := (sub_eq_zero.mp h).symm
  rw [Real.exp_eq_one_iff, neg_eq_zero] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hσ h2
  · exact hlog.ne' h2

/-- The uniform constant: the window norm divided by the Euler lower bound on the two edges. -/
private def uniformRowsConst (X : ℝ) (T : Finset ℕ) : ℝ :=
  ‖uniformRowsWindow (-Real.log X)‖ /
    min (uniformRowsEulerLower T (1/8)) (uniformRowsEulerLower T (-(1/8)))

/-- The Fourier transform is the two-sided Laplace transform on the imaginary axis. -/
private theorem uniformRows_fourier_eq_laplace (g : ℝ → ℂ) (ξ : ℝ) :
    𝓕 g ξ = bilateralLaplace g ((-(2 * Real.pi * ξ) : ℝ) * I) := by
  rw [Real.fourier_real_eq, bilateralLaplace]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]
  congr 1
  push_cast
  ring_nf

/-- The bound for one smooth stage vector, at every real frequency. -/
private theorem uniformRows_fourier_empty_le {X : ℝ} (hX : 0 < X) (T : Finset ℕ)
    (hT : ∀ q ∈ T, 1 < q) (f : 𝓢(ℝ, ℂ)) (hf : f 0 = 0) (h0 : (𝓕 f) 0 = 0)
    (hb : ∀ y : ℝ, X / (∏ q ∈ T, (q : ℝ)) < |y| → (𝓕 f) y = 0)
    (F : LogL2) (hF : F =ᵐ[volume] stage T f) (ξ : ℝ) :
    ‖𝓕 (dampedStage ∅ f) ξ‖ ≤ uniformRowsConst X T * ‖F‖ := by
  have hT1 : ∀ q ∈ T, 1 ≤ q := fun q hq ↦ (hT q hq).le
  have hP : 0 < ∏ q ∈ T, (q : ℝ) := Finset.prod_pos fun q hq ↦ by
    exact_mod_cast zero_lt_one.trans (hT q hq)
  have hU : 0 < X / ∏ q ∈ T, (q : ℝ) := div_pos hX hP
  have hb0 : ∀ y : ℝ, X / (∏ q ∈ T, (q : ℝ)) / (∏ q ∈ (∅ : Finset ℕ), (q : ℝ)) < |y| →
      (𝓕 f) y = 0 := by
    simpa using hb
  -- the two profiles lie in the weighted space
  have hg := uniformRows_memLp_weighted
    (stage_memLp_and_dampedStage_integrable hU ∅ (by simp) hf h0 hb0).1
    (fun x hx ↦ stage_eq_zero_before_box hU ∅ (by simp) h0 hb0 hx)
  have hdiff := differentiableOn_bilateralLaplace hg
  have hsupp : ∀ᵐ x ∂volume, x < -Real.log X → F x = 0 := by
    filter_upwards [hF] with x hx hxa
    exact hx.trans (stage_eq_zero_before_box hX T hT1 h0 hb hxa)
  -- the Laplace transform of the stage is bounded by the norm of `F`
  have hstage (z : ℂ) (hz : |z.re| ≤ 1/8) :
      ‖bilateralLaplace (dampedStage T f) z‖ ≤ ‖uniformRowsWindow (-Real.log X)‖ * ‖F‖ := by
    have he : bilateralLaplace (dampedStage T f) z =
        ∫ x : ℝ, (Real.exp (-x/2) : ℂ) * F x * cexp (z * x) := by
      refine integral_congr_ae ?_
      filter_upwards [hF] with x hx
      rw [hx, dampedStage_apply]
    rw [he]
    exact uniformRows_laplace_le _ F hsupp hz
  have hβ₁ := uniformRows_eulerLower_pos T hT (σ := 1/8) (by norm_num)
  have hβ₂ := uniformRows_eulerLower_pos T hT (σ := -(1/8)) (by norm_num)
  set β := min (uniformRowsEulerLower T (1/8)) (uniformRowsEulerLower T (-(1/8)))
  have hβ : 0 < β := lt_min hβ₁ hβ₂
  -- on the two edges
  have hedge (z : ℂ) (hz : z.re = 1/8 ∨ z.re = -(1/8)) :
      ‖bilateralLaplace (dampedStage ∅ f) z‖ ≤ uniformRowsConst X T * ‖F‖ := by
    have hzre : |z.re| ≤ 1/8 := by rcases hz with h | h <;> rw [h] <;> norm_num
    have hlt : |z.re| < 1/4 := hzre.trans_lt (by norm_num)
    have hid := (uniformRows_laplace_stage T hT1 f (integrable_mul_cexp_of_memLp_exp_abs hg hlt)).2
    have hE : β ≤ ‖uniformRowsEuler T z‖ := by
      refine le_trans ?_ (uniformRows_euler_norm_ge T z)
      rcases hz with h | h <;> rw [h]
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hEpos : 0 < ‖uniformRowsEuler T z‖ := hβ.trans_le hE
    have key : ‖uniformRowsEuler T z‖ * ‖bilateralLaplace (dampedStage ∅ f) z‖ ≤
        ‖uniformRowsWindow (-Real.log X)‖ * ‖F‖ := by
      rw [← norm_mul, ← hid]
      exact hstage z hzre
    rw [uniformRowsConst, div_mul_eq_mul_div, le_div_iff₀ hβ]
    calc ‖bilateralLaplace (dampedStage ∅ f) z‖ * β
        ≤ ‖bilateralLaplace (dampedStage ∅ f) z‖ * ‖uniformRowsEuler T z‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact key
  -- boundedness on the strip, for the Phragmén–Lindelöf principle
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : ℂ, |z.re| ≤ 1/8 →
      ‖bilateralLaplace (dampedStage ∅ f) z‖ ≤ M := by
    have hexp : MemLp (fun x : ℝ ↦ Real.exp (-(1/8 * |x|))) 2 := by
      refine (memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (-(1/8 * |x|))).aestronglyMeasurable).mpr
        ((integrable_exp_neg_mul_abs (c := 1/4) (by norm_num)).congr (ae_of_all _ fun x ↦ ?_))
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hI : Integrable (fun x : ℝ ↦ ‖Real.exp (1/4 * |x|) • dampedStage ∅ f x‖ *
        Real.exp (-(1/8 * |x|))) :=
      hg.norm.integrable_mul hexp (p := 2) (q := 2)
    refine ⟨∫ x : ℝ, ‖Real.exp (1/4 * |x|) • dampedStage ∅ f x‖ * Real.exp (-(1/8 * |x|)),
      fun z hz ↦ ?_⟩
    refine norm_integral_le_of_norm_le hI (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
    have hre : (z * (x : ℂ)).re = z.re * x := by simp
    rw [hre]
    have k : Real.exp (z.re * x) ≤ Real.exp (1/4 * |x|) * Real.exp (-(1/8 * |x|)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := abs_le.mp hz
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
        nlinarith
      · rw [abs_of_neg h]
        nlinarith
    calc ‖dampedStage ∅ f x‖ * Real.exp (z.re * x)
        ≤ ‖dampedStage ∅ f x‖ * (Real.exp (1/4 * |x|) * Real.exp (-(1/8 * |x|))) := by gcongr
      _ = _ := by ring
  -- the Phragmén–Lindelöf principle on the strip
  have hcl : DiffContOnCl ℂ (bilateralLaplace (dampedStage ∅ f))
      (re ⁻¹' Ioo (-(1/8)) (1/8)) := by
    refine DifferentiableOn.diffContOnCl (hdiff.mono ?_)
    rw [closure_preimage_re, closure_Ioo (by norm_num)]
    intro z hz
    exact (abs_le.mpr ⟨hz.1, hz.2⟩).trans_lt (by norm_num)
  have hPL := PhragmenLindelof.vertical_strip (a := -(1/8)) (b := 1/8)
    (C := uniformRowsConst X T * ‖F‖) hcl
    ⟨0, by positivity, 0, Asymptotics.IsBigO.of_bound M (eventually_inf_principal.mpr
      (Eventually.of_forall fun z hz ↦ by
        simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
        exact hM z (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)))⟩
    (fun z hz ↦ hedge z (Or.inr hz)) (fun z hz ↦ hedge z (Or.inl hz))
    (z := ((-(2 * Real.pi * ξ) : ℝ) * I)) (by simp) (by simp)
  rw [uniformRows_fourier_eq_laplace]
  exact hPL

/-- Paper: (11.3.1.3)–(11.3.1.4), pp. 494–496. On the closed rational fixed-box stage of the
earlier primes `T`, the normalized packet rows are bounded by one constant, for every fresh
prime `p` and every mode `n`, including the zero mode.
The constant depends only on the box `X` and on `T`. The proof uses no lower bound for linear
forms in logarithms: on the closed stage the row is the empty-stage Laplace transform on the
imaginary axis, and the Phragmén–Lindelöf principle bounds it by its values on the lines of
real part `±1/8`, where every earlier Euler factor is bounded below at every height.
Deviation: as for `packetRow`, the rational trivial-angular specialization with the
unweighted logarithmic `L²`. -/
theorem exists_packetRow_closedStage_bound {X : ℝ} (hX : 0 < X) (T : Finset ℕ)
    (hT : ∀ q ∈ T, q.Prime) :
    ∃ C : ℝ, ∀ p : ℕ, p.Prime → p ∉ T → ∀ n : ℤ,
      ∀ F ∈ closedStageSubmodule X T (fun q hq ↦ (hT q hq).one_lt.le),
        ‖packetRow X T p n F‖ ≤ C * ‖F‖ := by
  refine ⟨uniformRowsConst X T, fun p hp hpT n F hF ↦ ?_⟩
  have hT1 : ∀ q ∈ T, 1 < q := fun q hq ↦ (hT q hq).one_lt
  have hclosed : IsClosed {G : LogL2 | ‖packetRow X T p n G‖ ≤ uniformRowsConst X T * ‖G‖} :=
    isClosed_le (packetRow X T p n).continuous.norm (continuous_const.mul continuous_norm)
  refine closure_minimal (fun G hG ↦ ?_) hclosed
    ((mem_closedStageSubmodule_iff X T _ F).mp hF)
  obtain ⟨f, hf, h0, hb, hG⟩ := (mem_stageGenerators_iff X T G).mp hG
  change ‖packetRow X T p n G‖ ≤ uniformRowsConst X T * ‖G‖
  rw [packetRow_stage hX T hT hp hpT f hf h0 hb G hG]
  exact uniformRows_fourier_empty_le hX T hT1 f hf h0 hb G hG _

end RiemannMasullo.RationalPacket
