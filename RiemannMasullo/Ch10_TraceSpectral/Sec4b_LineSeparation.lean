module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec3_TraceClass
import RiemannMasullo.Ch12_TraceGeometric.Sec5
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Polynomial separation of the zeros on a line and the Mellin transforms of the tests

Theorem 10.4.3.5(2), p. 472, on the line (`α = 0`) implies, for `s > 3`, bounds of the form
`|M'(γ)| ≤ C h^θ` at a zero `γ` whose nearest zero of the same angular type is at distance `h`,
where `M` is the Mellin transform of the test on the line (`Sec4b_StripSpacing`). This file
compares such bounds, for every test at once, with the statement `LinePolySep` that distinct
zeros of one angular type on the line are polynomially separated.

* `forall_lineMellinSpacing_of_linePolySep`: polynomial separation gives the bound for every test
  and every exponent `θ > 0`. The Mellin transform and its derivative decay faster than any power
  of the height and of the size `κ` of `exists_spectralLevel`, which bounds the archimedean
  parameters of the type (`heckeArchSize`).
* `lineTypeSep_of_forall_spacing`: conversely, if the bound holds for every test, at the pairs of
  zeros singled out by any relation `P`, then the zeros of each angular type are polynomially
  separated at those pairs. If not, there are pairs of zeros of the type `ω` at heights
  `|γ_k| → ∞` with gaps `h_k (1 + |γ_k|)^{N_k} → 0` for every `N_k`; the test
  `conj (χ ω) · f(L) · ∑ c_k e^{-i γ_k L}`, with a bump `f` and coefficients `c_k` that decay
  faster than any power of the height but slowly against `h_k^θ`, breaks the bound
  (`lineSep_glidingHump`). The zeros of one type at bounded height are finitely many, so the
  heights can be chosen sparse and the term `k = m` dominates at `γ_m`.
* `linePolySep_test_of_forall_spacing` takes finitely many types at once, so it gives the clause
  of `LinePolySep` for every test that sees finitely many angular types, and
  `linePolySep_iff_forall_lineMellinSpacing_of_finite` is the equivalence when every test does.

For a test that sees infinitely many angular types the converse needs a test that sees all the
failing types, `∑ c_k conj (χ ω_k) e^{-i γ_k L} f(L)` with infinitely many characters.
`Sec4b_LineSepTypes` builds such a test, given a norm section, and proves the equivalence
`linePolySep_iff_forall_lineMellinSpacing` without the finiteness hypothesis. This file does not
import `Sec4b_Isolated`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory NumberField Set
open scoped NNReal Topology FourierTransform

namespace RiemannMasullo

set_option quotPrecheck false

section Real

open scoped ContDiff

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
A smooth compactly supported profile whose first moment is not zero: a bump on `(1/2, 3/2)`.
Reconstruction: The paper does not state this; it is the profile of the gliding-hump tests here
and in `Sec4b_LineSepTypes`. -/
theorem lineSep_profile :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∫ t : ℝ, (t : ℂ) * f t) ≠ 0 := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun t ↦ (b t : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, ?_⟩
  have hreal : (∫ t : ℝ, (t : ℂ) * (b t : ℂ)) = ((∫ t : ℝ, t * b t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by push_cast; ring)
  rw [hreal, Complex.ofReal_ne_zero]
  have hnn : 0 ≤ fun t : ℝ ↦ t * b t := by
    intro t
    by_cases ht : b t = 0
    · simp [ht]
    · have hmem : t ∈ Metric.ball (1 : ℝ) (1 / 2) := by
        rw [← b.support_eq]; exact ht
      rw [Real.ball_eq_Ioo] at hmem
      exact mul_nonneg (by linarith [hmem.1]) b.nonneg
  have hint : Integrable fun t : ℝ ↦ t * b t :=
    (continuous_id.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  refine ((integral_pos_iff_support_of_nonneg hnn hint).mpr ?_).ne'
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    (measure_mono fun t ht ↦ ?_)
  have hpos : 0 < b t := b.pos_of_mem_ball ht
  rw [Real.ball_eq_Ioo] at ht
  exact (mul_pos (by linarith [ht.1]) hpos).ne'

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
The Fourier transform `v ↦ ∫ e^{ivt} g(t) dt` of a smooth compactly supported function decays
faster than any power of `|v|`.
Reconstruction: The paper does not state this; it is the decay of a Fourier transform. -/
theorem lineSep_fourier_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (n : ℕ) : ∃ A : ℝ, ∀ v : ℝ,
      |v| ^ n * ‖∫ t : ℝ, Complex.exp (↑(v * t) * Complex.I) * g t‖ ≤ A := by
  have hint (k : ℕ) : Integrable (iteratedDeriv k g) := by
    have hfun : iteratedDeriv k g = fun x ↦ iteratedFDeriv ℝ k g x (fun _ ↦ 1) :=
      funext fun x ↦ iteratedDeriv_eq_iteratedFDeriv
    refine (hg.continuous_iteratedDeriv k (by exact_mod_cast le_top)).integrable_of_hasCompactSupport ?_
    rw [hfun]
    exact (hgc.iteratedFDeriv k).comp_left
      (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℂ ↦ L fun _ ↦ 1) rfl
  have hbd := Real.one_add_pow_mul_norm_fourier_le (n := n) (hg.of_le (by exact_mod_cast le_top))
    (fun k _ ↦ hint k)
  refine ⟨(2 * Real.pi) ^ n * ((∫ v, ‖g v‖) + ((2 * Real.pi) ^ n)⁻¹ *
    ∫ v, ‖iteratedDeriv n g v‖), fun v ↦ ?_⟩
  have hJ : (∫ t : ℝ, Complex.exp (↑(v * t) * Complex.I) * g t) = 𝓕 g (-v / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [smul_eq_mul]
    congr 3
    field_simp
  rw [hJ]
  have h1 := hbd (-v / (2 * Real.pi))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hv : |v| ^ n = (2 * Real.pi) ^ n * |-v / (2 * Real.pi)| ^ n := by
    rw [abs_div, abs_neg, abs_of_pos hpi, div_pow, mul_div_cancel₀ _ (pow_pos hpi n).ne']
  rw [hv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hpi.le n)
  refine le_trans ?_ h1
  nlinarith [norm_nonneg (𝓕 g (-v / (2 * Real.pi)))]

/-- The iterated derivatives of `t ↦ e^{-iγt}`. -/
private theorem lineSep_iteratedDeriv_exp (γ : ℝ) (p : ℕ) :
    iteratedDeriv p (fun t : ℝ ↦ Complex.exp (↑(-(γ * t)) * Complex.I)) =
      fun t ↦ (-(γ : ℂ) * Complex.I) ^ p * Complex.exp (↑(-(γ * t)) * Complex.I) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h : HasDerivAt (fun t : ℝ ↦ Complex.exp (↑(-(γ * t)) * Complex.I))
        (Complex.exp (↑(-(γ * t)) * Complex.I) * (-(γ : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (↑(-(γ * t)) * Complex.I : ℂ)) (-(γ : ℂ) * Complex.I) t := by
        have := ((hasDerivAt_id (t : ℂ)).const_mul (-(γ : ℂ) * Complex.I)).comp_ofReal
        convert this using 1
        · funext u; simp only [id]; push_cast; ring
        · simp
      exact h1.cexp
    rw [(h.const_mul ((-(γ : ℂ) * Complex.I) ^ p)).deriv]
    ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
A series `∑ c_k e^{-i γ_k t}` whose coefficients decay faster than any power of `1 + |γ_k|`
is a smooth function of `t`.
Reconstruction: The paper does not state this; it is term-by-term differentiation of a series. -/
theorem lineSep_series_contDiff {c γ : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hs : ∀ p : ℕ, Summable fun k ↦ c k * (1 + |γ k|) ^ p) :
    ContDiff ℝ ∞ fun t : ℝ ↦ ∑' k, (c k : ℂ) * Complex.exp (↑(-(γ k * t)) * Complex.I) := by
  refine contDiff_tsum (v := fun p k ↦ c k * (1 + |γ k|) ^ p) (fun k ↦ ?_) (fun p _ ↦ hs p) ?_
  · exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_id).neg)).mul contDiff_const).cexp
  · intro p k t _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
      lineSep_iteratedDeriv_exp]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc k),
      norm_neg, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith) p) (hc k)

/-- The first moment of the modulated profile `f(t) ∑ c_k e^{-i γ_k t}`, against `e^{iut}`, term by
term. -/
private theorem lineSep_integral_series {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {c γ : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (hs : Summable c) (u : ℝ) :
    (∫ t : ℝ, (t : ℂ) * (f t * ∑' k, (c k : ℂ) * Complex.exp (↑(-(γ k * t)) * Complex.I)) *
        Complex.exp (↑(u * t) * Complex.I)) =
      ∑' k, (c k : ℂ) * ∫ t : ℝ, Complex.exp (↑((u - γ k) * t) * Complex.I) * ((t : ℂ) * f t) := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) * f t
  have hgc : HasCompactSupport g := hfc.mul_left
  have hgcont : Continuous g := Complex.continuous_ofReal.mul hf
  let F (k : ℕ) (t : ℝ) : ℂ := (c k : ℂ) * (Complex.exp (↑((u - γ k) * t) * Complex.I) * g t)
  have hFi (k : ℕ) : Integrable (F k) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hgc.mul_left).mul_left
  have hFn (k : ℕ) (t : ℝ) : ‖F k t‖ = c k * ‖g t‖ := by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc k),
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsum : Summable fun k ↦ ∫ t, ‖F k t‖ := by
    simp_rw [hFn, integral_const_mul]
    exact hs.mul_right _
  have hpt (t : ℝ) : (t : ℂ) * (f t * ∑' k, (c k : ℂ) * Complex.exp (↑(-(γ k * t)) * Complex.I)) *
      Complex.exp (↑(u * t) * Complex.I) = ∑' k, F k t := by
    have h1 (k : ℕ) : F k t = (g t * Complex.exp (↑(u * t) * Complex.I)) *
        ((c k : ℂ) * Complex.exp (↑(-(γ k * t)) * Complex.I)) := by
      have he : Complex.exp (↑((u - γ k) * t) * Complex.I) =
          Complex.exp (↑(u * t) * Complex.I) * Complex.exp (↑(-(γ k * t)) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [F, he]
      ring
    simp_rw [h1, tsum_mul_left, g]
    ring
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hFi hsum]
  simp_rw [F, integral_const_mul]
  rfl

/-- Gliding hump. Let `J` be a function with `J 0 ≠ 0` that decays faster than any power, and let
`Pair γ h` be a relation, with `h ≥ 0`, that holds for pairs with `|γ|` arbitrarily large and
`h (1 + |γ|)^N` arbitrarily small, for every `N`. Then there are such pairs `(γ_k, h_k)` and
coefficients `c_k ≥ 0` decaying faster than any power of `1 + |γ_k|`, such that the sums
`∑_k c_k J(γ_m - γ_k)` are not `O(h_m^θ)`. The heights are chosen sparse, so that the term
`k = m` dominates: `|∑_k c_k J(γ_m - γ_k)| ≥ c_m |J 0| / 2 ≥ 2^m h_m^θ |J 0| / 2`. -/
private theorem lineSep_glidingHump {Pair : ℝ → ℝ → Prop} {θ : ℝ} (hθ : 0 < θ) {J : ℝ → ℂ}
    (hJ0 : J 0 ≠ 0) (hJd : ∀ n : ℕ, ∃ A : ℝ, ∀ v : ℝ, |v| ^ n * ‖J v‖ ≤ A)
    (hh : ∀ γ h, Pair γ h → 0 ≤ h)
    (hesc : ∀ (N : ℕ) (T ε : ℝ), 0 < ε →
      ∃ γ h : ℝ, Pair γ h ∧ T ≤ |γ| ∧ h * (1 + |γ|) ^ N < ε) :
    ∃ γ c h : ℕ → ℝ, (∀ k, Pair (γ k) (h k)) ∧ (∀ k, 0 ≤ c k) ∧
      (∀ p : ℕ, Summable fun k ↦ c k * (1 + |γ k|) ^ p) ∧
      ∀ C : ℝ, ∃ m, C * h m ^ θ < ‖∑' k, (c k : ℂ) * J (γ m - γ k)‖ := by
  obtain ⟨J₁, hJ₁⟩ := hJd 0
  simp only [pow_zero, one_mul] at hJ₁
  set j₀ := ‖J 0‖ with hj₀
  have hj₀pos : 0 < j₀ := norm_pos_iff.mpr hJ0
  have hJ₁pos : 0 < J₁ := hj₀pos.trans_le (hJ₁ 0)
  set ρ : ℝ := min (1 / 2) (j₀ / (8 * J₁)) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρJ : ρ * J₁ ≤ j₀ / 8 := by
    have h := min_le_right (1 / 2 : ℝ) (j₀ / (8 * J₁))
    calc ρ * J₁ ≤ j₀ / (8 * J₁) * J₁ := mul_le_mul_of_nonneg_right h hJ₁pos.le
      _ = j₀ / 8 := by field_simp
  -- One step of the construction.
  have hstep : ∀ (m : ℕ) (cp H : ℝ), 0 < cp → 0 ≤ H → ∃ γ h c : ℝ, Pair γ h ∧ 0 < c ∧
      c ≤ ρ * cp ∧ c ≤ (1 / 2) ^ m ∧ 2 * H + 1 ≤ |γ| ∧
      (∀ p ≤ m, c * (1 + |γ|) ^ p ≤ (1 / 2) ^ m) ∧
      (∀ v : ℝ, |γ| / 2 ≤ |v| → ‖J v‖ ≤ c * j₀ / 8) ∧ 2 ^ m * h ^ θ ≤ c := by
    intro m cp H hcp hH
    set δ : ℝ := min ((1 / 2) ^ m) (ρ * cp) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (mul_pos hρ0 hcp)
    obtain ⟨A, hA⟩ := hJd (m + 1)
    have hA0 : 0 ≤ A := (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)).trans (hA 0)
    set N : ℕ := ⌈(m : ℝ) / θ⌉₊ with hN
    have hNθ : (m : ℝ) ≤ N * θ := (div_le_iff₀ hθ).mp (Nat.le_ceil _)
    set ε : ℝ := (δ * (1 / 2) ^ m) ^ θ⁻¹ with hε
    have hε0 : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
    have hεθ : ε ^ θ = δ * (1 / 2) ^ m := Real.rpow_inv_rpow (by positivity) hθ.ne'
    set T : ℝ := max (max 1 (2 * H + 1)) (8 * A * 2 ^ (2 * m + 1) / (δ * j₀)) with hT
    obtain ⟨γ, h, hP, hTγ, hhR⟩ := hesc N T ε hε0
    have hγ1 : 1 ≤ |γ| := (le_max_left _ _).trans ((le_max_left _ _).trans hTγ)
    have hγH : 2 * H + 1 ≤ |γ| := (le_max_right _ _).trans ((le_max_left _ _).trans hTγ)
    have hγA : 8 * A * 2 ^ (2 * m + 1) / (δ * j₀) ≤ |γ| := (le_max_right _ _).trans hTγ
    set R : ℝ := 1 + |γ| with hR
    have hR1 : 1 ≤ R := by linarith [abs_nonneg γ]
    have hR0 : 0 < R := by linarith
    have hRm : 1 ≤ R ^ m := one_le_pow₀ hR1
    refine ⟨γ, h, δ / R ^ m, hP, by positivity, ?_, ?_, hγH, ?_, ?_, ?_⟩
    · exact (div_le_self hδ0.le hRm).trans (min_le_right _ _)
    · exact (div_le_self hδ0.le hRm).trans (min_le_left _ _)
    · intro p hp
      calc δ / R ^ m * R ^ p ≤ δ / R ^ m * R ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hp) (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
        _ ≤ _ := min_le_left _ _
    · intro v hv
      have hv0 : 0 < |γ| / 2 := by linarith
      have h1 : ‖J v‖ * (|γ| / 2) ^ (m + 1) ≤ A := by
        calc ‖J v‖ * (|γ| / 2) ^ (m + 1) ≤ ‖J v‖ * |v| ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0.le hv _) (norm_nonneg _)
          _ = |v| ^ (m + 1) * ‖J v‖ := mul_comm _ _
          _ ≤ A := hA v
      have hRle : R ^ m ≤ 2 ^ m * |γ| ^ m := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hR0.le (by linarith) m
      have hA' : 8 * A * 2 ^ (2 * m + 1) ≤ |γ| * (δ * j₀) := by
        rwa [div_le_iff₀ (by positivity)] at hγA
      have key : A * (8 * R ^ m * 2 ^ (m + 1)) ≤ δ * j₀ * |γ| ^ (m + 1) := by
        calc A * (8 * R ^ m * 2 ^ (m + 1)) ≤ A * (8 * (2 ^ m * |γ| ^ m) * 2 ^ (m + 1)) := by
              gcongr
          _ = (8 * A * 2 ^ (2 * m + 1)) * |γ| ^ m := by ring
          _ ≤ (|γ| * (δ * j₀)) * |γ| ^ m := by gcongr
          _ = δ * j₀ * |γ| ^ (m + 1) := by ring
      have h2 : A ≤ δ / R ^ m * j₀ / 8 * (|γ| / 2) ^ (m + 1) := by
        have he : δ / R ^ m * j₀ / 8 * (|γ| / 2) ^ (m + 1) =
            δ * j₀ * |γ| ^ (m + 1) / (8 * R ^ m * 2 ^ (m + 1)) := by
          rw [div_pow]
          field_simp
        rw [he, le_div_iff₀ (by positivity)]
        exact key
      exact le_of_mul_le_mul_right (h1.trans h2) (by positivity)
    · have hlt : h < ε / R ^ N := (lt_div_iff₀ (by positivity)).mpr hhR
      have hhθ : h ^ θ ≤ ε ^ θ / R ^ m := by
        calc h ^ θ ≤ (ε / R ^ N) ^ θ := Real.rpow_le_rpow (hh _ _ hP) hlt.le hθ.le
          _ = ε ^ θ / (R ^ N) ^ θ := Real.div_rpow hε0.le (by positivity) θ
          _ ≤ ε ^ θ / R ^ m := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            rw [← Real.rpow_natCast_mul hR0.le, ← Real.rpow_natCast R m]
            exact Real.rpow_le_rpow_of_exponent_le hR1 hNθ
      calc 2 ^ m * h ^ θ ≤ 2 ^ m * (ε ^ θ / R ^ m) := by gcongr
        _ = δ / R ^ m := by
          rw [hεθ, one_div, inv_pow]
          field_simp
  -- The construction.
  choose! γf hf cf hspec using hstep
  let st : ℕ → ℝ × ℝ := fun k ↦
    Nat.rec ((1 : ℝ), (0 : ℝ)) (fun m s ↦ (cf m s.1 s.2, |γf m s.1 s.2|)) k
  have hstS (k : ℕ) : st (k + 1) = (cf k (st k).1 (st k).2, |γf k (st k).1 (st k).2|) := rfl
  have hpos : ∀ k, 0 < (st k).1 ∧ 0 ≤ (st k).2 := by
    intro k
    induction k with
    | zero => exact ⟨one_pos, le_rfl⟩
    | succ k ih => rw [hstS]; exact ⟨(hspec k _ _ ih.1 ih.2).2.1, abs_nonneg _⟩
  let γ : ℕ → ℝ := fun k ↦ γf k (st k).1 (st k).2
  let h : ℕ → ℝ := fun k ↦ hf k (st k).1 (st k).2
  let c : ℕ → ℝ := fun k ↦ cf k (st k).1 (st k).2
  have hs (k : ℕ) := hspec k (st k).1 (st k).2 (hpos k).1 (hpos k).2
  have hc0 (k : ℕ) : 0 < c k := (hs k).2.1
  have hcS (k : ℕ) : c (k + 1) ≤ ρ * c k := (hs (k + 1)).2.2.1
  have hcp (k : ℕ) : c k ≤ (1 / 2) ^ k := (hs k).2.2.2.1
  have hγS (k : ℕ) : 2 * |γ k| + 1 ≤ |γ (k + 1)| := (hs (k + 1)).2.2.2.2.1
  have hγlt : ∀ j m, j < m → 2 * |γ j| + 1 ≤ |γ m| := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => exact hγS j
    | succ m _ ih => linarith [hγS m, abs_nonneg (γ m)]
  have htail (m : ℕ) : ∀ j, c (j + (m + 1)) ≤ ρ ^ (j + 1) * c m := by
    intro j
    induction j with
    | zero => simpa using hcS m
    | succ j ih =>
      calc c (j + 1 + (m + 1)) = c (j + (m + 1) + 1) := by ring_nf
        _ ≤ ρ * c (j + (m + 1)) := hcS _
        _ ≤ ρ * (ρ ^ (j + 1) * c m) := mul_le_mul_of_nonneg_left ih hρ0.le
        _ = ρ ^ (j + 1 + 1) * c m := by ring
  have hsumm (p : ℕ) : Summable fun k ↦ c k * (1 + |γ k|) ^ p := by
    refine (summable_nat_add_iff p).mp ?_
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hc0 _).le (by positivity))
      (fun k ↦ ?_) summable_geometric_two
    calc c (k + p) * (1 + |γ (k + p)|) ^ p ≤ (1 / 2) ^ (k + p) := (hs (k + p)).2.2.2.2.2.1 p (by omega)
      _ ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hcsum : Summable c := by simpa using hsumm 0
  refine ⟨γ, c, h, fun k ↦ (hs k).1, fun k ↦ (hc0 k).le, hsumm, fun C ↦ ?_⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / (j₀ / 2)) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨m, ?_⟩
  -- The sum is at least `c_m |J 0| / 2`.
  set a : ℕ → ℂ := fun k ↦ (c k : ℂ) * J (γ m - γ k) with ha
  have hanorm (k : ℕ) : ‖a k‖ = c k * ‖J (γ m - γ k)‖ := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 k).le]
  have hasum : Summable fun k ↦ ‖a k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [hanorm]; exact mul_le_mul_of_nonneg_left (hJ₁ _) (hc0 k).le)
      (hcsum.mul_right J₁)
  have hsplit := (hasum.of_norm).sum_add_tsum_nat_add (m + 1)
  rw [Finset.sum_range_succ] at hsplit
  have ham : a m = (c m : ℂ) * J 0 := by simp only [a, sub_self]
  have hfront : ‖∑ k ∈ Finset.range m, a k‖ ≤ c m * j₀ / 4 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range m, ‖a k‖ ≤ ∑ k ∈ Finset.range m, (1 / 2) ^ k * (c m * j₀ / 8) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          rw [hanorm]
          refine mul_le_mul (hcp k) ((hs m).2.2.2.2.2.2.1 _ ?_) (norm_nonneg _) (by positivity)
          have h1 := hγlt k m hkm
          have h2 := abs_sub_abs_le_abs_sub (γ m) (γ k)
          linarith [abs_nonneg (γ k)]
      _ = (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) * (c m * j₀ / 8) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (c m * j₀ / 8) := mul_le_mul_of_nonneg_right (sum_geometric_two_le m)
          (by positivity [hc0 m])
      _ = c m * j₀ / 4 := by ring
  have hback : ‖∑' j, a (j + (m + 1))‖ ≤ c m * j₀ / 4 := by
    have hsum' : Summable fun j ↦ ‖a (j + (m + 1))‖ := (summable_nat_add_iff (m + 1)).mpr hasum
    have hgeo : Summable fun j : ℕ ↦ ρ ^ (j + 1) * (c m * J₁) :=
      ((summable_geometric_of_lt_one hρ0.le (by linarith)).mul_left (ρ * (c m * J₁))).congr
        fun j ↦ by ring
    refine (norm_tsum_le_tsum_norm hsum').trans ?_
    calc ∑' j, ‖a (j + (m + 1))‖ ≤ ∑' j : ℕ, ρ ^ (j + 1) * (c m * J₁) := by
          refine hsum'.tsum_le_tsum (fun j ↦ ?_) hgeo
          rw [hanorm]
          calc c (j + (m + 1)) * ‖J (γ m - γ (j + (m + 1)))‖ ≤ (ρ ^ (j + 1) * c m) * J₁ :=
                mul_le_mul (htail m j) (hJ₁ _) (norm_nonneg _) (by positivity [hc0 m])
            _ = ρ ^ (j + 1) * (c m * J₁) := by ring
      _ = ρ * (1 - ρ)⁻¹ * (c m * J₁) := by
          rw [tsum_mul_right]
          congr 1
          simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hρ0.le (by linarith)]
          ring
      _ ≤ 2 * ρ * (c m * J₁) := by
          have h1 : (1 - ρ)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]
            linarith
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left h1 hρ0.le).trans_eq (mul_comm _ _))
            (mul_nonneg (hc0 m).le hJ₁pos.le)
      _ = 2 * (ρ * J₁) * c m := by ring
      _ ≤ 2 * (j₀ / 8) * c m := by gcongr; exact (hc0 m).le
      _ = c m * j₀ / 4 := by ring
  have hlow : c m * j₀ / 2 ≤ ‖∑' k, a k‖ := by
    have he : a m = ∑' k, a k - ∑ k ∈ Finset.range m, a k - ∑' j, a (j + (m + 1)) := by
      rw [← hsplit]; ring
    have hn : ‖a m‖ = c m * j₀ := by
      rw [ham, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 m).le]
    have h3 : ‖a m‖ ≤ ‖∑' k, a k‖ + ‖∑ k ∈ Finset.range m, a k‖ + ‖∑' j, a (j + (m + 1))‖ := by
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  have hhm : 2 ^ m * h m ^ θ ≤ c m := (hs m).2.2.2.2.2.2.2
  have hθ0 : 0 ≤ h m ^ θ := Real.rpow_nonneg (hh _ _ (hs m).1) θ
  have hCm : C < 2 ^ m * (j₀ / 2) := (div_lt_iff₀ (by positivity)).mp hm
  rcases hθ0.eq_or_lt with h0 | hpos'
  · rw [← h0, mul_zero]
    exact lt_of_lt_of_le (by positivity [hc0 m]) hlow
  · calc C * h m ^ θ < 2 ^ m * (j₀ / 2) * h m ^ θ := mul_lt_mul_of_pos_right hCm hpos'
      _ = (2 ^ m * h m ^ θ) * (j₀ / 2) := by ring
      _ ≤ c m * (j₀ / 2) := mul_le_mul_of_nonneg_right hhm (by positivity)
      _ = c m * j₀ / 2 := by ring
      _ ≤ _ := hlow

end Real

/-! ## The adelic side -/

section Adelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "lorder(" χ ", " a ", " p ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (p).1))
    (((a : ℝ) : ℂ) + (((p).2 : ℝ) : ℂ) * Complex.I)
local notation "mellin(" φ ", " η ", " w ")" =>
  (∫ g : C𝔽, (φ).val g * ideleClassNormTwist (η) (w) g ∂μ𝔽)

open Classical in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the size in which the spacing of the zeros is
measured). The archimedean size of a unitary idele class character: the sum over the infinite
places of the moduli of its imaginary radial exponents and of its integer angular weights
(`realHeckeCharacter_parameters`, `complexHeckeCharacter_parameters`). Together with the height
`|γ|` it plays the role of the archimedean analytic conductor. For a character trivial on the
image of a norm section it is at most a constant times `1 + κ ψ`, for the size function `κ` of
`exists_spectralLevel`.
Reconstruction: The paper does not define this; it is the archimedean part of the analytic
conductor (B.4.2.3), p. 614, in the parameters that the library gives. -/
def heckeArchSize (ψ : PontryaginDual C𝔽) : ℝ :=
  ∑ w : InfinitePlace F, if hw : w.IsReal then
      ‖(realHeckeCharacter_parameters ψ w hw).exists.choose.1‖
    else
      ‖(complexHeckeCharacter_parameters ψ w
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose.1‖ +
        |((complexHeckeCharacter_parameters ψ w
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose.2 : ℝ)|

/-- Paper: Theorem 10.4.3.5(2), p. 472 (what the theorem asks of the zeros on the line, #7406).
Named statement S₁ (open): polynomial separation of the zeros on the line `Re = a`. For
every test `φ` there are `c > 0` and `N` such that any two distinct zeros `a + iγ`, `a + iγ'` of
the completed Hecke `L`-function of one angular type `ω` that the test sees satisfy
`|γ' - γ| ≥ c (1 + |γ| + size(χ ω))^(-N)`. The test only selects the types: those with a
nonzero Mellin coefficient, which have bounded finite conductor. Multiple zeros are allowed;
only distinct zeros are compared.
Status (from memory): for `a = 1/2` this is open even under GRH, and no polynomial lower bound
for the gaps between distinct zeros of the Riemann zeta function is known; random-matrix
heuristics predict it with any `N > 1/3`. For `a ≠ 1/2` GRH makes it vacuous.
Reconstruction: The paper does not state this. It is the statement to which the theorem on the
line is compared in `Sec4b_Isolated`. -/
def LinePolySep (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽) : Prop :=
  ∀ φ : BruhatCompactSupport C𝔽, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') →
      (∃ w : ℂ, mellin(φ, χ p.1, w) ≠ 0) →
      c ≤ |p'.2 - p.2| * (1 + |p.2| + heckeArchSize (χ p.1)) ^ N

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the form of the consequences of the theorem on the
line). The test-relative spacing bound with exponent `θ`: the derivative of the Mellin transform
of `φ` on the line, at a zero, is at most `C` times the `θ`-th power of the distance to any other
zero of the same angular type.
Reconstruction: The paper does not state this. It is the form of the conclusions that
`Sec4b_Isolated` derives from the theorem on the line for `s > 3`
(`…_line_holder_spacing`, `…_line_four_holder_spacing`), there only at a simple zero. -/
def LineMellinSpacing (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (φ : BruhatCompactSupport C𝔽) (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
    0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') →
    ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖ ≤ C * |p'.2 - p.2| ^ θ

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the size in which the spacing of the zeros is measured).
The archimedean size is nonnegative.
Reconstruction: The paper does not state this; every summand of `heckeArchSize` is a modulus. -/
theorem heckeArchSize_nonneg (ψ : PontryaginDual C𝔽) : 0 ≤ heckeArchSize ψ := by
  unfold heckeArchSize
  refine Finset.sum_nonneg fun w _ ↦ ?_
  split_ifs <;> positivity

open Classical in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the size in which the spacing of the zeros is measured).
The archimedean size of a character is at most `2 (number of infinite places) (1 + κ ψ)` when
its archimedean parameters are at most `1 + κ ψ`, as the size `κ` of `exists_spectralLevel`
guarantees for a character trivial on the image of a norm section.
Reconstruction: The paper does not state this; each place contributes at most `2 (1 + κ ψ)` to
`heckeArchSize`. -/
theorem heckeArchSize_le_spectralLevel {κ : PontryaginDual C𝔽 → ℝ} (ψ : PontryaginDual C𝔽)
    (hpar : ∀ w : InfinitePlace F, if hw : w.IsReal then
        ‖(realHeckeCharacter_parameters ψ w hw).exists.choose.1‖ ≤ 1 + κ ψ
      else
        let p := (complexHeckeCharacter_parameters ψ w
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
        ‖p.1‖ ≤ 1 + κ ψ ∧ (p.2.natAbs : ℝ) ≤ 1 + κ ψ) :
    heckeArchSize ψ ≤ 2 * (Fintype.card (InfinitePlace F) : ℝ) * (1 + κ ψ) := by
  have hle : ∀ w : InfinitePlace F, (if hw : w.IsReal then
      ‖(realHeckeCharacter_parameters ψ w hw).exists.choose.1‖
    else
      ‖(complexHeckeCharacter_parameters ψ w
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose.1‖ +
        |((complexHeckeCharacter_parameters ψ w
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose.2 : ℝ)|) ≤
      2 * (1 + κ ψ) := by
    intro w
    have h := hpar w
    by_cases hw : w.IsReal
    · simp only [hw, ↓reduceDIte] at h ⊢
      have h0 : 0 ≤ 1 + κ ψ := (norm_nonneg _).trans h
      linarith
    · simp only [hw, ↓reduceDIte] at h ⊢
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      linarith [h.1, h.2]
  unfold heckeArchSize
  calc _ ≤ ∑ _w : InfinitePlace F, 2 * (1 + κ ψ) := Finset.sum_le_sum fun w _ ↦ hle w
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Paper: Theorem 10.4.3.5(2), p. 472. Polynomial separation of the zeros on the line `Re = a`
gives the spacing bound `|M'(γ)| ≤ C |γ' - γ|^θ` for every test and every exponent `θ > 0`,
when the basepoint choice `χ` is trivial on the image of a norm section `τ`. The constant is
`C = 2^P K B^{Nθ} / c^θ`, where `c` and `N` are those of the separation for the test,
`P = ⌈Nθ⌉`, `K` bounds `(1 + |w| + κ)^P |M(w)|` on the strip `|Re w| ≤ 1`
(`exists_spectralLevel`), and `B = 2 (number of infinite places) + 1`.
Reconstruction: The paper does not state this. The Cauchy estimate bounds `|M'(γ)|` by
`2^P K (1 + κ + |γ|)^{-P}`, the archimedean size is at most `(B - 1)(1 + κ)`, and the separation
gives `|γ' - γ| ≥ c (B (1 + κ + |γ|))^{-N}`. -/
theorem forall_lineMellinSpacing_of_linePolySep (a : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : Function.RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) {θ : ℝ} (hθ : 0 < θ) (hsep : LinePolySep a χ)
    (φ : BruhatCompactSupport C𝔽) : LineMellinSpacing a χ φ θ := by
  obtain ⟨c, hc, N, hN⟩ := hsep φ
  obtain ⟨κ, hκ0, hκpar, -, hκdecay⟩ := exists_spectralLevel τ hτ φ
  set P : ℕ := ⌈(N : ℝ) * θ⌉₊ with hP
  obtain ⟨K, hK⟩ := hκdecay 1 P
  set B : ℝ := 2 * (Fintype.card (InfinitePlace F) : ℝ) + 1 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (InfinitePlace F))]
  have hθN : 0 ≤ (N : ℝ) * θ := by positivity
  refine ⟨2 ^ P * K * B ^ ((N : ℝ) * θ) / c ^ θ, fun p p' hsame hne hz hz' ↦ ?_⟩
  have hK0 : 0 ≤ K := (mul_nonneg (pow_nonneg (by linarith [hκ0 (χ p.1), norm_nonneg (0 : ℂ)]) _)
    (norm_nonneg _)).trans (hK (χ p.1) (hχτ p.1) 0 (by simp))
  have hcθ : 0 < c ^ θ := Real.rpow_pos_of_pos hc θ
  set h := |p'.2 - p.2| with hh
  have hhθ : 0 ≤ h ^ θ := Real.rpow_nonneg (abs_nonneg _) θ
  by_cases hM : ∃ w : ℂ, mellin(φ, χ p.1, w) ≠ 0
  · have hsepp := hN p p' hsame hne hz hz' hM
    set D : ℝ := 1 + κ (χ p.1) + |p.2| with hD
    have hD1 : 1 ≤ D := by rw [hD]; linarith [hκ0 (χ p.1), abs_nonneg p.2]
    have hd : Differentiable ℂ (fun w : ℂ ↦ mellin(φ, χ p.1, w)) :=
      (spectralStripTest_mellin_iteratedDeriv (χ p.1) φ).1
    have hderiv := lineTwo_norm_deriv_line_le hd (hκ0 (χ p.1))
      (fun w hw ↦ hK (χ p.1) (hχτ p.1) w hw) p.2
    rw [← hD, le_div_iff₀ (by positivity)] at hderiv
    have harch := heckeArchSize_le_spectralLevel (χ p.1) (hκpar (χ p.1) (hχτ p.1))
    have hQ : 1 + |p.2| + heckeArchSize (χ p.1) ≤ B * D := by
      rw [hB, hD]
      nlinarith [hκ0 (χ p.1), abs_nonneg p.2,
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (InfinitePlace F))]
    have hQ0 : 0 ≤ 1 + |p.2| + heckeArchSize (χ p.1) := by
      linarith [abs_nonneg p.2, heckeArchSize_nonneg (χ p.1)]
    have h1 : c ^ θ ≤ h ^ θ * (B * D) ^ ((N : ℝ) * θ) := by
      calc c ^ θ ≤ (h * (1 + |p.2| + heckeArchSize (χ p.1)) ^ N) ^ θ :=
            Real.rpow_le_rpow hc.le hsepp hθ.le
        _ = h ^ θ * ((1 + |p.2| + heckeArchSize (χ p.1)) ^ N) ^ θ :=
            Real.mul_rpow (abs_nonneg _) (pow_nonneg hQ0 _)
        _ ≤ h ^ θ * ((B * D) ^ N) ^ θ := by
            gcongr
        _ = h ^ θ * (B * D) ^ ((N : ℝ) * θ) := by
            rw [Real.rpow_natCast_mul (by positivity)]
    have h2 : D ^ ((N : ℝ) * θ) ≤ D ^ P := by
      rw [← Real.rpow_natCast D P]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (Nat.le_ceil _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hcθ]
    set M' := ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖
    calc M' * c ^ θ ≤ M' * (h ^ θ * (B * D) ^ ((N : ℝ) * θ)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = h ^ θ * B ^ ((N : ℝ) * θ) * (M' * D ^ ((N : ℝ) * θ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ ≤ h ^ θ * B ^ ((N : ℝ) * θ) * (M' * D ^ P) := by gcongr
      _ ≤ h ^ θ * B ^ ((N : ℝ) * θ) * (2 ^ P * K) := by gcongr
      _ = 2 ^ P * K * B ^ ((N : ℝ) * θ) * h ^ θ := by ring
  · push Not at hM
    have hfun : (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) = fun _ ↦ 0 :=
      funext fun u ↦ hM _
    rw [hfun, deriv_const, norm_zero]
    exact mul_nonneg (by positivity) hhθ

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
The zeros of a completed Hecke `L`-function on the line `Re = a` at height at most `r` are
finitely many: its divisor has finite support on a compact disc.
Reconstruction: The paper does not state this; the zeros of a meromorphic function that is not
identically zero are discrete. -/
theorem lineSep_zeros_finite (a r : ℝ) (ψ : PontryaginDual C𝔽) :
    {γ : ℝ | |γ| ≤ r ∧ 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ)
      (((a : ℝ) : ℂ) + ((γ : ℝ) : ℂ) * Complex.I)}.Finite := by
  let U : Set ℂ := Metric.closedBall (a : ℂ) |r|
  have hmer : MeromorphicOn (continuedCompletedHeckeL ψ) U :=
    (continuedCompletedHeckeL_spec ψ).1.meromorphicOn.mono_set (subset_univ _)
  have hfin := (MeromorphicOn.divisor (continuedCompletedHeckeL ψ) U).finiteSupport
    (isCompact_closedBall _ _)
  refine (hfin.preimage (f := fun γ : ℝ ↦ (a : ℂ) + (γ : ℂ) * Complex.I) ?_).subset ?_
  · intro x _ y _ hxy
    have him := congrArg Complex.im hxy
    simpa using him
  · rintro γ ⟨hγ, hpos⟩
    have hmem : (a : ℂ) + (γ : ℂ) * Complex.I ∈ U := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hγ.trans (le_abs_self r)
    refine Set.mem_preimage.mpr (Function.mem_support.mpr ?_)
    rw [MeromorphicOn.divisor_apply hmer hmem]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp
      (lineTwo_order_ne_top ψ ((a : ℂ) + (γ : ℂ) * Complex.I))
    rw [← hn] at hpos ⊢
    rw [WithTop.untop₀_coe]
    exact_mod_cast hpos.ne'

/-- If the zeros of `ψ` on the line `Re = a` are not polynomially separated at the pairs singled
out by `Q`, there are such pairs at arbitrarily large height with `h (1 + |γ|)^N` arbitrarily
small: at bounded height there are finitely many zeros, so the gaps there are bounded below. -/
private theorem lineSep_escape (a : ℝ) (ψ : PontryaginDual C𝔽) {Q : ℝ → ℝ → Prop}
    (hfail : ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ γ γ' : ℝ, γ' ≠ γ ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) (((a : ℝ) : ℂ) + ((γ : ℝ) : ℂ) * Complex.I) ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) (((a : ℝ) : ℂ) + ((γ' : ℝ) : ℂ) * Complex.I) ∧
      Q γ γ' ∧ |γ' - γ| * (1 + |γ|) ^ N < c)
    (N : ℕ) (T ε : ℝ) (hε : 0 < ε) :
    ∃ γ h : ℝ, (∃ γ' : ℝ, γ' ≠ γ ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) (((a : ℝ) : ℂ) + ((γ : ℝ) : ℂ) * Complex.I) ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) (((a : ℝ) : ℂ) + ((γ' : ℝ) : ℂ) * Complex.I) ∧
      Q γ γ' ∧ h = |γ' - γ|) ∧ T ≤ |γ| ∧ h * (1 + |γ|) ^ N < ε := by
  set Z := {γ : ℝ | |γ| ≤ |T| + 1 ∧ 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ)
      (((a : ℝ) : ℂ) + ((γ : ℝ) : ℂ) * Complex.I)} with hZ
  have hZf : Z.Finite := lineSep_zeros_finite a (|T| + 1) ψ
  set S := ((Z ×ˢ Z).image fun q : ℝ × ℝ ↦ |q.2 - q.1|) ∩ Ioi 0 with hS
  have hSf : S.Finite := ((hZf.prod hZf).image _).inter_of_left _
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ S, δ ≤ x := by
    rcases hSf.toFinset.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, le_rfl, fun x hx ↦ ?_⟩
      have : x ∈ hSf.toFinset := hSf.mem_toFinset.mpr hx
      rw [he] at this
      exact absurd this (Finset.notMem_empty x)
    · refine ⟨min 1 (hSf.toFinset.min' hne), lt_min one_pos ?_, min_le_left _ _,
        fun x hx ↦ (min_le_right _ _).trans (hSf.toFinset.min'_le x (hSf.mem_toFinset.mpr hx))⟩
      exact (hSf.mem_toFinset.mp (hSf.toFinset.min'_mem hne)).2
  obtain ⟨γ, γ', hne, hz, hz', hQ, hlt⟩ := hfail (min ε δ) (lt_min hε hδ0) N
  refine ⟨γ, |γ' - γ|, ⟨γ', hne, hz, hz', hQ, rfl⟩, ?_, hlt.trans_le (min_le_left _ _)⟩
  by_contra hTγ
  push Not at hTγ
  have hR1 : 1 ≤ (1 + |γ|) ^ N := one_le_pow₀ (by linarith [abs_nonneg γ])
  have hgap : δ ≤ |γ' - γ| := by
    by_cases hγ' : |γ'| ≤ |T| + 1
    · refine hδ _ ⟨⟨(γ, γ'), ⟨⟨?_, hz⟩, hγ', hz'⟩, rfl⟩, ?_⟩
      · linarith [le_abs_self T]
      · exact abs_pos.mpr (sub_ne_zero.mpr hne)
    · push Not at hγ'
      have h1 := abs_sub_abs_le_abs_sub γ' γ
      linarith [le_abs_self T]
  have : min ε δ ≤ |γ' - γ| * (1 + |γ|) ^ N :=
    (min_le_right _ _).trans (hgap.trans (le_mul_of_one_le_right (abs_nonneg _) hR1))
  linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the gliding humps, #7406).
The derivative on the line of the Mellin transform, at the character `η`, of the test
`conj η · G(L)` is `i c ∫ t G(t) e^{iγt} dt`, with `c = lineTwoScalar F`; the lemma gives its
norm.
Reconstruction: The paper does not state this; the transform is `c ∫ G(t) e^{iut} dt` through the
pushforward of the class measure by the log norm (`lineTwo_integral_comp_log`), differentiated
under the integral sign. -/
theorem lineSep_deriv_characterNormTest (η : PontryaginDual C𝔽) (G : ℝ → ℂ)
    (hG : Continuous G) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ x, φ.val x = ((η⁻¹ x : Circle) : ℂ) *
      G (Real.log ((ideleClassNorm F x : ℝ≥0) : ℝ))) (γ : ℝ) :
    ‖deriv (fun u : ℝ ↦ mellin(φ, η, (u : ℂ) * Complex.I)) γ‖ =
      (lineTwoScalar F : ℝ) * ‖∫ t : ℝ, (t : ℂ) * G t * Complex.exp (↑(γ * t) * Complex.I)‖ := by
  obtain ⟨hd, hq⟩ := spectralStripTest_mellin_iteratedDeriv η φ
  let 𝓜 : ℂ → ℂ := fun w ↦ mellin(φ, η, w)
  have hD : HasDerivAt (fun u : ℝ ↦ 𝓜 ((u : ℂ) * Complex.I))
      (deriv 𝓜 ((γ : ℂ) * Complex.I) * Complex.I) γ := by
    have h2 : HasDerivAt (fun w : ℂ ↦ w * Complex.I) Complex.I (γ : ℂ) := by
      simpa using (hasDerivAt_id (γ : ℂ)).mul_const Complex.I
    exact ((hd ((γ : ℂ) * Complex.I)).hasDerivAt.comp (γ : ℂ) h2).comp_ofReal
  change ‖deriv (fun u : ℝ ↦ 𝓜 ((u : ℂ) * Complex.I)) γ‖ = _
  rw [hD.deriv, norm_mul, Complex.norm_I, mul_one, ← iteratedDeriv_one, hq 1]
  have hint : ∀ g : C𝔽, φ.val g * ideleClassNormTwist η ((γ : ℂ) * Complex.I) g * (L g : ℂ) ^ 1 =
      (L g : ℂ) * G (L g) * Complex.exp (↑(γ * L g) * Complex.I) := by
    intro g
    rw [hφ, lineTwo_twist_line, pow_one]
    have h1 : ((η⁻¹ g : Circle) : ℂ) * (η g : ℂ) = 1 := by
      have h0 : η⁻¹ g * η g = 1 := by
        change (η⁻¹ * η) g = 1
        rw [inv_mul_cancel]
        rfl
      rw [← Circle.coe_mul, h0, Circle.coe_one]
    calc _ = (((η⁻¹ g : Circle) : ℂ) * (η g : ℂ)) *
          ((L g : ℂ) * G (L g) * Complex.exp (↑(γ * L g) * Complex.I)) := by ring
      _ = _ := by rw [h1, one_mul]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) * G t * Complex.exp (↑(γ * t) * Complex.I)) volume :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * G t * Complex.exp (↑(γ * t) * Complex.I))
      |>.aestronglyMeasurable
  rw [integral_congr_ae (ae_of_all _ hint),
    lineTwo_integral_comp_log (fun t : ℝ ↦ (t : ℂ) * G t * Complex.exp (↑(γ * t) * Complex.I)) hmeas,
    norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]

/-- Paper: Theorem 10.4.3.5(2), p. 472. Converse for one angular type: if every test satisfies
the spacing bound `|M'(γ)| ≤ C |γ' - γ|^θ` at the pairs of zeros on the line `Re = a` singled out
by a relation `P` (for instance all pairs, or the pairs whose first zero is simple), then for
each angular type `ω` the zeros of that type are polynomially separated at those pairs: there
are `c > 0` and `N` with `|γ' - γ| ≥ c (1 + |γ|)^(-N)`.
Reconstruction: The paper does not state this. If it fails, the zeros of type `ω` at bounded
height being finitely many (`lineSep_zeros_finite`), there are pairs `(γ_k, γ_k')` with
`|γ_k|` growing fast and gaps `h_k` with `h_k (1 + |γ_k|)^{N_k}` tending to zero for every
choice of `N_k`. The test `conj (χ ω) · f(L) · ∑ c_k e^{-i γ_k L}` (`exists_characterNormTest`)
has `|M'(γ_m)| = c_F |∑ c_k J(γ_m - γ_k)|`, with `J` the Fourier transform of `t f(t)` and `f`
a bump with `J(0) ≠ 0`; the gliding hump (`lineSep_glidingHump`) makes this larger than any
multiple of `h_m^θ`. -/
theorem lineTypeSep_of_forall_spacing (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {θ : ℝ} (hθ : 0 < θ) (P : PontryaginDual C₁ × ℝ → PontryaginDual C₁ × ℝ → Prop)
    (hsp : ∀ φ : BruhatCompactSupport C𝔽, ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ,
      p'.1 = p.1 → p' ≠ p → 0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') → P p p' →
      ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖ ≤ C * |p'.2 - p.2| ^ θ)
    (ω : PontryaginDual C₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ γ γ' : ℝ, γ' ≠ γ → 0 < lorder(χ, a, (ω, γ)) →
      0 < lorder(χ, a, (ω, γ')) → P (ω, γ) (ω, γ') → c ≤ |γ' - γ| * (1 + |γ|) ^ N := by
  by_contra hneg
  push Not at hneg
  have hesc := lineSep_escape a (χ ω) (Q := fun γ γ' ↦ P (ω, γ) (ω, γ')) hneg
  obtain ⟨f, hfs, hfc, hf0⟩ := lineSep_profile
  have hgs : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ (t : ℂ) * f t := Complex.ofRealCLM.contDiff.mul hfs
  have hgc : HasCompactSupport fun t : ℝ ↦ (t : ℂ) * f t := hfc.mul_left
  have hJ0 : (fun v : ℝ ↦ ∫ t : ℝ, Complex.exp (↑(v * t) * Complex.I) * ((t : ℂ) * f t)) 0 ≠ 0 := by
    simpa using hf0
  obtain ⟨γs, cs, hs, hpair, hc0, hsumm, hhump⟩ := lineSep_glidingHump hθ hJ0
    (lineSep_fourier_decay hgs hgc) (by rintro γ h ⟨γ', -, -, -, -, rfl⟩; exact abs_nonneg _) hesc
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ,
      E = fun t ↦ ∑' k, (cs k : ℂ) * Complex.exp (↑(-(γs k * t)) * Complex.I) := ⟨_, rfl⟩
  have hEs : ContDiff ℝ (⊤ : ℕ∞) E := hE ▸ lineSep_series_contDiff hc0 hsumm
  have hGs : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ f t * E t := hfs.mul hEs
  have hGc : HasCompactSupport fun t ↦ f t * E t := hfc.mul_right
  obtain ⟨φ, hφ⟩ := exists_characterNormTest (χ ω)⁻¹ _ hGs hGc
  obtain ⟨C, hC⟩ := hsp φ
  have hcF : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  obtain ⟨m, hm⟩ := hhump (C / lineTwoScalar F)
  obtain ⟨γ', hne, hz, hz', hP, hhm⟩ := hpair m
  have h1 := hC (ω, γs m) (ω, γ') rfl (fun h ↦ hne (congrArg Prod.snd h)) hz hz' hP
  simp only at h1
  rw [lineSep_deriv_characterNormTest (χ ω) _ hGs.continuous φ hφ (γs m), hE,
    lineSep_integral_series hfs.continuous hfc (fun k ↦ hc0 k) (by simpa using hsumm 0) (γs m),
    ← hhm] at h1
  have h2 : C * hs m ^ θ < lineTwoScalar F * ‖∑' k, (cs k : ℂ) *
      ∫ t : ℝ, Complex.exp (↑((γs m - γs k) * t) * Complex.I) * ((t : ℂ) * f t)‖ := by
    have := mul_lt_mul_of_pos_left hm hcF
    rwa [← mul_assoc, mul_div_cancel₀ _ hcF.ne'] at this
  linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472. Converse for finitely many angular types: if every test
satisfies the spacing bound `|M'(γ)| ≤ C |γ' - γ|^θ` at the pairs of zeros on the line singled
out by a relation `P`, then a test `φ₀` that sees only finitely many angular types satisfies the
clause of `LinePolySep` at those pairs.
Reconstruction: The paper does not state this. It is `lineTypeSep_of_forall_spacing` for each
of the finitely many types, with the smallest constant and the largest exponent; the archimedean
size of a type only enlarges `1 + |γ|`. -/
theorem linePolySep_test_of_forall_spacing (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {θ : ℝ} (hθ : 0 < θ) (P : PontryaginDual C₁ × ℝ → PontryaginDual C₁ × ℝ → Prop)
    (hsp : ∀ φ : BruhatCompactSupport C𝔽, ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ,
      p'.1 = p.1 → p' ≠ p → 0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') → P p p' →
      ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖ ≤ C * |p'.2 - p.2| ^ θ)
    (φ₀ : BruhatCompactSupport C𝔽)
    (hfin : {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ₀, χ ω, w) ≠ 0}.Finite) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') → P p p' →
      (∃ w : ℂ, mellin(φ₀, χ p.1, w) ≠ 0) →
      c ≤ |p'.2 - p.2| * (1 + |p.2| + heckeArchSize (χ p.1)) ^ N := by
  choose cω hcω Nω hNω using lineTypeSep_of_forall_spacing a χ hθ P hsp
  set S := hfin.toFinset
  have hsum0 : 0 ≤ ∑ ω ∈ S, 1 / cω ω := Finset.sum_nonneg fun ω _ ↦ (one_div_pos.mpr (hcω ω)).le
  refine ⟨1 / (1 + ∑ ω ∈ S, 1 / cω ω), by positivity, ∑ ω ∈ S, Nω ω, ?_⟩
  rintro ⟨ω, γ⟩ ⟨ω', γ'⟩ hsame hne hz hz' hP hM
  simp only at hsame
  subst hsame
  have hmem : ω' ∈ S := hfin.mem_toFinset.mpr hM
  have hγne : γ' ≠ γ := fun h ↦ hne (by rw [h])
  have h1 := hNω ω' γ γ' hγne hz hz' hP
  have hc_le : 1 / (1 + ∑ ω ∈ S, 1 / cω ω) ≤ cω ω' := by
    have hone := Finset.single_le_sum (f := fun ω ↦ 1 / cω ω)
      (fun ω _ ↦ (one_div_pos.mpr (hcω ω)).le) hmem
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = cω ω' * (1 / cω ω') := by field_simp [(hcω ω').ne']
      _ ≤ cω ω' * (1 + ∑ ω ∈ S, 1 / cω ω) :=
          mul_le_mul_of_nonneg_left (by linarith) (hcω ω').le
  have hN_le : Nω ω' ≤ ∑ ω ∈ S, Nω ω :=
    Finset.single_le_sum (f := Nω) (fun _ _ ↦ Nat.zero_le _) hmem
  have hb1 : 1 ≤ 1 + |γ| := by linarith [abs_nonneg γ]
  have hb2 : 1 + |γ| ≤ 1 + |γ| + heckeArchSize (χ ω') := by
    linarith [heckeArchSize_nonneg (χ ω')]
  calc 1 / (1 + ∑ ω ∈ S, 1 / cω ω) ≤ cω ω' := hc_le
    _ ≤ |γ' - γ| * (1 + |γ|) ^ Nω ω' := h1
    _ ≤ |γ' - γ| * (1 + |γ| + heckeArchSize (χ ω')) ^ (∑ ω ∈ S, Nω ω) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (pow_le_pow_left₀ (by linarith) hb2 _).trans
          (pow_le_pow_right₀ (hb1.trans hb2) hN_le)

/-- Paper: Theorem 10.4.3.5(2), p. 472. When every test sees only finitely many angular types,
polynomial separation of the zeros on the line `Re = a` is equivalent to the spacing bound
`|M'(γ)| ≤ C |γ' - γ|^θ` for every test, for any exponent `θ > 0`, when the basepoint choice is
trivial on the image of a norm section.
Reconstruction: The paper does not state this. It is the frozen equivalence
`linePolySep_iff_forall_lineMellinSpacing` of the scope note of #7406 under the extra hypothesis
`hfin`: `forall_lineMellinSpacing_of_linePolySep` and `linePolySep_test_of_forall_spacing`.
Without `hfin` the equivalence is `linePolySep_iff_forall_lineMellinSpacing` in
`Sec4b_LineSepTypes`, which builds a test that sees infinitely many angular types with prescribed
modulations. -/
theorem linePolySep_iff_forall_lineMellinSpacing_of_finite (a : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : Function.RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) {θ : ℝ} (hθ : 0 < θ)
    (hfin : ∀ φ : BruhatCompactSupport C𝔽,
      {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ, χ ω, w) ≠ 0}.Finite) :
    LinePolySep a χ ↔ ∀ φ : BruhatCompactSupport C𝔽, LineMellinSpacing a χ φ θ := by
  refine ⟨fun h φ ↦ forall_lineMellinSpacing_of_linePolySep a χ τ hτ hχτ hθ h φ, fun h φ₀ ↦ ?_⟩
  obtain ⟨c, hc, N, hN⟩ := linePolySep_test_of_forall_spacing a χ hθ (fun _ _ ↦ True)
    (fun φ ↦ (h φ).imp fun _ hC p p' h1 h2 h3 h4 _ ↦ hC p p' h1 h2 h3 h4) φ₀ (hfin φ₀)
  exact ⟨c, hc, N, fun p p' h1 h2 h3 h4 h5 ↦ hN p p' h1 h2 h3 h4 trivial h5⟩

end Adelic

end RiemannMasullo
