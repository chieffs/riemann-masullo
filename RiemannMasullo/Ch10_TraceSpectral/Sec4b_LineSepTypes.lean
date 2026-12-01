module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSeparation
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_FlowFrequencies
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_CharacterSeries
import RiemannMasullo.Ch10_TraceSpectral.Sec3
import RiemannMasullo.Ch12_TraceGeometric.Sec5
import RiemannMasullo.Ch04_PeriodicSchauderBases.Sec5
import RiemannMasullo.AppD_SchwartzBruhat.Sec2a
import RiemannMasullo.AppD_SchwartzBruhat.Sec3a

/-! # Polynomial separation and the spacing bound over every number field

Theorem 10.4.3.5(2), p. 472, on the line (#7406). `Sec4b_LineSeparation` proves that polynomial
separation of the zeros on the line (`LinePolySep`) gives the spacing bound
`|M'(γ)| ≤ C |γ' - γ|^θ` for every test, and the converse for a test that sees only finitely many
angular types: its counter-test is built for one type at a time. Over `ℚ` every test sees finitely
many types (`rat_finite_angularTypes`); over any other number field the norm-one classes contain a
torus and a test can see infinitely many types. This file proves the converse for every test,
with no hypothesis on the types, so the equivalence holds over every number field
(`linePolySep_iff_forall_lineMellinSpacing`).

* `exists_typeSeriesNormTest`: for types `ωᵢ` seen by one test, heights `γᵢ` and coefficients
  `cᵢ ≥ 0` that decay faster than any power of `1 + |γᵢ| + heckeArchSize (χ ωᵢ)`, the series
  `f(L) ∑ᵢ cᵢ conj (χ ωᵢ) e^{-iγᵢ L}` is a test. The types share the period subgroup of the test
  that sees them, and the frequencies of the characters along every flow are bounded by
  `heckeArchSize` (`Sec4b_FlowFrequencies`), so the series is Bruhat smooth
  (`isBruhatSmooth_tsum_character`, `Sec4b_CharacterSeries`).
* `linePolySep_test_of_forall_spacing_of_basepoint`: the converse for every test. Distinct types
  are orthogonal on the norm-one classes, so at the type `ωₘ` only the `m`-th term of the series
  contributes, and no sparseness of the heights is needed.
* `linePolySep_iff_forall_lineMellinSpacing`: the equivalence, the frozen statement of the scope
  note of #7406.

`lineSepTypes_seen_trivial` re-proves the private `ratTypes_trivial_of_mellin_ne_zero` of
`Sec4b_RatTypes` (also `uniform_active_eq_one_of_period` of `Sec3_TraceClass`). -/

@[expose] public noncomputable section

open Filter MeasureTheory NumberField Set
open scoped NNReal Topology

namespace RiemannMasullo

set_option quotPrecheck false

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

/-! ## The series test -/

/-- The unitary norm character `g ↦ e^{i s L g} = |g|^{is}`. -/
private def lineSepTypes_normChar (s : ℝ) : PontryaginDual C𝔽 where
  toFun g := Circle.exp (s * L g)
  map_one' := by simp [logIdeleClassNorm]
  map_mul' x y := by
    rw [← Circle.exp_add, ← mul_add]
    congr 2
    have hx : (0 : ℝ) < ((ideleClassNorm F x).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    have hy : (0 : ℝ) < ((ideleClassNorm F y).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    change Real.log ((ideleClassNorm F (x * y)).val : ℝ) =
      Real.log ((ideleClassNorm F x).val : ℝ) + Real.log ((ideleClassNorm F y).val : ℝ)
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul hx.ne' hy.ne']
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul lineTwo_continuous_logNorm)

private theorem lineSepTypes_normChar_apply (s : ℝ) (g : C𝔽) :
    ((lineSepTypes_normChar s g : Circle) : ℂ) = Complex.exp (↑(s * L g) * Complex.I) :=
  Circle.coe_exp _

/-- The character of one term of the series test. -/
private def lineSepTypes_char (η : PontryaginDual C𝔽) (γ : ℝ) : PontryaginDual C𝔽 :=
  η⁻¹ * lineSepTypes_normChar (-γ)

private theorem lineSepTypes_char_apply (η : PontryaginDual C𝔽) (γ : ℝ) (g : C𝔽) :
    ((lineSepTypes_char η γ g : Circle) : ℂ) =
      star ((η g : Circle) : ℂ) * Complex.exp (↑(-(γ * L g)) * Complex.I) := by
  change (((η⁻¹ g) * lineSepTypes_normChar (-γ) g : Circle) : ℂ) = _
  have hinv : ((η⁻¹ g : Circle) : ℂ) = star ((η g : Circle) : ℂ) := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj]
    rfl
  rw [Circle.coe_mul, lineSepTypes_normChar_apply, hinv, neg_mul]

/-- The derivative at `0` of `t ↦ exp (t K)`. -/
private theorem lineSepTypes_hasDerivAt_exp (K : ℂ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (t * K)) K 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * K) K 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const K
  simpa using h1.cexp

/-- Along a one-parameter subgroup, the frequency of the character of a term is at most a
constant times `1 + |γ| + heckeArchSize η`. -/
private theorem lineSepTypes_char_freq (b : LCATopologicalLie C𝔽) :
    ∃ C : ℝ, ∀ (η : PontryaginDual C𝔽) (γ : ℝ),
      ‖bruhatDirectionalDeriv b (fun g ↦ (lineSepTypes_char η γ g : ℂ)) 1‖ ≤
        C * (1 + |γ| + heckeArchSize η) := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_character_flow_exp b
  -- the log norm along `b` is linear
  let φ : ℝ →+ ℝ :=
    { toFun := fun t ↦ L (b (Multiplicative.ofAdd t))
      map_zero' := by simp [logIdeleClassNorm]
      map_add' := fun s t ↦ by
        rw [ofAdd_add, map_mul]
        have hx : (0 : ℝ) < ((ideleClassNorm F (b (Multiplicative.ofAdd s))).val : ℝ) :=
          NNReal.coe_pos.mpr (Units.zero_lt _)
        have hy : (0 : ℝ) < ((ideleClassNorm F (b (Multiplicative.ofAdd t))).val : ℝ) :=
          NNReal.coe_pos.mpr (Units.zero_lt _)
        change Real.log ((ideleClassNorm F (_ * _)).val : ℝ) = _
        rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul hx.ne' hy.ne'] }
  have hφc : Continuous φ :=
    lineTwo_continuous_logNorm.comp (b.continuous.comp continuous_ofAdd)
  have hlin (t : ℝ) : L (b (Multiplicative.ofAdd t)) = t * L (b (Multiplicative.ofAdd 1)) := by
    have h := map_real_smul φ hφc t (1 : ℝ)
    rw [smul_eq_mul, smul_eq_mul, mul_one] at h
    exact h
  set lb := L (b (Multiplicative.ofAdd 1))
  refine ⟨C₀ + |lb|, fun η γ ↦ ?_⟩
  obtain ⟨Λ, hΛ, hform⟩ := hC η
  set K : ℂ := star Λ + ↑(-(γ * lb)) * Complex.I
  have hval (t : ℝ) : (lineSepTypes_char η γ (1 * b (Multiplicative.ofAdd t)) : ℂ) =
      Complex.exp (t * K) := by
    rw [one_mul, lineSepTypes_char_apply, hform, hlin, Complex.star_def, ← Complex.exp_conj,
      ← Complex.exp_add]
    congr 1
    simp only [K, map_mul, Complex.conj_ofReal, Complex.star_def]
    push_cast
    ring
  have hdd : bruhatDirectionalDeriv b (fun g ↦ (lineSepTypes_char η γ g : ℂ)) 1 = K := by
    unfold bruhatDirectionalDeriv
    rw [funext hval]
    exact (lineSepTypes_hasDerivAt_exp K).deriv
  rw [hdd]
  have hA := heckeArchSize_nonneg η
  calc ‖K‖ ≤ ‖star Λ‖ + ‖(↑(-(γ * lb)) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = ‖Λ‖ + |γ| * |lb| := by
        rw [norm_star, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_neg, abs_mul]
    _ ≤ C₀ * heckeArchSize η + |lb| * |γ| := by nlinarith [abs_nonneg γ, abs_nonneg lb]
    _ ≤ (C₀ + |lb|) * (1 + |γ| + heckeArchSize η) := by
        nlinarith [abs_nonneg γ, abs_nonneg lb]

/-- A character that a test sees is trivial on the good subgroup that the test is invariant
under. A re-proof of the private `ratTypes_trivial_of_mellin_ne_zero` of `Sec4b_RatTypes`. -/
private theorem lineSepTypes_seen_trivial (φ : BruhatCompactSupport C𝔽)
    (k : Subgroup C𝔽) (hkn : k ≤ (ideleClassNorm F).ker)
    (hinv : ∀ h : k, ∀ x, φ.val (h.val * x) = φ.val x) (ψ : PontryaginDual C𝔽) (w : ℂ)
    (hw : mellin(φ, ψ, w) ≠ 0) (h : C𝔽) (hh : h ∈ k) : ψ h = 1 := by
  set T := ideleClassNormTwist ψ w
  have hT : T h = ((ψ h : Circle) : ℂ) := by
    change ((ψ h : Circle) : ℂ) * (((ideleClassNorm F h : ℝ≥0) : ℝ) : ℂ) ^ w = _
    rw [show ideleClassNorm F h = 1 from hkn hh]
    simp
  have hshift : mellin(φ, ψ, w) = T h * mellin(φ, ψ, w) := by
    calc mellin(φ, ψ, w) = ∫ g : C𝔽, φ.val (h * g) * T (h * g) ∂μ𝔽 :=
          (integral_mul_left_eq_self (fun g ↦ φ.val g * T g) h).symm
      _ = ∫ g : C𝔽, T h * (φ.val g * T g) ∂μ𝔽 := by
          refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
          dsimp only
          rw [hinv ⟨h, hh⟩ g, map_mul]
          ring
      _ = T h * mellin(φ, ψ, w) := integral_const_mul _ _
  have h1 : T h = 1 := (mul_eq_right₀ hw).mp hshift.symm
  rw [hT] at h1
  exact Circle.coe_injective (h1.trans Circle.coe_one.symm)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the counter-test of #7406 for infinitely many types).
For angular types `ωᵢ` that one test `φ₀` sees, heights `γᵢ` and coefficients `cᵢ ≥ 0` with
`∑ᵢ cᵢ (1 + |γᵢ| + heckeArchSize (χ ωᵢ))^q < ∞` for every `q`, and a smooth compactly supported
`f`, the function `f(L) ∑ᵢ cᵢ conj (χ ωᵢ) e^{-iγᵢ L}` is a test.
Reconstruction: The paper does not state this. The characters `conj (χ ωᵢ) |·|^{-iγᵢ}` are
trivial on the good subgroup under which `φ₀` is invariant (`lineSepTypes_seen_trivial`), and
their frequencies along a one-parameter subgroup are at most `C (1 + |γᵢ| + heckeArchSize (χ ωᵢ))`
(`exists_character_flow_exp`), so the series is Bruhat smooth
(`isBruhatSmooth_tsum_character`); the factor `f(L)` (`exists_normTest`) gives compact
support. -/
theorem exists_typeSeriesNormTest (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (φ₀ : BruhatCompactSupport C𝔽) {ι : Type*} (ω : ι → PontryaginDual C₁) (γ c : ι → ℝ)
    (hseen : ∀ i, ∃ w : ℂ, mellin(φ₀, χ (ω i), w) ≠ 0) (hc0 : ∀ i, 0 ≤ c i)
    (hc : ∀ q : ℕ, Summable fun i ↦ c i * (1 + |γ i| + heckeArchSize (χ (ω i))) ^ q)
    (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ∃ Φ : BruhatCompactSupport C𝔽, ∀ x, Φ.val x = f (L x) * ∑' i, (c i : ℂ) *
      (star ((χ (ω i) x : Circle) : ℂ) * Complex.exp (↑(-(γ i * L x)) * Complex.I)) := by
  obtain ⟨k, hk, hinv, -⟩ := (mem_bruhatSmoothSubmodule_iff _).mp φ₀.property.1 0
  have hkn : k ≤ (ideleClassNorm F).ker := by
    obtain ⟨m, hm, -, -⟩ := exists_ideleClassModulation F
    rw [← hm]
    exact compactSubgroup_le_modulation_ker m k hk.isCompact
  let ψ (i : ι) : PontryaginDual C𝔽 := lineSepTypes_char (χ (ω i)) (γ i)
  have hψk (i : ι) (h : C𝔽) (hh : h ∈ k) : ψ i h = 1 := by
    obtain ⟨w, hw⟩ := hseen i
    have h1 := lineSepTypes_seen_trivial φ₀ k hkn hinv (χ (ω i)) w hw h hh
    have h2 : L h = 0 := by
      change Real.log ((ideleClassNorm F h).val : ℝ) = 0
      rw [show ideleClassNorm F h = 1 from hkn hh]
      simp
    apply Circle.coe_injective
    rw [lineSepTypes_char_apply, h1, h2, Circle.coe_one]
    simp
  have hfreq (b : LCATopologicalLie C𝔽) : ∃ C : ℝ, ∀ i,
      ‖bruhatDirectionalDeriv b (fun g ↦ (ψ i g : ℂ)) 1‖ ≤
        C * (1 + |(|γ i| + heckeArchSize (χ (ω i)))|) := by
    obtain ⟨C, hC⟩ := lineSepTypes_char_freq (F := F) b
    refine ⟨C, fun i ↦ ?_⟩
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (heckeArchSize_nonneg _)), ← add_assoc]
    exact hC (χ (ω i)) (γ i)
  have hcs (q : ℕ) : Summable fun i ↦ ‖(c i : ℂ)‖ *
      (1 + |(|γ i| + heckeArchSize (χ (ω i)))|) ^ q := by
    refine (hc q).congr fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 i),
      abs_of_nonneg (add_nonneg (abs_nonneg _) (heckeArchSize_nonneg _)), ← add_assoc]
  have hser := isBruhatSmooth_tsum_character k hk ψ hψk (fun i ↦ (c i : ℂ))
    (fun i ↦ |γ i| + heckeArchSize (χ (ω i))) hfreq hcs
  obtain ⟨φf, hφf⟩ := exists_normTest (F := F) f hf hfc
  have hfs : IsBruhatSmooth φf.val := (mem_bruhatSmoothSubmodule_iff _).mp φf.property.1
  let S : C𝔽 → ℂ := fun g ↦ ∑' i, (c i : ℂ) * (ψ i g : ℂ)
  have hsm : IsBruhatSmooth (φf.val * S) := fun p ↦ isBruhatContDiff_mul (hfs p) (hser p)
  have hcs' : HasCompactSupport (φf.val * S) := φf.property.2.mul_right
  refine ⟨(⟨φf.val * S, (mem_bruhatSmoothSubmodule_iff _).mpr hsm, hcs'⟩ :
    bruhatCompactSupportSubmodule C𝔽), fun x ↦ ?_⟩
  change φf.val x * S x = _
  rw [hφf x]
  congr 1
  exact tsum_congr fun i ↦ by rw [lineSepTypes_char_apply]

/-! ## The converse for every test -/

/-- Characters of distinct types differ at a norm-one class. -/
private theorem lineSepTypes_exists_ne {χ : PontryaginDual C₁ → PontryaginDual C𝔽}
    (hχ : IsSpectralBasepointChoice χ)
    {ω ω' : PontryaginDual C₁} (h : ω ≠ ω') :
    ∃ k : C₁, ((χ ω k.val : Circle) : ℂ) ≠ ((χ ω' k.val : Circle) : ℂ) := by
  obtain ⟨k, hk⟩ := DFunLike.ne_iff.mp h
  refine ⟨k, fun he ↦ hk ?_⟩
  have h1 : χ ω k.val = ω k := DFunLike.congr_fun (hχ ω) k
  have h2 : χ ω' k.val = ω' k := DFunLike.congr_fun (hχ ω') k
  rw [← h1, ← h2]
  exact Circle.coe_injective he

/-- The Mellin transform on the line of a series of tests, one per type, at one of the types:
the terms of the other types vanish by orthogonality. -/
private theorem lineSepTypes_mellin_series {ι : Type*} [Countable ι] (ω : ι → PontryaginDual C₁)
    {χ : PontryaginDual C₁ → PontryaginDual C𝔽} (hχ : IsSpectralBasepointChoice χ)
    (hω : Function.Injective ω) (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc : Summable c)
    (G : ι → ℝ → ℂ) (g : ℝ → ℝ) (hGn : ∀ i t, ‖G i t‖ = g t)
    (φ : ι → BruhatCompactSupport C𝔽)
    (hφ : ∀ i x, (φ i).val x = ((χ (ω i))⁻¹ x : ℂ) * G i (L x))
    (Φ : BruhatCompactSupport C𝔽) (hΦ : ∀ x, Φ.val x = ∑' i, (c i : ℂ) * (φ i).val x)
    (m : ι) (u : ℝ) :
    mellin(Φ, χ (ω m), (u : ℂ) * Complex.I) =
      (c m : ℂ) * mellin(φ m, χ (ω m), (u : ℂ) * Complex.I) := by
  set T := ideleClassNormTwist (χ (ω m)) ((u : ℂ) * Complex.I)
  let Fi (i : ι) (x : C𝔽) : ℂ := (c i : ℂ) * ((φ i).val x * T x)
  have hT (x : C𝔽) : ‖T x‖ = 1 := by
    rw [lineTwo_twist_line, norm_mul, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hFn (i : ι) (x : C𝔽) : ‖Fi i x‖ = c i * g (L x) := by
    simp only [Fi, norm_mul, hφ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 i),
      Circle.norm_coe, one_mul, hT, mul_one, hGn]
  have hFint (i : ι) : Integrable (Fi i) μ𝔽 :=
    (spectralConvolution_mellin_integrable (φ i) (χ (ω m)) ((u : ℂ) * Complex.I)).1.const_mul _
  have hFsum : Summable fun i ↦ ∫ x, ‖Fi i x‖ ∂μ𝔽 := by
    simp_rw [hFn, integral_const_mul]
    exact hc.mul_right _
  have hpt (x : C𝔽) : Φ.val x * T x = ∑' i, Fi i x := by
    rw [hΦ, ← tsum_mul_right]
    exact tsum_congr fun i ↦ by simp only [Fi]; ring
  have hzero (i : ι) (hi : i ≠ m) : mellin(φ i, χ (ω m), (u : ℂ) * Complex.I) = 0 := by
    obtain ⟨k, hk⟩ := lineSepTypes_exists_ne hχ (hω.ne hi)
    have h := lineTwo_integral_orthogonal (F := F) k hk
      (fun t ↦ G i t * Complex.exp (↑(u * t) * Complex.I))
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hφ, lineTwo_twist_line]
    have : (((χ (ω i))⁻¹ x : Circle) : ℂ) = star ((χ (ω i) x : Circle) : ℂ) := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj]
      rfl
    rw [this]
    ring
  calc mellin(Φ, χ (ω m), (u : ℂ) * Complex.I) = ∫ x, ∑' i, Fi i x ∂μ𝔽 :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = ∑' i, ∫ x, Fi i x ∂μ𝔽 := (integral_tsum_of_summable_integral_norm hFint hFsum).symm
    _ = ∫ x, Fi m x ∂μ𝔽 := by
        refine tsum_eq_single m fun i hi ↦ ?_
        simp only [Fi]
        rw [integral_const_mul, hzero i hi, mul_zero]
    _ = _ := by simp only [Fi]; rw [integral_const_mul]

/-- Paper: Theorem 10.4.3.5(2), p. 472. Converse for every test, over every number field: if
every test satisfies the spacing bound `|M'(γ)| ≤ C |γ' - γ|^θ` at the pairs of zeros on the
line `Re = a` singled out by a relation `P`, then every test `φ₀` satisfies the clause of
`LinePolySep` at those pairs, for a basepoint choice `χ`. This is
`linePolySep_test_of_forall_spacing` without its hypothesis that `φ₀` sees only finitely many
angular types.
Reconstruction: The paper does not state this. If the clause fails, there are zeros of types `ωⱼ`
that `φ₀` sees with gaps `hⱼ < rʲ (1 + |γⱼ| + heckeArchSize (χ ωⱼ))^{-Kⱼ}`. A type occurs only
finitely often (`lineTypeSep_of_forall_spacing`), so the first occurrences give infinitely many
distinct types. The test `f(L) ∑ⱼ cⱼ conj (χ ωⱼ) e^{-iγⱼ L}` (`exists_typeSeriesNormTest`), with
`cⱼ = 2^{-j} (1 + |γⱼ| + heckeArchSize (χ ωⱼ))^{-j}`, has at the type `ωₘ` the Mellin transform
`cₘ` times that of its `m`-th term, by orthogonality on the norm-one classes; its derivative at
`γₘ` is `cₘ c_F |∫ t f(t) dt|`, which is not `O(hₘ^θ)`.
Deviation: Unlike `linePolySep_test_of_forall_spacing`, this assumes that `χ` is a basepoint
choice (`IsSpectralBasepointChoice χ`), so that distinct types give characters that differ on the
norm-one classes; every consumer of the finite version has this hypothesis. -/
theorem linePolySep_test_of_forall_spacing_of_basepoint (a : ℝ)
    {χ : PontryaginDual C₁ → PontryaginDual C𝔽}
    (hχ : IsSpectralBasepointChoice χ) {θ : ℝ} (hθ : 0 < θ)
    (P : PontryaginDual C₁ × ℝ → PontryaginDual C₁ × ℝ → Prop)
    (hsp : ∀ φ : BruhatCompactSupport C𝔽, ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ,
      p'.1 = p.1 → p' ≠ p → 0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') → P p p' →
      ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖ ≤ C * |p'.2 - p.2| ^ θ)
    (φ₀ : BruhatCompactSupport C𝔽) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') → P p p' →
      (∃ w : ℂ, mellin(φ₀, χ p.1, w) ≠ 0) →
      c ≤ |p'.2 - p.2| * (1 + |p.2| + heckeArchSize (χ p.1)) ^ N := by
  classical
  by_contra hneg
  push Not at hneg
  set r : ℝ := (1 / 4 : ℝ) ^ (1 / θ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hrθ : r ^ θ = 1 / 4 := by
    rw [hr, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hθ.ne', Real.rpow_one]
  let K : ℕ → ℕ := fun j ↦ j + ⌈2 * (j : ℝ) / θ⌉₊
  have hKθ (j : ℕ) : 2 * (j : ℝ) ≤ (K j : ℝ) * θ := by
    have h1 : 2 * (j : ℝ) / θ ≤ ⌈2 * (j : ℝ) / θ⌉₊ := Nat.le_ceil _
    have h2 : (⌈2 * (j : ℝ) / θ⌉₊ : ℝ) ≤ K j := by simp [K]
    rw [div_le_iff₀ hθ] at h1
    nlinarith
  have hjK (j : ℕ) : j ≤ K j := Nat.le_add_right _ _
  choose p p' hsame hne hz hz' hP hseen hlt using fun j : ℕ ↦ hneg (r ^ j) (pow_pos hr0 j) (K j)
  -- the sizes and the gaps
  let Q : ℕ → ℝ := fun j ↦ 1 + |(p j).2| + heckeArchSize (χ (p j).1)
  let h : ℕ → ℝ := fun j ↦ |(p' j).2 - (p j).2|
  have hQ1 (j : ℕ) : 1 ≤ Q j := by
    have := heckeArchSize_nonneg (χ (p j).1)
    have := abs_nonneg (p j).2
    simp only [Q]; linarith
  have hh0 (j : ℕ) : 0 < h j :=
    abs_pos.mpr (sub_ne_zero.mpr fun he ↦ hne j (Prod.ext (hsame j) he))
  have hkey (j : ℕ) : h j ^ θ * Q j ^ (2 * j) ≤ (1 / 4) ^ j := by
    have h1 : h j * Q j ^ K j < r ^ j := hlt j
    have h2 : (h j * Q j ^ K j) ^ θ ≤ (r ^ j) ^ θ :=
      Real.rpow_le_rpow (by have := hh0 j; have := hQ1 j; positivity) h1.le hθ.le
    have h3 : (r ^ j) ^ θ = (1 / 4) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, mul_comm, Real.rpow_mul hr0.le, hrθ,
        Real.rpow_natCast]
    have h4 : (h j * Q j ^ K j) ^ θ = h j ^ θ * Q j ^ ((K j : ℝ) * θ) := by
      rw [Real.mul_rpow (hh0 j).le (pow_nonneg (by linarith [hQ1 j]) _),
        Real.rpow_natCast_mul (by linarith [hQ1 j])]
    have h5 : Q j ^ (2 * j) ≤ Q j ^ ((K j : ℝ) * θ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (hQ1 j) (by push_cast; exact hKθ j)
    calc h j ^ θ * Q j ^ (2 * j) ≤ h j ^ θ * Q j ^ ((K j : ℝ) * θ) :=
          mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (hh0 j).le _)
      _ = (h j * Q j ^ K j) ^ θ := h4.symm
      _ ≤ (r ^ j) ^ θ := h2
      _ = (1 / 4) ^ j := h3
  -- each type occurs for finitely many `j`
  have hfib (ω : PontryaginDual C₁) : ((fun j ↦ (p j).1) ⁻¹' {ω}).Finite := by
    obtain ⟨cω, hcω, Nω, hNω⟩ := lineTypeSep_of_forall_spacing a χ hθ P hsp ω
    have hev : ∀ᶠ j in atTop, r ^ j < cω :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).eventually (gt_mem_nhds hcω)
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hev
    refine (Set.finite_lt_nat (max J₀ Nω)).subset fun j hj ↦ ?_
    by_contra hjlt
    simp only [Set.mem_ofPred_eq, not_lt, max_le_iff] at hjlt
    have hj : (p j).1 = ω := hj
    have e1 : p j = (ω, (p j).2) := Prod.ext hj rfl
    have e2 : p' j = (ω, (p' j).2) := Prod.ext ((hsame j).trans hj) rfl
    have hz1 : 0 < lorder(χ, a, (ω, (p j).2)) := by rw [← e1]; exact hz j
    have hz2 : 0 < lorder(χ, a, (ω, (p' j).2)) := by rw [← e2]; exact hz' j
    have hP' : P (ω, (p j).2) (ω, (p' j).2) := by rw [← e1, ← e2]; exact hP j
    have h1 := hNω (p j).2 (p' j).2 (fun he ↦ hne j (Prod.ext (hsame j) he)) hz1 hz2 hP'
    have h2 : (1 + |(p j).2|) ^ Nω ≤ Q j ^ K j := by
      have hb : 1 + |(p j).2| ≤ Q j := by
        have := heckeArchSize_nonneg (χ (p j).1); simp only [Q]; linarith
      exact (pow_le_pow_left₀ (by positivity) hb _).trans
        (pow_le_pow_right₀ (hQ1 j) (hjlt.2.trans (hjK j)))
    have h3 : h j * Q j ^ K j < cω := (hlt j).trans (hJ₀ j hjlt.1)
    have h4 : |(p' j).2 - (p j).2| * (1 + |(p j).2|) ^ Nω ≤ h j * Q j ^ K j :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  -- the first occurrences of the types
  let J : Set ℕ := {j | ∀ i < j, (p i).1 ≠ (p j).1}
  have hJinj : ∀ i ∈ J, ∀ j ∈ J, (p i).1 = (p j).1 → i = j := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd he (hj i hij)
    · exact hij
    · exact absurd he.symm (hi j hij)
  have hJinf : J.Infinite := by
    intro hfin
    apply Set.infinite_univ (α := ℕ)
    refine ((hfin.image fun j ↦ (p j).1).preimage' fun ω _ ↦ hfib ω).subset fun j _ ↦ ?_
    have hex : ∃ i, (p i).1 = (p j).1 := ⟨j, rfl⟩
    exact ⟨Nat.find hex, fun i hi he ↦ Nat.find_min hex hi (he.trans (Nat.find_spec hex)),
      Nat.find_spec hex⟩
  -- the coefficients
  let c : ℕ → ℝ := fun j ↦ (1 / 2) ^ j / Q j ^ j
  have hc0 (j : ℕ) : 0 ≤ c j := by have := hQ1 j; positivity
  have hcsum (q : ℕ) :
      Summable fun i : J ↦ c i * (1 + |(p i).2| + heckeArchSize (χ (p i).1)) ^ q := by
    have hN : Summable fun j : ℕ ↦ c j * Q j ^ q := by
      refine (summable_nat_add_iff q).mp ?_
      refine Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (hc0 _) (by have := hQ1 (j + q); positivity))
        (fun j ↦ ?_) (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      have hQ := hQ1 (j + q)
      have hpow : Q (j + q) ^ q ≤ Q (j + q) ^ (j + q) := pow_le_pow_right₀ hQ (by omega)
      have hpos : 0 < Q (j + q) ^ (j + q) := by positivity
      calc c (j + q) * Q (j + q) ^ q =
          (1 / 2) ^ (j + q) * (Q (j + q) ^ q / Q (j + q) ^ (j + q)) := by
            simp only [c]; ring
        _ ≤ (1 / 2) ^ (j + q) * 1 := by
            gcongr
            exact (div_le_one hpos).mpr hpow
        _ ≤ (1 / 2) ^ j := by
            rw [mul_one]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hN.comp_injective Subtype.val_injective
  -- the series test and the tests of each type
  obtain ⟨f, hfs, hfc, hf0⟩ := lineSep_profile
  obtain ⟨Φ, hΦ⟩ := exists_typeSeriesNormTest χ φ₀ (ι := J) (fun j ↦ (p j).1) (fun j ↦ (p j).2)
    (fun j ↦ c j) (fun j ↦ hseen j) (fun j ↦ hc0 j) hcsum f hfs hfc
  let G : ℕ → ℝ → ℂ := fun j t ↦ Complex.exp (↑(-((p j).2 * t)) * Complex.I) * f t
  have hGs (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (G j) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).neg).mul
      contDiff_const).cexp.mul hfs
  have hGc (j : ℕ) : HasCompactSupport (G j) := hfc.mul_left
  choose φ hφ using fun j ↦ exists_characterNormTest (F := F) (χ (p j).1)⁻¹ (G j) (hGs j) (hGc j)
  have hstar (j : ℕ) (x : C𝔽) :
      (((χ (p j).1)⁻¹ x : Circle) : ℂ) = star ((χ (p j).1 x : Circle) : ℂ) := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj]
    rfl
  have hφ' (i : J) (x : C𝔽) :
      (φ i).val x = (((χ (p i).1)⁻¹ x : Circle) : ℂ) * G i (L x) := hφ i x
  have hΦ' (x : C𝔽) : Φ.val x = ∑' i : J, (c i : ℂ) * (φ i).val x := by
    rw [hΦ x, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [hφ' i x, hstar]
    simp only [G]
    ring
  have hGn (i : J) (t : ℝ) : ‖G i t‖ = ‖f t‖ := by
    simp only [G, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hinj : Function.Injective fun i : J ↦ (p i).1 :=
    fun i j he ↦ Subtype.ext (hJinj i i.2 j j.2 he)
  -- the derivative of the Mellin transform of the series at a zero of type `m`
  have hderiv (m : J) : ‖deriv (fun u : ℝ ↦ mellin(Φ, χ (p m).1, (u : ℂ) * Complex.I)) (p m).2‖ =
      c m * ((lineTwoScalar F : ℝ) * ‖∫ t : ℝ, (t : ℂ) * f t‖) := by
    have hM := lineSepTypes_mellin_series (ι := J) (fun i ↦ (p i).1) hχ hinj (fun i ↦ c i)
      (fun i ↦ hc0 i) (by simpa using hcsum 0) (fun i ↦ G i)
      (fun t ↦ ‖f t‖) hGn (fun i ↦ φ i) hφ' Φ hΦ' m
    rw [show (fun u : ℝ ↦ mellin(Φ, χ (p m).1, (u : ℂ) * Complex.I)) =
        fun u : ℝ ↦ (c m : ℂ) * mellin(φ m, χ (p m).1, (u : ℂ) * Complex.I) from funext hM,
      deriv_const_mul_field', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hc0 m),
      lineSep_deriv_characterNormTest _ (G m) (hGs m).continuous (φ m) (hφ m) (p m).2]
    congr 3
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [G]
    have he : Complex.exp (↑(-((p m).2 * t)) * Complex.I) *
        Complex.exp (↑((p m).2 * t) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero]
    calc (t : ℂ) * (Complex.exp (↑(-((p m).2 * t)) * Complex.I) * f t) *
          Complex.exp (↑((p m).2 * t) * Complex.I) =
          (t : ℂ) * f t * (Complex.exp (↑(-((p m).2 * t)) * Complex.I) *
            Complex.exp (↑((p m).2 * t) * Complex.I)) := by ring
      _ = (t : ℂ) * f t := by rw [he, mul_one]
  -- the contradiction
  have hJ0 : 0 < ‖∫ t : ℝ, (t : ℂ) * f t‖ := norm_pos_iff.mpr hf0
  have hsF : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  set D := (lineTwoScalar F : ℝ) * ‖∫ t : ℝ, (t : ℂ) * f t‖ with hD
  have hD0 : 0 < D := mul_pos hsF hJ0
  obtain ⟨C, hC⟩ := hsp Φ
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hD0 (by positivity : (0 : ℝ) < |C| + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨m, hmJ, hmM⟩ : ∃ m ∈ J, M ≤ m := by
    by_contra hcon
    push Not at hcon
    exact hJinf ((Set.finite_lt_nat M).subset fun m hm ↦ hcon m hm)
  have h1 := hC (p m) (p' m) (hsame m) (hne m) (hz m) (hz' m) (hP m)
  rw [hderiv ⟨m, hmJ⟩] at h1
  have h2 : C * h m ^ θ ≤ |C| * h m ^ θ :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (hh0 m).le _)
  have hQm : 0 < Q m ^ m := pow_pos (by linarith [hQ1 m]) m
  have h3 : c m * D * Q m ^ (2 * m) ≤ |C| * (1 / 4) ^ m := by
    calc c m * D * Q m ^ (2 * m) ≤ |C| * h m ^ θ * Q m ^ (2 * m) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by have := hQ1 m; positivity)
      _ = |C| * (h m ^ θ * Q m ^ (2 * m)) := by ring
      _ ≤ |C| * (1 / 4) ^ m := by gcongr; exact hkey m
  have h4 : c m * Q m ^ (2 * m) = (1 / 2) ^ m * Q m ^ m := by
    simp only [c]
    rw [two_mul, pow_add]
    field_simp
  have h5 : (1 / 2) ^ m * (Q m ^ m * D) ≤ (1 / 2) ^ m * (|C| * (1 / 2) ^ m) := by
    calc (1 / 2) ^ m * (Q m ^ m * D) = c m * D * Q m ^ (2 * m) := by rw [mul_right_comm, h4]; ring
      _ ≤ |C| * (1 / 4) ^ m := h3
      _ = (1 / 2) ^ m * (|C| * (1 / 2) ^ m) := by
          rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow]; ring
  have h6 : Q m ^ m * D ≤ |C| * (1 / 2) ^ m := le_of_mul_le_mul_left h5 (by positivity)
  have h7 : D ≤ Q m ^ m * D := le_mul_of_one_le_left hD0.le (one_le_pow₀ (hQ1 m))
  have h8 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) hmM
  have h9 : (1 / 2 : ℝ) ^ M * (|C| + 1) < D := (lt_div_iff₀ (by positivity)).mp hM
  nlinarith [abs_nonneg C, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) M,
    mul_le_mul_of_nonneg_left h8 (abs_nonneg C)]

/-- Paper: Theorem 10.4.3.5(2), p. 472. Over every number field, polynomial separation of the
zeros on the line `Re = a` (`LinePolySep`) is equivalent to the spacing bound
`|M'(γ)| ≤ C |γ' - γ|^θ` for every test, for any exponent `θ > 0`, when the basepoint choice `χ`
is trivial on the image of a norm section.
Deviation: The frozen statement of the scope note of #7406 has no hypothesis `hχ`; the converse
needs that `χ ω` restricts to `ω` on the norm-one classes, so that distinct types give distinct
characters (for a `χ` that sends every `ω` to one character, a test sees every type).
Reconstruction: The paper does not state this. It is `forall_lineMellinSpacing_of_linePolySep`
and `linePolySep_test_of_forall_spacing_of_basepoint`; it is
`linePolySep_iff_forall_lineMellinSpacing_of_finite` without the hypothesis `hfin`. -/
theorem linePolySep_iff_forall_lineMellinSpacing (a : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : Function.RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) {θ : ℝ} (hθ : 0 < θ) :
    LinePolySep a χ ↔ ∀ φ : BruhatCompactSupport C𝔽, LineMellinSpacing a χ φ θ := by
  refine ⟨fun h φ ↦ forall_lineMellinSpacing_of_linePolySep a χ τ hτ hχτ hθ h φ, fun h φ₀ ↦ ?_⟩
  obtain ⟨c, hc, N, hN⟩ := linePolySep_test_of_forall_spacing_of_basepoint a hχ hθ
    (fun _ _ ↦ True) (fun φ ↦ (h φ).imp fun _ hC p p' h1 h2 h3 h4 _ ↦ hC p p' h1 h2 h3 h4) φ₀
  exact ⟨c, hc, N, fun p p' h1 h2 h3 h4 h5 ↦ hN p p' h1 h2 h3 h4 trivial h5⟩

end RiemannMasullo
