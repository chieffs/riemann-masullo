module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineFracSufficient
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineRelSep
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing
import RiemannMasullo.Ch12_TraceGeometric.Sec5

/-! # Triple separation and the far field of the lifts at width zero and `2 < s ≤ 3`

Theorem 10.4.3.5(2), p. 472 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove`), at width
`α = 0` (#7406).

* `LineTripleSep`: three distinct zeros of one angular type that a test sees are not
  super-polynomially close together. `linePolySep_iff_lineRelPolySep_and_lineTripleSep`: the
  polynomial separation `LinePolySep` of `Sec4b_LineSeparation` is the relative separation
  `LineRelPolySep` of `Sec4b_LineRelSep` together with `LineTripleSep`.
* `forall_farField_of_blocks_bddAbove_line_mid`: at `2 < s ≤ 3` the open statement for every test,
  with one Markushevich basis, bounds the far field `|t - γ| |F_j(t)|` of the transform of every
  lift polynomially in the height `|γ|`, for each angular type. The proof is the gliding hump of
  `lineTypeRelSep_of_forall_flat` (`relSep_glidingHump`) against the rows of the jets
  (`lineMid_jets_of_blocks_le`, `lineMid_output_le`).
* Over `ℚ` at `2 < s ≤ 3` (`lineMid_between_rat`, `lineThree_between_rat`): the open statement for
  every test and every basis is equivalent to `LinePolySep` exactly when it implies
  `LineTripleSep` (`blocks_bddAbove_line_mid_iff_linePolySep_rat_of_lineTripleSep`,
  `blocks_bddAbove_line_mid_iff_linePolySep_rat_iff`).

This file does not import `Sec4b_Isolated`.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set UniformSpace
open scoped NNReal ENNReal NumberField.AdeleRing TensorProduct Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## Triple separation -/

section Zeros

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "lorder(" χ ", " a ", " p ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (p).1))
    (((a : ℝ) : ℂ) + (((p).2 : ℝ) : ℂ) * Complex.I)
local notation "mellin(" φ ", " η ", " w ")" =>
  (∫ g : C𝔽, (φ).val g * ideleClassNormTwist (η) (w) g ∂μ𝔽)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (what the theorem asks of the zeros on the line, #7406).
Triple separation: for every test `φ` there are `c > 0` and `N` such that any three distinct
zeros `a + iγ`, `a + iγ'`, `a + iγ''` of one angular type that `φ` sees have
`max(|γ' - γ|, |γ'' - γ|) ≥ c (1 + |γ| + size)^(-N)`: no cluster of three zeros is
super-polynomially small. The quantifiers are those of `LinePolySep`.
Reconstruction: The paper does not state this. It is the second half of
`linePolySep_iff_lineRelPolySep_and_lineTripleSep`, the frozen definition of the scope note on
#7406 for the forward direction at width zero. -/
def LineTripleSep (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽) : Prop :=
  ∀ φ : BruhatCompactSupport C𝔽, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ p p' p'' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p''.1 = p.1 → p' ≠ p → p'' ≠ p → p'' ≠ p' →
      0 < lorder(χ, a, p) → 0 < lorder(χ, a, p') → 0 < lorder(χ, a, p'') →
      (∃ w : ℂ, mellin(φ, χ p.1, w) ≠ 0) →
      c ≤ max |p'.2 - p.2| |p''.2 - p.2| * (1 + |p.2| + heckeArchSize (χ p.1)) ^ N

/-- `1 ≤ 1 + |γ| + size`. -/
private theorem one_le_lineSepHeight (γ : ℝ) (ψ : PontryaginDual C𝔽) :
    1 ≤ 1 + |γ| + heckeArchSize ψ := by
  linarith [abs_nonneg γ, heckeArchSize_nonneg ψ]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (what the theorem asks of the zeros on the line, #7406).
Polynomial separation implies relative polynomial separation: `c ρ^N ≤ c` for `ρ ≤ 1`.
Reconstruction: The paper does not state either condition; this compares the definitions
`LinePolySep` of `Sec4b_LineSeparation` and `LineRelPolySep` of `Sec4b_LineRelSep`. -/
theorem lineRelPolySep_of_linePolySep (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (h : LinePolySep a χ) : LineRelPolySep a χ := by
  intro φ
  obtain ⟨c, hc, N, hN⟩ := h φ
  refine ⟨c, hc, N, fun p p' h1 h2 hp hp' hw ρ hρ hρ1 _ ↦ ?_⟩
  calc c * ρ ^ N ≤ c * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.le hρ1) hc.le
    _ = c := mul_one c
    _ ≤ _ := hN p p' h1 h2 hp hp' hw

/-- Paper: Theorem 10.4.3.5(2), p. 472 (what the theorem asks of the zeros on the line, #7406).
Polynomial separation implies triple separation: the pair `(γ, γ')` of a triple already has
`|γ' - γ| ≥ c (1 + |γ| + size)^(-N)`.
Reconstruction: The paper does not state either condition; this compares the definitions
`LinePolySep` of `Sec4b_LineSeparation` and `LineTripleSep`. -/
theorem lineTripleSep_of_linePolySep (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (h : LinePolySep a χ) : LineTripleSep a χ := by
  intro φ
  obtain ⟨c, hc, N, hN⟩ := h φ
  refine ⟨c, hc, N, fun p p' p'' h1 _ h2 _ _ hp hp' _ hw ↦ ?_⟩
  exact (hN p p' h1 h2 hp hp' hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans (one_le_lineSepHeight _ _)) N))

/-- Paper: Theorem 10.4.3.5(2), p. 472 (what the theorem asks of the zeros on the line, #7406).
Polynomial separation of the zeros on the line is relative polynomial separation together with
triple separation. Write `Q = 1 + |γ| + size ≥ 1`. `→`: `lineRelPolySep_of_linePolySep` and
`lineTripleSep_of_linePolySep`. `←`: let `(c_T, N_T)` and `(c_R, N_R)` be the constants of the
two conditions for a test, and let `a + iγ`, `a + iγ'` be distinct zeros of one type that it sees.
If a third zero `γ''` of the type has `|γ'' - γ| < c_T Q^(-N_T)`, the triple clause at
`(γ, γ', γ'')` gives `|γ' - γ| ≥ c_T Q^(-N_T)`. Otherwise every third zero is at distance at
least `ρ = min(1, c_T) Q^(-N_T) ≤ 1` from `γ`, and the relative clause at radius `ρ` gives
`|γ' - γ| ≥ c_R ρ^(N_R) Q^(-N_R) = c_R min(1, c_T)^(N_R) Q^(-N_R - N_T N_R)`. No nearest third
zero is needed, so the finiteness of the zeros at bounded height (`lineSep_zeros_finite`) is not
used.
Reconstruction: The paper does not state any of the three conditions. -/
theorem linePolySep_iff_lineRelPolySep_and_lineTripleSep (a : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) :
    LinePolySep a χ ↔ LineRelPolySep a χ ∧ LineTripleSep a χ := by
  refine ⟨fun h ↦ ⟨lineRelPolySep_of_linePolySep a χ h, lineTripleSep_of_linePolySep a χ h⟩, ?_⟩
  rintro ⟨hrel, htri⟩ φ
  obtain ⟨cR, hcR, NR, hR⟩ := hrel φ
  obtain ⟨cT, hcT, NT, hT⟩ := htri φ
  have hc₁ : 0 < min 1 cT := lt_min one_pos hcT
  refine ⟨min cT (cR * min 1 cT ^ NR), lt_min hcT (mul_pos hcR (pow_pos hc₁ NR)),
    NT + NR + NT * NR, fun p p' h1 hne hp hp' hw ↦ ?_⟩
  set Q := 1 + |p.2| + heckeArchSize (χ p.1) with hQ
  have hQ1 : 1 ≤ Q := one_le_lineSepHeight _ _
  have hQ0 : 0 < Q := by linarith
  have hd : 0 ≤ |p'.2 - p.2| := abs_nonneg _
  have hQNT : 0 < Q ^ NT := pow_pos hQ0 NT
  by_cases hthird : ∃ q : PontryaginDual C₁ × ℝ, q.1 = p.1 ∧ q ≠ p ∧ q ≠ p' ∧
      0 < lorder(χ, a, q) ∧ |q.2 - p.2| * Q ^ NT < cT
  · obtain ⟨q, hq1, hqp, hqp', hq, hqd⟩ := hthird
    have h3 := hT p p' q h1 hq1 hne hqp hqp' hp hp' hq hw
    have hpair : cT ≤ |p'.2 - p.2| * Q ^ NT := by
      rcases le_total |p'.2 - p.2| |q.2 - p.2| with hle | hle
      · rw [max_eq_right hle] at h3
        exact absurd h3 (not_le.mpr hqd)
      · rwa [max_eq_left hle] at h3
    calc min cT (cR * min 1 cT ^ NR) ≤ cT := min_le_left _ _
      _ ≤ |p'.2 - p.2| * Q ^ NT := hpair
      _ ≤ |p'.2 - p.2| * Q ^ (NT + NR + NT * NR) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (by omega)) hd
  · push Not at hthird
    set ρ := min 1 cT / Q ^ NT with hρ
    have hρ0 : 0 < ρ := div_pos hc₁ hQNT
    have hρ1 : ρ ≤ 1 := (div_le_one hQNT).mpr
      ((min_le_left _ _).trans (one_le_pow₀ hQ1))
    have hiso : ∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → q ≠ p' →
        0 < lorder(χ, a, q) → ρ ≤ |q.2 - p.2| := by
      intro q hq1 hqp hqp' hq
      have h := hthird q hq1 hqp hqp' hq
      rw [hρ, div_le_iff₀ hQNT]
      exact (min_le_right _ _).trans h
    have h2 := hR p p' h1 hne hp hp' hw ρ hρ0 hρ1 hiso
    have hρN : ρ ^ NR * (Q ^ NT) ^ NR = min 1 cT ^ NR := by
      rw [← mul_pow, hρ, div_mul_cancel₀ _ hQNT.ne']
    calc min cT (cR * min 1 cT ^ NR) ≤ cR * min 1 cT ^ NR := min_le_right _ _
      _ = cR * ρ ^ NR * Q ^ (NT * NR) := by rw [pow_mul, ← hρN]; ring
      _ ≤ |p'.2 - p.2| * Q ^ NR * Q ^ (NT * NR) :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hQ0.le _)
      _ = |p'.2 - p.2| * Q ^ (NR + NT * NR) := by rw [pow_add]; ring
      _ ≤ |p'.2 - p.2| * Q ^ (NT + NR + NT * NR) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (by omega)) hd

end Zeros

/-! ## The far field of the lifts at `2 < s ≤ 3` -/

section MidCore

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "mellin(" φ ", " η ", " w ")" =>
  (∫ g : C𝔽, (φ).val g * ideleClassNormTwist (η) (w) g ∂μ𝔽)

variable (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hs : 1 < s)

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev F a hI hs₀
local notation "H(" a ", " hα ", " hs ")" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "Aφ(" φ ")" => hardySobolevTestAction (ideleClassTamagawaMeasure F)
  (continuousIdeleClassNorm F) (-0) 0 s hI hs₀ φ
local notation "Gₐ" => geometricProjection (F := F) a hα hs₀
local notation "order(" χ ", " a ", " z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
    (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros(" χ ", " a ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ, a, z)}
local notation "jetCount(" χ ", " z ")" =>
  spectralStripMultiplicity 0 s (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jets(" χ ")" => SpectralStripJetIndex (F := F) χ a 0 s
local notation "jet(" χ ", " z ", " m ")" =>
  (⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩ : jets(χ))
local notation "Bases(" χ ", " x ", " f ")" => (IsSpectralMarkushevichBasis x f ∧ ∀ j,
  spectralSobolevDualEmbedding F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
local notation "geometricBlock(" φ ", " χ ", " x ", " f ", " z ")" =>
  (∑ m : Fin (jetCount(χ, z)),
    (⟨((f jet(χ, z, m)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m))))),
      smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _))
local notation "blocksBdd(" φ ", " χ ", " x ", " f ")" =>
  BddAbove (range fun K : Finset zeros(χ, a, 0) ↦
    traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)))
/-- The transform on the line of the lift of the basis vector `x j`, at `t`, against the type of
`j`: `F_j(t) = ∫ S_a x_j · χ_ω e^{(ti) L}` (as in `lineMid_growth_uniform`). -/
local notation "transform(" χ ", " x ", " j ", " t ")" =>
  ∫ g, Sₐ(x j) g * (((χ (j).val.1) g : ℂ) * Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))
    ∂μ𝔽

/-- At width zero and `1 < s`, the transform of the lift of `x j` is at most the norm of a Riesz
vector, `(c ∫ (1 + τ²)^{-s/2})^{1/2}`, times the norm of the lift. -/
private theorem lineZero_transform_le (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → H(a, hα, hs)) (j : jets(χ)) (t : ℝ) :
    ‖transform(χ, x, j, t)‖ ≤ Real.sqrt ((lineTwoScalar F : ℝ) *
      ∫ τ, (intervalSobolevDensity (-0) 0 s τ)⁻¹) * ‖Sₐ(x j)‖ := by
  have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
  have hw : Integrable (fun τ : ℝ ↦ Real.exp (2 * ((t : ℂ) * Complex.I).re * τ) *
      (intervalSobolevDensity (-0) 0 s τ)⁻¹) := by
    simp only [hre, mul_zero, zero_mul, Real.exp_zero, one_mul]
    exact stripSpacing_line_integrable hs
  obtain ⟨r, hrn, hr⟩ := stripSpacing_riesz_exp_of_integrable (F := F) (α := 0) (s := s)
    (χ j.val.1) hw
  simp only [hre, mul_zero, zero_mul, Real.exp_zero, one_mul] at hrn
  rw [← (hr Sₐ(x j)).2, ← hrn]
  exact norm_inner_le_norm _ _

/-- At width zero and `1 < s ≤ 3`, the row of a jet `j` that has a second zero of its type bounds
`|M(t) - M(γ)| |F_j(t)|` by the bound `B` of the block sums (`lineMid_jets_of_blocks_le`,
`lineMid_jet_norm_ge`, `lineMid_output_le`). -/
private theorem lineZero_row (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hs3 : s ≤ 3) (φ : BruhatCompactSupport C𝔽) {B : ℝ}
    (hB : ∀ K : Finset zeros(χ, a, 0), traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)) ≤ B)
    (j j' : jets(χ)) (hsame : j'.val.1 = j.val.1) (hne : j'.val.2.2.1 ≠ j.val.2.2.1) (t : ℝ) :
    ‖lineMellin (χ j.val.1) φ t - lineMellin (χ j.val.1) φ j.val.2.2.1‖ *
      ‖transform(χ, x, j, t)‖ ≤ B := by
  let z : zeros(χ, a, 0) :=
    ⟨(j.val.1, j.val.2.1, j.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα j⟩
  let z' : zeros(χ, a, 0) :=
    ⟨(j'.val.1, j'.val.2.1, j'.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα j'⟩
  have hzz : z' ≠ z := fun h ↦ hne (congrArg (fun w : zeros(χ, a, 0) ↦ w.val.2.2) h)
  obtain ⟨m₀, -, -, -, hrow0⟩ := lineMid_jets_of_blocks_le a hα hs φ χ x f hb rfl hs3 hB
    (δ := 0) z z' hsame hzz (fun w _ _ _ ↦ abs_nonneg _)
  have hjet : (jet(χ, z, m₀) : jets(χ)) = j := by
    have h1 := (spectralStripJet_data_line χ hs3 jet(χ, z, m₀)).2.1
    have h2 := (spectralStripJet_data_line χ hs3 j).2.1
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (h1.trans h2.symm))))
  rw [hjet] at hrow0
  have hrow1 : ‖(f j).comp (Θ₀).mkQL‖ *
      ‖Aφ(φ) (Sₐ(x j)) - lineMellin (χ j.val.1) φ j.val.2.2.1 • Sₐ(x j)‖ ≤ B := hrow0
  have hlow := lineMid_jet_norm_ge a hα hI hs₀ hs hs3 χ f hb.2 j
  have hY := lineMid_output_le hI hs₀ hs φ (χ j.val.1) j.val.2.2.1 t Sₐ(x j)
  rw [norm_mul] at hY
  exact hY.trans ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrow1)

/-- At width zero and `s ≤ 3`, the jets of one type at height at most `T` are finitely many: each
zero keeps one jet, of order zero, and the zeros are finitely many (`lineSep_zeros_finite`). -/
private theorem lineZero_jets_finite (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hs3 : s ≤ 3)
    (ω : PontryaginDual C₁) (T : ℝ) :
    {j : jets(χ) | j.val.1 = ω ∧ |j.val.2.2.1| ≤ T}.Finite := by
  refine Set.Finite.of_finite_image (f := fun j : jets(χ) ↦ j.val.2.2.1)
    ((lineSep_zeros_finite a T (χ ω)).subset ?_) ?_
  · rintro _ ⟨j, ⟨hj1, hjT⟩, rfl⟩
    refine ⟨hjT, ?_⟩
    have h := (SpectralStripJetIndex.mem_strip_order_pos (le_refl (0 : ℝ)) j).2
    have h0 := (spectralStripJet_data_line χ hs3 j).1
    rw [h0, add_zero, hj1] at h
    exact h
  · intro j hj j' hj' heq
    have h0 := spectralStripJet_data_line χ hs3 j
    have h0' := spectralStripJet_data_line χ hs3 j'
    exact Subtype.ext (Prod.ext (hj.1.trans hj'.1.symm) (Prod.ext (h0.1.trans h0'.1.symm)
      (Prod.ext heq (h0.2.1.trans h0'.2.1.symm))))

/-- The test of the gliding hump for increments, with exponent one. If `Pair m γ e`, with
`e ≥ 0`, holds at heights `|γ|` as large as wanted with `e (1 + |γ|)^N` as small as wanted, for
every `m` and `N`, there are a test `φ`, pairs `Pair m γ_m e_m` and coefficients `c_m ≥ 2^m e_m`
such that the Mellin transform `M` of `φ` at `ψ` on the line has
`|M(γ_m + u) - M(γ_m)| ≥ κ c_m |u|` for `|u| ≤ 1/2`, with `κ > 0` independent of `m`
(`relSep_glidingHump`, with the profile `relSep_profile`, as in
`lineTypeRelSep_of_forall_flat`). -/
private theorem lineZero_humpTest (ψ : PontryaginDual C𝔽) {Pair : ℕ → ℝ → ℝ → Prop}
    (hh : ∀ m γ e, Pair m γ e → 0 ≤ e)
    (hesc : ∀ (m N : ℕ) (T ε : ℝ), 0 < ε →
      ∃ γ e : ℝ, Pair m γ e ∧ T ≤ |γ| ∧ e * (1 + |γ|) ^ N < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ φ : BruhatCompactSupport C𝔽, ∃ γs es cs : ℕ → ℝ,
      (∀ m, Pair m (γs m) (es m)) ∧ (∀ m, 2 ^ m * es m ≤ cs m) ∧
      ∀ (m : ℕ) (u : ℝ), |u| ≤ 1 / 2 →
        κ * cs m * |u| ≤ ‖lineMellin ψ φ (γs m + u) - lineMellin ψ φ (γs m)‖ := by
  -- The profile and its Fourier transform.
  obtain ⟨fp, hfs, hfc, hf0, hsupp, hm₁⟩ := relSep_profile
  set fc : ℝ → ℂ := fun t ↦ (fp t : ℂ) with hfc_def
  have hfcs : ContDiff ℝ (⊤ : ℕ∞) fc := Complex.ofRealCLM.contDiff.comp hfs
  have hfcc : HasCompactSupport fc := hfc.comp_left Complex.ofReal_zero
  set g : ℝ → ℂ := fun v ↦ ∫ t : ℝ, Complex.exp (↑(v * t) * Complex.I) * fc t with hg
  set J : ℝ → ℂ := fun v ↦ ∫ t : ℝ, Complex.exp (↑(v * t) * Complex.I) * ((t : ℂ) * fc t)
    with hJ
  have hJ0v : J 0 = ((∫ t : ℝ, t * fp t : ℝ) : ℂ) := by
    simp only [J, fc]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp
  have hJ0 : 0 < ‖J 0‖ := by
    rw [hJ0v, Complex.norm_real, Real.norm_of_nonneg hm₁.le]
    exact hm₁
  have hJd := lineSep_fourier_decay (g := fun t : ℝ ↦ (t : ℂ) * fc t)
    (Complex.ofRealCLM.contDiff.mul hfcs) hfcc.mul_left
  have hgJ : ∀ v u B : ℝ, (∀ w : ℝ, |w - v| ≤ |u| → ‖J w‖ ≤ B) → ‖g (v + u) - g v‖ ≤ B * |u| :=
    relSep_norm_sub_le (fun v ↦ relSep_hasDerivAt hfcs.continuous hfcc v)
  have hmain : ∀ u : ℝ, |u| ≤ 1 → ‖J 0‖ * |u| ≤ 2 * ‖g u - g 0‖ := by
    intro u hu
    rw [hJ0v, Complex.norm_real, Real.norm_of_nonneg hm₁.le]
    exact relSep_main hfs.continuous hfc hf0 hsupp hm₁.le hu
  -- The gliding hump.
  obtain ⟨γs, cs, es, hpair, hc0, hsumm, hce, hlow⟩ :=
    relSep_glidingHump one_pos hJ0 hJd hgJ hmain hh hesc
  have hcsum : Summable cs := by simpa using hsumm 0
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ,
      E = fun t ↦ ∑' k, (cs k : ℂ) * Complex.exp (↑(-(γs k * t)) * Complex.I) := ⟨_, rfl⟩
  have hEs : ContDiff ℝ (⊤ : ℕ∞) E := hE ▸ lineSep_series_contDiff (fun k ↦ (hc0 k).le) hsumm
  have hGs : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ fc t * E t := hfcs.mul hEs
  have hGc : HasCompactSupport fun t ↦ fc t * E t := hfcc.mul_right
  obtain ⟨φ, hφ⟩ := exists_characterNormTest ψ⁻¹ _ hGs hGc
  have hcF0 : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  -- The Mellin transform of `φ` at `ψ` on the line.
  have hgb (v : ℝ) : ‖g v‖ ≤ ∫ t : ℝ, ‖fc t‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
  have hsumg (u : ℝ) : Summable fun k ↦ (cs k : ℂ) * g (u - γs k) := by
    refine Summable.of_norm_bounded (hcsum.mul_right (∫ t : ℝ, ‖fc t‖)) fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 k).le]
    exact mul_le_mul_of_nonneg_left (hgb _) (hc0 k).le
  have hMv (u : ℝ) :
      lineMellin ψ φ u = (lineTwoScalar F : ℝ) • ∑' k, (cs k : ℂ) * g (u - γs k) := by
    change mellin(φ, ψ, (u : ℂ) * Complex.I) = _
    rw [relSep_mellin_characterNormTest ψ _ hGs.continuous φ hφ u]
    congr 1
    rw [hE]
    exact relSep_integral_series hfcs.continuous hfcc (fun k ↦ (hc0 k).le) hcsum u
  refine ⟨(lineTwoScalar F : ℝ) * ‖J 0‖ / 4, by positivity, φ, γs, es, cs, hpair,
    fun m ↦ by simpa only [Real.rpow_one] using hce m, fun m u hu ↦ ?_⟩
  have hdiff : lineMellin ψ φ (γs m + u) - lineMellin ψ φ (γs m) =
      (lineTwoScalar F : ℝ) • ∑' k, (cs k : ℂ) * (g (γs m - γs k + u) - g (γs m - γs k)) := by
    rw [hMv (γs m + u), hMv (γs m), ← smul_sub, ← (hsumg _).tsum_sub (hsumg _)]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [mul_sub, show γs m + u - γs k = γs m - γs k + u by ring]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  calc (lineTwoScalar F : ℝ) * ‖J 0‖ / 4 * cs m * |u| =
        (lineTwoScalar F : ℝ) * (cs m * ‖J 0‖ * |u| / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlow m u hu) (NNReal.coe_nonneg _)

/-- The far field of the lifts at width zero, written with `α = 0` substituted (the body of
`forall_farField_of_blocks_bddAbove_line_mid`). -/
private theorem forall_farField_line_zero
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hs3 : s ≤ 3)
    (hbdd : ∀ φ : BruhatCompactSupport C𝔽, blocksBdd(φ, χ, x, f)) (ω : PontryaginDual C₁) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ j : jets(χ), j.val.1 = ω → ∀ t : ℝ, |t - j.val.2.2.1| ≤ 1 / 2 →
      |t - j.val.2.2.1| * ‖transform(χ, x, j, t)‖ ≤ C * (1 + |j.val.2.2.1|) ^ K := by
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = Real.sqrt ((lineTwoScalar F : ℝ) *
      ∫ τ, (intervalSobolevDensity (-0) 0 s τ)⁻¹) := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := hc₀ ▸ Real.sqrt_nonneg _
  -- At bounded height the lifts of the jets of type `ω` are bounded.
  have hU : ∀ T : ℝ, ∃ U : ℝ, 0 ≤ U ∧ ∀ j : jets(χ), j.val.1 = ω → |j.val.2.2.1| ≤ T →
      ‖Sₐ(x j)‖ ≤ U := by
    intro T
    obtain ⟨U, hU⟩ := ((lineZero_jets_finite a χ hs3 ω T).image fun j ↦ ‖Sₐ(x j)‖).bddAbove
    exact ⟨max U 0, le_max_right _ _,
      fun j hj1 hjT ↦ (hU ⟨j, ⟨hj1, hjT⟩, rfl⟩).trans (le_max_left _ _)⟩
  -- Suppose the far field is not polynomially bounded.
  by_contra hneg
  push Not at hneg
  let Λ : jets(χ) → ℝ → ℝ := fun j t ↦ |t - j.val.2.2.1| * ‖transform(χ, x, j, t)‖
  let Pair : ℕ → ℝ → ℝ → Prop := fun _ γ e ↦ ∃ j : jets(χ), j.val.1 = ω ∧ j.val.2.2.1 = γ ∧
    ∃ t : ℝ, |t - γ| ≤ 1 / 2 ∧ 0 < Λ j t ∧ e = (Λ j t)⁻¹
  have hh : ∀ m γ e, Pair m γ e → 0 ≤ e := by
    rintro m γ e ⟨j, -, -, t, -, hΛ, rfl⟩
    exact inv_nonneg.mpr hΛ.le
  have hesc : ∀ (m N : ℕ) (T ε : ℝ), 0 < ε →
      ∃ γ e : ℝ, Pair m γ e ∧ T ≤ |γ| ∧ e * (1 + |γ|) ^ N < ε := by
    intro m N T ε hε
    obtain ⟨U, hU0, hUb⟩ := hU T
    obtain ⟨j, hj1, t, ht, hlt⟩ := hneg (ε⁻¹ + c₀ * U) N
    have hR1 : 1 ≤ (1 + |j.val.2.2.1|) ^ N := one_le_pow₀ (by linarith [abs_nonneg j.val.2.2.1])
    have hC : 0 < ε⁻¹ + c₀ * U := by positivity
    have hΛ : 0 < Λ j t := lt_of_le_of_lt (by positivity) hlt
    refine ⟨j.val.2.2.1, (Λ j t)⁻¹, ⟨j, hj1, rfl, t, ht, hΛ, rfl⟩, ?_, ?_⟩
    · by_contra hTγ
      push Not at hTγ
      have h1 : Λ j t ≤ c₀ * U :=
        calc Λ j t ≤ 1 * (c₀ * ‖Sₐ(x j)‖) :=
              mul_le_mul (ht.trans (by norm_num)) (hc₀ ▸ lineZero_transform_le a hα hs χ x j t)
                (norm_nonneg _) zero_le_one
          _ ≤ c₀ * U := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left (hUb j hj1 hTγ.le) hc₀0
      have h2 : c₀ * U ≤ (ε⁻¹ + c₀ * U) * (1 + |j.val.2.2.1|) ^ N :=
        calc c₀ * U ≤ ε⁻¹ + c₀ * U := le_add_of_nonneg_left (by positivity)
          _ = (ε⁻¹ + c₀ * U) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hR1 hC.le
      exact lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) hlt)
    · have h1 : ε⁻¹ * (1 + |j.val.2.2.1|) ^ N < Λ j t :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (by positivity)) hlt
      rw [inv_mul_lt_iff₀ hΛ]
      calc (1 + |j.val.2.2.1|) ^ N = ε * (ε⁻¹ * (1 + |j.val.2.2.1|) ^ N) := by field_simp
        _ < ε * Λ j t := mul_lt_mul_of_pos_left h1 hε
        _ = Λ j t * ε := mul_comm _ _
  -- Every jet of type `ω` has a second zero of its type.
  have hpartner : ∀ j : jets(χ), j.val.1 = ω →
      ∃ j' : jets(χ), j'.val.1 = j.val.1 ∧ j'.val.2.2.1 ≠ j.val.2.2.1 := by
    intro j hj
    obtain ⟨γ', e', ⟨j', hj'1, hj'γ, -⟩, hT, -⟩ := hesc 0 0 (|j.val.2.2.1| + 1) 1 one_pos
    refine ⟨j', hj'1.trans hj.symm, fun heq ↦ ?_⟩
    rw [← hj'γ, heq] at hT
    linarith
  -- The test of the gliding hump, and a step `m` with `2^m` beyond the bound of its block sums.
  obtain ⟨κ, hκ, φ, γs, es, cs, hpair, hce, hlow⟩ := lineZero_humpTest (χ ω) hh hesc
  obtain ⟨B, hB⟩ := hbdd φ
  obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)
    |>.eventually_gt_atTop (|B| / κ)).exists
  obtain ⟨j, hj1, hjγ, t, ht, hΛ, hee⟩ := hpair m
  obtain ⟨j', hj'1, hj'ne⟩ := hpartner j hj1
  have hR := lineZero_row a hα hs χ x f hb hs3 φ (fun K ↦ hB ⟨K, rfl⟩) j j' hj'1 hj'ne t
  have hl := hlow m (t - γs m) ht
  rw [add_sub_cancel, ← hj1, ← hjγ] at hl
  have hc : 2 ^ m ≤ cs m * Λ j t := by
    have h := hce m
    rw [hee, mul_inv_le_iff₀ hΛ] at h
    exact h
  have hkey : κ * (cs m * Λ j t) ≤ B :=
    calc κ * (cs m * Λ j t) = κ * cs m * |t - j.val.2.2.1| * ‖transform(χ, x, j, t)‖ := by
          simp only [Λ]; ring
      _ ≤ ‖lineMellin (χ j.val.1) φ t - lineMellin (χ j.val.1) φ j.val.2.2.1‖ *
            ‖transform(χ, x, j, t)‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
      _ ≤ B := hR
  have h2m : κ * 2 ^ m ≤ B := (mul_le_mul_of_nonneg_left hc hκ.le).trans hkey
  have h4 := (div_lt_iff₀ hκ).mp hm
  linarith [le_abs_self B]

end MidCore

section Mid

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F

variable (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev F a hI hs₀
local notation "H(" a ", " hα ", " hs ")" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "Aφ(" φ ")" => hardySobolevTestAction (ideleClassTamagawaMeasure F)
  (continuousIdeleClassNorm F) (-α) α s hI hs₀ φ
local notation "Gₐ" => geometricProjection (F := F) a hα hs₀
local notation "order(" χ ", " a ", " z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
    (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros(" χ ", " a ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ, a, z)}
local notation "jetCount(" χ ", " z ")" =>
  spectralStripMultiplicity α s (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jets(" χ ")" => SpectralStripJetIndex (F := F) χ a α s
local notation "jet(" χ ", " z ", " m ")" =>
  (⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩ : jets(χ))
local notation "Bases(" χ ", " x ", " f ")" => (IsSpectralMarkushevichBasis x f ∧ ∀ j,
  spectralSobolevDualEmbedding F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
local notation "geometricBlock(" φ ", " χ ", " x ", " f ", " z ")" =>
  (∑ m : Fin (jetCount(χ, z)),
    (⟨((f jet(χ, z, m)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m))))),
      smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _))
local notation "blocksBdd(" φ ", " χ ", " x ", " f ")" =>
  BddAbove (range fun K : Finset zeros(χ, a, α) ↦
    traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)))
/-- The transform on the line of the lift of the basis vector `x j`, at `t`, against the type of
`j`: `F_j(t) = ∫ S_a x_j · χ_ω e^{(ti) L}` (as in `lineMid_growth_uniform`). -/
local notation "transform(" χ ", " x ", " j ", " t ")" =>
  ∫ g, Sₐ(x j) g * (((χ (j).val.1) g : ℂ) * Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))
    ∂μ𝔽

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero and `2 < s ≤ 3`,
#7406). At width zero and `2 < s ≤ 3`, the open statement for every test, with one Markushevich
basis realizing the strip jets, bounds the far field of every lift polynomially in the height:
for each angular type `ω` there are `C` and `K` with `|t - γ| |F_j(t)| ≤ C (1 + |γ|)^K` for every
jet `j` of type `ω` at the ordinate `γ` and every `|t - γ| ≤ 1/2`, where
`F_j(t) = ∫ S_a x_j · χ_ω e^{(ti) L}` is the transform of the lift.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
frozen statement `PolyFarField` (A2) of the scope note on #7406 for the forward direction. Each
zero keeps one jet, and the row of the jet at `γ` bounds `|M(t) - M(γ)| |F_j(t)|` by the bound
`B` of the block sums (`lineMid_jets_of_blocks_le`, `lineMid_jet_norm_ge`, `lineMid_output_le`).
If the far field is not polynomially bounded, then, since at bounded height there are finitely
many jets (`lineSep_zeros_finite`) and each transform is bounded by the norm of a Riesz vector
times that of the lift, there are failures `(γ_m, t_m)` at heights as large as wanted with
`e_m (1 + |γ_m|)^N` as small as wanted, where `e_m = 1/(|t_m - γ_m| |F(t_m)|)`. The gliding hump
for increments (`relSep_glidingHump`, with exponent one) gives a test with
`|M(γ_m + u) - M(γ_m)| ≥ c_F c_m ‖J 0‖ |u| / 4` for `|u| ≤ 1/2` and `c_m ≥ 2^m e_m`, and the
row of the jet at `γ_m` is then at least `2^m c_F ‖J 0‖ / 4`, which is unbounded in `m`. Neither
`2 < s` nor the basepoint choice is used: the argument holds at `1 < s ≤ 3`. -/
theorem forall_farField_of_blocks_bddAbove_line_mid
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs2 : 2 < s) (hs3 : s ≤ 3)
    (hbdd : ∀ φ : BruhatCompactSupport C𝔽, blocksBdd(φ, χ, x, f)) (ω : PontryaginDual C₁) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ j : jets(χ), j.val.1 = ω → ∀ t : ℝ, |t - j.val.2.2.1| ≤ 1 / 2 →
      |t - j.val.2.2.1| * ‖transform(χ, x, j, t)‖ ≤ C * (1 + |j.val.2.2.1|) ^ K := by
  -- Neither the basepoint choice nor `2 < s` is used: the argument holds at `1 < s ≤ 3`.
  have _hχ : IsSpectralBasepointChoice χ := hχ
  have _hs2 : 2 < s := hs2
  subst hline
  exact forall_farField_line_zero a hα hs χ x f hb hs3 hbdd ω

end Mid

/-! ## Over `ℚ`: the equivalence with `LinePolySep` and triple separation -/

section Rat

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

local notation "Cℚ" => IdeleClassGroup (𝓞 ℚ) ℚ
local notation "C₁ℚ" => (ideleClassNorm ℚ).ker

variable (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev ℚ a hI hs₀
local notation "H(" a ", " hα ", " hs ")" =>
  spectralSobolevQuotient ℚ a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "Aφ(" φ ")" => hardySobolevTestAction (ideleClassTamagawaMeasure ℚ)
  (continuousIdeleClassNorm ℚ) (-α) α s hI hs₀ φ
local notation "Gₐ" => geometricProjection (F := ℚ) a hα hs₀
local notation "order(" χ ", " a ", " z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
    (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros(" χ ", " a ", " α ")" => {z : PontryaginDual C₁ℚ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ, a, z)}
local notation "jetCount(" χ ", " z ")" =>
  spectralStripMultiplicity α s (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jets(" χ ")" => SpectralStripJetIndex (F := ℚ) χ a α s
local notation "jet(" χ ", " z ", " m ")" =>
  (⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩ : jets(χ))
local notation "Bases(" χ ", " x ", " f ")" => (IsSpectralMarkushevichBasis x f ∧ ∀ j,
  spectralSobolevDualEmbedding ℚ a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := ℚ) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
local notation "geometricBlock(" φ ", " χ ", " x ", " f ", " z ")" =>
  (∑ m : Fin (jetCount(χ, z)),
    (⟨((f jet(χ, z, m)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m))))),
      smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _))
local notation "blocksBdd(" φ ", " χ ", " x ", " f ")" =>
  BddAbove (range fun K : Finset zeros(χ, a, α) ↦
    traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)))

/-- `lineMid_between_rat` and `lineThree_between_rat` together, at `2 < s ≤ 3`. -/
private theorem lineMid_between_rat_le (ha : 0 < a) (χ : PontryaginDual C₁ℚ → PontryaginDual Cℚ)
    (hχ : IsSpectralBasepointChoice χ) (τ : ℝ≥0ˣ →ₜ* Cℚ) (hτ : RightInverse τ (ideleClassNorm ℚ))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) (hline : α = 0) (hs2 : 2 < s) (hs3 : s ≤ 3) :
    (LinePolySep a χ → ∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) ∧
    ((∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      LineRelPolySep a χ) :=
  hs3.lt_or_eq.elim (fun h3 ↦ lineMid_between_rat a hα hs ha χ hχ τ hτ hχτ hline hs2 h3)
    (fun h3 ↦ lineThree_between_rat a hα hs ha χ hχ τ hτ hχτ hline h3)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the rows `α = 0`, `2 < s ≤ 3` of #7406, over `ℚ`). At
width zero and `2 < s ≤ 3`, over `ℚ`: if the open statement for every test and every basis implies
triple separation (`LineTripleSep`), then it is equivalent to polynomial separation
(`LinePolySep`).
Reconstruction: The paper does not state this. It is `lineMid_between_rat` (`s < 3`) or
`lineThree_between_rat` (`s = 3`), which place the statement between `LinePolySep` and
`LineRelPolySep`, with `linePolySep_iff_lineRelPolySep_and_lineTripleSep`. -/
theorem blocks_bddAbove_line_mid_iff_linePolySep_rat_of_lineTripleSep (ha : 0 < a)
    (χ : PontryaginDual C₁ℚ → PontryaginDual Cℚ) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* Cℚ) (hτ : RightInverse τ (ideleClassNorm ℚ))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) (hline : α = 0) (hs2 : 2 < s) (hs3 : s ≤ 3)
    (htri : (∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      LineTripleSep a χ) :
    (∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) ↔
      LinePolySep a χ :=
  ⟨fun h ↦ (linePolySep_iff_lineRelPolySep_and_lineTripleSep a χ).2
      ⟨(lineMid_between_rat_le a hα hs ha χ hχ τ hτ hχτ hline hs2 hs3).2 h, htri h⟩,
    (lineMid_between_rat_le a hα hs ha χ hχ τ hτ hχτ hline hs2 hs3).1⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the rows `α = 0`, `2 < s ≤ 3` of #7406, over `ℚ`). At
width zero and `2 < s ≤ 3`, over `ℚ`: the open statement for every test and every basis is
equivalent to polynomial separation (`LinePolySep`) if and only if it implies triple separation
(`LineTripleSep`).
Reconstruction: The paper does not state this. `→` is `lineTripleSep_of_linePolySep`; `←` is
`blocks_bddAbove_line_mid_iff_linePolySep_rat_of_lineTripleSep`. -/
theorem blocks_bddAbove_line_mid_iff_linePolySep_rat_iff (ha : 0 < a)
    (χ : PontryaginDual C₁ℚ → PontryaginDual Cℚ) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* Cℚ) (hτ : RightInverse τ (ideleClassNorm ℚ))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) (hline : α = 0) (hs2 : 2 < s) (hs3 : s ≤ 3) :
    ((∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) ↔
      LinePolySep a χ) ↔
    ((∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      LineTripleSep a χ) :=
  ⟨fun h hst ↦ lineTripleSep_of_linePolySep a χ (h.1 hst),
    blocks_bddAbove_line_mid_iff_linePolySep_rat_of_lineTripleSep a hα hs ha χ hχ τ hτ hχτ hline
      hs2 hs3⟩

end Rat

end RiemannMasullo
