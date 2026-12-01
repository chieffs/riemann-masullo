module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSeparation
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSobolev
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineFourSufficient
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSobSufficient
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineFourMultiple
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing

/-! # The forward direction at width zero and `3 < s ≤ 5`, from a bound on the Hermite defect

Theorem 10.4.3.5(2), p. 472 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove`), at width
`α = 0` and Sobolev order `3 < s ≤ 5` (#7406). There a zero of order `N` keeps the jets of orders
`k < min(N, ⌈(s - 1)/2⌉) = min(N, 2)`. At `s = 4` the forward direction is
`Sec4b_LineFourMultiple`; for `s` not even its exact Hermite identity has no analogue, and the
one step that needs it is taken here as a hypothesis.

* `LineCapHermiteDefect` (B1 of the scope note on #7406, not a statement of the paper): at a pair
  of nearest zeros `γ`, `γ'` of one angular type that both keep two jets, the Hermite defect
  `(m - γ) F₀(m) + i F₁(m)` of the transforms `F₀`, `F₁` of the lifts of the basis vectors of
  the jets `(γ, 0)`, `(γ, 1)` at the midpoint `m` is at least `c |γ' - γ|`, and `|F₀(m)| ≤ 1/c`.
* `lineCap_multiplePair_spacing` (B2): from B1, the open statement for one test bounds `|M'(γ)|`
  by `C |γ' - γ|^θ` at such pairs. The output of the jet `(γ, 0)` is exactly
  `A(φ) u₀ - M(γ) u₀ + i M'(γ) u₁` (`lineCap_output_two`), so its transform at `m` is
  `M'(γ) Δ + O(|γ' - γ|²)`; the row of the jet bounds the output (`lineCap_row`), and its
  transform vanishes with its derivative at `γ`, with a Hölder derivative
  (`stripSpacing_line_holder`).
* `lineSob_belowCap_spacing` (B3): at a simple zero (order below the cap) the block is rank one
  and `stripSpacing_line_core` applies.
* `lineMellinSpacing_of_simple_of_multiplePair`, `lineSob_lineMellinSpacing_of_blocks_bddAbove`
  (B4): the two combine into `LineMellinSpacing` with `θ = (s - 3)/4`, as at `s = 4`.
* `linePolySep_of_blocks_bddAbove_line_sob_of_finite` (B5): with finitely many types per test,
  `LinePolySep`.

The statement over `ℚ` (B6) is in `Sec4b_Isolated`; `Sec4b_LineCapPairsHigh` (`5 < s ≤ 9`) and
`Sec4b_Isolated` are the only files that import this one. The open statement stays open; every
result here that concerns it takes its conclusion as a hypothesis, and B1 is a hypothesis too.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set UniformSpace
open scoped NNReal ENNReal NumberField.AdeleRing TensorProduct Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## The Hermite defect at a pair of nearest zeros that keep all their jets -/

section Defect

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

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
/-- The transform on the line of the lift of the basis vector `x j`, at `t`, against the type of
`j`: `F_j(t) = ∫ S_a x_j · χ_ω e^{(ti) L}`. -/
local notation "transform(" χ ", " x ", " j ", " t ")" =>
  ∫ g, Sₐ(x j) g * (((χ (j).val.1) g : ℂ) * Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))
    ∂μ𝔽

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero and `s > 3`, #7406).
Not a statement of the paper: it is the analytic input B1 of the scope note on #7406 for the
forward direction, a proposition that is only used as a hypothesis. For the basis vectors `x` of
a Markushevich basis realizing the strip jets it says: there are `c > 0` and `η₀ > 0` such that,
whenever a zero `z` at the ordinate `γ` and its nearest zero `z'` of the same angular type, at
`γ'`, both have order at least `⌈(s - 1)/2⌉` and `|γ' - γ| ≤ 2 η₀`, the transforms `F₀`, `F₁` of
the lifts of the basis vectors of the jets `(z, 0)` and `(z, 1)` (normalized by `F₀(γ) = 1`,
`F₁'(γ) = i`) satisfy, at the midpoint `m = (γ + γ')/2`,
`|(m - γ) F₀(m) + i F₁(m)| ≥ c |γ' - γ|` and `|F₀(m)| ≤ 1/c`. In words: the Hermite defect,
which is the coefficient of `M'(γ)` in the transform at `m` of the output of the jet `(z, 0)`,
is not small compared with the gap, and `F₀` stays bounded at `m`. The functionals of the basis
do not enter: the transforms depend only on the lifts of `x`. At `s = 4` the defect is given by
the exact Hermite identity `pair_hermite` of `Sec4b_LineFourMultiple`; for `s` not even no
finite combination of the kernels has compact support, and the defect depends on the other
zeros. The bound is certified by interval arithmetic for `3 < s ≤ 9`. It is proved in Lean for
`3 < s ≤ 5` (`lineCapHermiteDefect_of_three_lt`, in `Sec4b_LineCapDefectAll`), and not for
`5 < s ≤ 9`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is the
conclusion of the frozen statement `lineCap_hermiteDefect_lower` of the scope note on #7406,
for one basis. -/
def LineCapHermiteDefect (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → H(a, hα, hs)) : Prop :=
  ∃ c η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
    ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z.val) →
    ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z'.val) →
    (∀ w : zeros(χ, a, α), w.val.1 = z.val.1 → w ≠ z →
      |z'.val.2.2 - z.val.2.2| ≤ |w.val.2.2 - z.val.2.2|) →
    |z'.val.2.2 - z.val.2.2| ≤ 2 * η₀ →
    ∀ (m₀ m₁ : Fin (jetCount(χ, z))), m₀.val = 0 → m₁.val = 1 →
      c * |z'.val.2.2 - z.val.2.2| ≤
        ‖(((z.val.2.2 + z'.val.2.2) / 2 - z.val.2.2 : ℝ) : ℂ) *
            transform(χ, x, jet(χ, z, m₀), (z.val.2.2 + z'.val.2.2) / 2) +
          Complex.I * transform(χ, x, jet(χ, z, m₁), (z.val.2.2 + z'.val.2.2) / 2)‖ ∧
      ‖transform(χ, x, jet(χ, z, m₀), (z.val.2.2 + z'.val.2.2) / 2)‖ ≤ c⁻¹

end Defect

/-! ## Real-variable steps -/

section Arith

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets kept at width zero, #7406). For `3 < s ≤ 5` a
zero keeps at most `⌈(s - 1)/2⌉ = 2` jets. -/
private theorem lineCap_ceil_eq_two {s : ℝ} (hs3 : 3 < s) (hs5 : s ≤ 5) :
    Nat.ceil ((s - 1) / 2) = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  constructor <;> push_cast <;> linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the final arithmetic of the cap pairs, #7406). If
`X c h ≤ P (h/2)^θ (h/2) + B₂ (h/2)² / c` with `0 < h ≤ 2 η₀`, `c > 0`, `0 ≤ θ ≤ 1` and
`P, B₂ ≥ 0`, then `X ≤ (P + B₂ η₀^{1 - θ} / c) / (2 c) · h^θ`. -/
theorem lineCap_final {X c η₀ h θ P B₂ : ℝ} (hc : 0 < c) (hh : 0 < h) (hh0 : h ≤ 2 * η₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hP : 0 ≤ P) (hB₂ : 0 ≤ B₂)
    (hX : X * (c * h) ≤ P * (h / 2) ^ θ * (h / 2) + B₂ * (h / 2) ^ 2 / c) :
    X ≤ (P + B₂ * η₀ ^ (1 - θ) / c) / (2 * c) * h ^ θ := by
  have hη₀ : 0 < η₀ := by linarith
  have he : 0 < h / 2 := by linarith
  have heθ : 0 ≤ (h / 2) ^ θ := Real.rpow_nonneg he.le θ
  have h1 : X ≤ (P * (h / 2) ^ θ + B₂ * (h / 2) / c) / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ he
    calc X * (2 * c) * (h / 2) = X * (c * h) := by ring
      _ ≤ P * (h / 2) ^ θ * (h / 2) + B₂ * (h / 2) ^ 2 / c := hX
      _ = (P * (h / 2) ^ θ + B₂ * (h / 2) / c) * (h / 2) := by ring
  have h2 : h / 2 ≤ (h / 2) ^ θ * η₀ ^ (1 - θ) := by
    calc h / 2 = (h / 2) ^ θ * (h / 2) ^ (1 - θ) := by
          rw [← Real.rpow_add he, add_sub_cancel, Real.rpow_one]
      _ ≤ (h / 2) ^ θ * η₀ ^ (1 - θ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he.le (by linarith) (by linarith)) heθ
  have h3 : (h / 2) ^ θ ≤ h ^ θ := Real.rpow_le_rpow he.le (by linarith) hθ0
  calc X ≤ (P * (h / 2) ^ θ + B₂ * (h / 2) / c) / (2 * c) := h1
    _ ≤ (P * (h / 2) ^ θ + B₂ * ((h / 2) ^ θ * η₀ ^ (1 - θ)) / c) / (2 * c) := by
        gcongr
    _ = (P + B₂ * η₀ ^ (1 - θ) / c) / (2 * c) * (h / 2) ^ θ := by ring
    _ ≤ _ := by gcongr

end Arith

/-! ## The spacing bound from a bound at simple zeros and at pairs of multiple zeros -/

section Transfer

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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the combination step of the forward direction, #7406).
`lineMellinSpacing_half_of_simple_of_multiplePair` with any exponent `0 < θ ≤ 1` in place of
`1/2`: a spacing bound `|M'(γ)| ≤ C |γ' - γ|^θ` at simple zeros, towards any other zero (`hS`),
and one at pairs of nearest zeros of order at least two (`hD`), give
`LineMellinSpacing a χ φ θ`. At a zero of order at least two whose nearest zero `q` is simple,
the bound at `q` and the Lipschitz bound of `M'` give the bound (for gaps above `1`, the bound
`|M'| ≤ B₁`), since `δ ≤ δ^θ` for `δ ≤ 1`.
Reconstruction: The paper does not state this; it is the transfer of the scope note on #7406
for the forward direction, with "simple" for "order below `⌈(s - 1)/2⌉`", which is the same at
`3 < s ≤ 5`. -/
theorem lineMellinSpacing_of_simple_of_multiplePair (a : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      lorder(χ, a, p) = 1 → 0 < lorder(χ, a, p') →
      ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖ ≤
        C * |p'.2 - p.2| ^ θ)
    (hD : ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      (2 : WithTop ℤ) ≤ lorder(χ, a, p) → (2 : WithTop ℤ) ≤ lorder(χ, a, p') →
      (∀ q : PontryaginDual C₁ × ℝ, q.1 = p.1 → q ≠ p → 0 < lorder(χ, a, q) →
        |p'.2 - p.2| ≤ |q.2 - p.2|) →
      ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖ ≤
        C * |p'.2 - p.2| ^ θ) :
    LineMellinSpacing a χ φ θ := by
  obtain ⟨CS, hCS⟩ := hS
  obtain ⟨CD, hCD⟩ := hD
  obtain ⟨B₁, B₂, hB₁, hB₂, hM⟩ := lineMid_mellin_bounds φ
  have hCS0 : 0 ≤ max CS 0 := le_max_right _ _
  have hCD0 : 0 ≤ max CD 0 := le_max_right _ _
  refine ⟨max CS 0 + max CD 0 + B₂ + B₁, fun p p' hsame hne hp hp' ↦ ?_⟩
  obtain ⟨hMd, hM1, hM2⟩ := hM (χ p.1)
  change ‖deriv (lineMellin (χ p.1) φ) p.2‖ ≤ _
  have hsd : 0 ≤ |p'.2 - p.2| ^ θ := Real.rpow_nonneg (abs_nonneg _) θ
  by_cases h1 : lorder(χ, a, p) = 1
  · have h := hCS p p' hsame hne h1 hp'
    refine h.trans ?_
    calc CS * |p'.2 - p.2| ^ θ ≤ max CS 0 * |p'.2 - p.2| ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsd
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd
  have h2 := lineSep_two_le_order_of_ne_one (lineTwo_order_ne_top _ _) hp h1
  obtain ⟨q, hq1, hqne, hq0, hqd, hqmin⟩ := lineSep_exists_nearestZero a χ p p' hsame hne hp'
  have hsδ : |q.2 - p.2| ^ θ ≤ |p'.2 - p.2| ^ θ :=
    Real.rpow_le_rpow (abs_nonneg _) hqd hθ0.le
  by_cases hq1' : lorder(χ, a, q) = 1
  · -- The nearest zero is simple: the bound at `q`, then the Lipschitz bound of `M'`.
    by_cases hδ1 : |q.2 - p.2| ≤ 1
    · have h := hCS q p hq1.symm (Ne.symm hqne) hq1' hp
      rw [hq1, abs_sub_comm] at h
      change ‖deriv (lineMellin (χ p.1) φ) q.2‖ ≤ _ at h
      have hL := hM2 p.2 q.2
      have hδs : |q.2 - p.2| ≤ |q.2 - p.2| ^ θ :=
        Real.self_le_rpow_of_le_one (abs_nonneg _) hδ1 hθ1
      have hsum : ‖deriv (lineMellin (χ p.1) φ) p.2‖ ≤
          ‖deriv (lineMellin (χ p.1) φ) q.2‖ + B₂ * |q.2 - p.2| := by
        have := norm_le_insert' (deriv (lineMellin (χ p.1) φ) p.2)
          (deriv (lineMellin (χ p.1) φ) q.2)
        rw [abs_sub_comm] at hL
        linarith
      calc ‖deriv (lineMellin (χ p.1) φ) p.2‖
          ≤ CS * |q.2 - p.2| ^ θ + B₂ * |q.2 - p.2| ^ θ := by
            have := mul_le_mul_of_nonneg_left hδs hB₂
            linarith
        _ ≤ (max CS 0 + B₂) * |p'.2 - p.2| ^ θ := by
            rw [← add_mul]
            exact mul_le_mul (by linarith [le_max_left CS 0]) hsδ
              (Real.rpow_nonneg (abs_nonneg _) _) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd
    · push Not at hδ1
      have h1d : 1 ≤ |p'.2 - p.2| ^ θ := Real.one_le_rpow (by linarith) hθ0.le
      calc ‖deriv (lineMellin (χ p.1) φ) p.2‖ ≤ B₁ := hM1 _
        _ ≤ B₁ * |p'.2 - p.2| ^ θ := le_mul_of_one_le_right hB₁ h1d
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd
  · -- Both zeros have order at least two: the bound at the nearest pair.
    have h2q := lineSep_two_le_order_of_ne_one (lineTwo_order_ne_top _ _) hq0 hq1'
    have h := hCD p q hq1 hqne h2 h2q hqmin
    refine h.trans ?_
    calc CD * |q.2 - p.2| ^ θ ≤ max CD 0 * |q.2 - p.2| ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ max CD 0 * |p'.2 - p.2| ^ θ := mul_le_mul_of_nonneg_left hsδ hCD0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd

end Transfer

/-! ## The cores at the literal width zero -/

section Core

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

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

variable (a : ℝ) (hα : (0 : ℝ) ≤ 0) {s : ℝ} (hs : 1 < s)

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev F a hI hs₀
local notation "Hs" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "Aφ(" φ ")" => hardySobolevTestAction (ideleClassTamagawaMeasure F)
  (continuousIdeleClassNorm F) (-0) 0 s hI hs₀ φ
local notation "Gₐ" => geometricProjection (F := F) a hα hs₀
local notation "order(" χ ", " a ", " z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
    (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros(" χ ", " a ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-0) 0 ∧ 0 < order(χ, a, z)}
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
  BddAbove (range fun K : Finset zeros(χ, a) ↦
    traceNorm (∑ z ∈ K, geometricBlock(φ, χ, x, f, z)))
local notation "lineDeriv(" φ ", " χ ", " z ")" =>
  ‖deriv (fun u : ℝ ↦ mellin(φ, χ (z).val.1, (u : ℂ) * Complex.I)) (z).val.2.2‖

local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s
local notation "tr(" v ", " ψ ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ))) ∂μ𝔽
local notation "tr'(" v ", " ψ ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * ((Complex.I * (L g : ℂ)) *
    Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))) ∂μ𝔽

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line, #7406). The phase `e^{itu}` in the
form of the transforms on the line. -/
private theorem lineCap_exp_eq (t u : ℝ) :
    Complex.exp (↑(t * u) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I * (u : ℂ)) := by
  congr 1
  push_cast
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line, #7406). At width zero a retained
jet of order zero is the transform on the line at its ordinate. -/
private theorem lineCap_jet_tr0 (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (l : jets(χ)) {ω : PontryaginDual C₁} {γ : ℝ}
    (hl : l.val.1 = ω ∧ l.val.2.2.1 = γ ∧ l.val.2.2.2 = 0) (v : W(s)) :
    f l ((Θ₀).mkQ v) = tr(v, χ ω, γ) := by
  rw [stripSpacing_functional_apply a hα hI hs₀ χ l (f l) (hb.2 l) v,
    (lineSob_jetIndex_data χ l).1, hl.1, hl.2.1, hl.2.2]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  simp only [lineFour_spectralZeroJet_eq, pow_zero, mul_one, lineCap_exp_eq]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line, #7406). At width zero the
derivative of the transform on the line at the ordinate of a retained jet of order one is `i`
times the jet. -/
private theorem lineCap_jet_tr1 (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (l : jets(χ)) {ω : PontryaginDual C₁} {γ : ℝ}
    (hl : l.val.1 = ω ∧ l.val.2.2.1 = γ ∧ l.val.2.2.2 = 1) (v : W(s)) :
    tr'(v, χ ω, γ) = Complex.I * f l ((Θ₀).mkQ v) := by
  rw [stripSpacing_functional_apply a hα hI hs₀ χ l (f l) (hb.2 l) v,
    (lineSob_jetIndex_data χ l).1, hl.1, hl.2.1, hl.2.2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  simp only [lineFour_spectralZeroJet_eq, pow_one, lineCap_exp_eq]
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the transforms on the line, #7406). The transform at `t`
is the inner product with a vector of `W(s)`, for `s > 1`. -/
private theorem lineCap_riesz_tr {s : ℝ} (hs1 : 1 < s) (ψ : PontryaginDual C𝔽) (t : ℝ) :
    ∃ r : W(s), ∀ v : W(s), ⟪r, v⟫_ℂ = tr(v, ψ, t) := by
  have hw : Integrable (fun τ : ℝ ↦ Real.exp (2 * ((t : ℂ) * Complex.I).re * τ) *
      (intervalSobolevDensity (-0) 0 s τ)⁻¹) := by
    simpa using stripSpacing_line_integrable (s := s) hs1
  obtain ⟨r, -, hr⟩ := stripSpacing_riesz_exp_of_integrable (F := F) ψ hw
  exact ⟨r, fun v ↦ (hr v).2⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the transforms on the line, #7406). Convolution by the
test multiplies the transform on the line by the Mellin transform `M` of the test, and, by the
product rule, its derivative by `M' F + M F'`, for `s > 3`. -/
private theorem lineCap_conv (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽)
    (v : W(s)) (t : ℝ) :
    tr(Aφ(φ) v, ψ, t) = lineMellin ψ φ t * tr(v, ψ, t) ∧
      tr'(Aφ(φ) v, ψ, t) =
        deriv (lineMellin ψ φ) t * tr(v, ψ, t) + lineMellin ψ φ t * tr'(v, ψ, t) := by
  have hconv (t : ℝ) : tr(Aφ(φ) v, ψ, t) = lineMellin ψ φ t * tr(v, ψ, t) := by
    have hw : Integrable (fun τ : ℝ ↦ Real.exp (2 * ((t : ℂ) * Complex.I).re * τ) *
        (intervalSobolevDensity (-0) 0 s τ)⁻¹) := by
      simpa using stripSpacing_line_integrable (s := s) hs
    exact stripSpacing_conv_of_integrable hI hs₀ φ ψ hw v
  refine ⟨hconv t, ?_⟩
  obtain ⟨_, _, _, _, hM⟩ := lineMid_mellin_bounds φ
  have hA := (stripSpacing_line_hasDerivAt hs3 ψ (Aφ(φ) v) t).2
  have hv := (stripSpacing_line_hasDerivAt hs3 ψ v t).2
  have hprod := ((hM ψ).1 t).hasDerivAt.mul hv
  rw [show (fun t : ℝ ↦ tr(Aφ(φ) v, ψ, t)) = fun t ↦ lineMellin ψ φ t * tr(v, ψ, t) from
    funext hconv] at hA
  exact hA.unique hprod

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Hölder control on the line, #7406). If the transform
of `y` and its derivative vanish at `γ`, and `∫ τ² |e^{iδτ} - 1|² / d ≤ K |δ|^{2θ}`, then at `t`
the transform is at most `‖y‖ (c K |t - γ|^{2θ})^{1/2} |t - γ|`
(`stripSpacing_line_deriv_sub_le` and the mean value inequality). -/
private theorem lineCap_holder {s : ℝ} (hs3 : 3 < s) (ψ : PontryaginDual C𝔽) (y : W(s))
    {γ K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hhol : ∀ δ : ℝ, ∫ τ : ℝ, τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
        (intervalSobolevDensity (-0) 0 s τ)⁻¹ ≤ K * |δ| ^ (2 * θ))
    (h0 : tr(y, ψ, γ) = 0) (h1 : tr'(y, ψ, γ) = 0) (t : ℝ) :
    ‖tr(y, ψ, t)‖ ≤
      ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * (K * |t - γ| ^ (2 * θ))) * |t - γ| := by
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hd (u : ℝ) := (stripSpacing_line_hasDerivAt hs3 ψ y u).2
  have hbound : ∀ u ∈ uIcc γ t, ‖tr'(y, ψ, u)‖ ≤
      ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * (K * |t - γ| ^ (2 * θ))) := by
    intro u hu
    have h := stripSpacing_line_deriv_sub_le hs3 ψ y u γ
    rw [h1, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine (hhol (u - γ)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
    rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have h := (convex_uIcc γ t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hd u).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, Real.norm_eq_abs] at h
  exact h

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the convolution matrix at width zero, #7406). At width
zero and `3 < s ≤ 5` the coordinates of `A(φ) v`: at a retained jet `l` of type `ω` at `γ` it is
`M(γ) f_l(v)`, minus `i M'(γ) F_v(γ)` when `l` has order one, where `M` is the Mellin transform
of `φ` against `χ ω` on the line and `F_v` the transform of `v`. -/
private theorem lineCap_coord_conv (hs3 : 3 < s) (hs5 : s ≤ 5) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (v : W(s)) (l : jets(χ)) :
    f l ((Θ₀).mkQ (Aφ(φ) v)) =
      lineMellin (χ l.val.1) φ l.val.2.2.1 * f l ((Θ₀).mkQ v) -
        (if l.val.2.2.2 = 1 then
          Complex.I * deriv (lineMellin (χ l.val.1) φ) l.val.2.2.1 *
            tr(v, χ l.val.1, l.val.2.2.1) else 0) := by
  have hk := (lineSob_jetIndex_data χ l).2
  have hlt : (l.val.2.2.2 : ℝ) < 2 := by linarith
  have hl2 : l.val.2.2.2 < 2 := by exact_mod_cast hlt
  have hc := lineCap_conv hα hs hs3 φ (χ l.val.1) v l.val.2.2.1
  rcases (by omega : l.val.2.2.2 = 0 ∨ l.val.2.2.2 = 1) with h0 | h1
  · rw [lineCap_jet_tr0 a hα hs χ x f hb l ⟨rfl, rfl, h0⟩,
      lineCap_jet_tr0 a hα hs χ x f hb l ⟨rfl, rfl, h0⟩, hc.1, ite_eq_right (by omega)]
    ring
  · have e1 := lineCap_jet_tr1 a hα hs χ x f hb l ⟨rfl, rfl, h1⟩ (Aφ(φ) v)
    have e2 := lineCap_jet_tr1 a hα hs χ x f hb l ⟨rfl, rfl, h1⟩ v
    rw [hc.2] at e1
    rw [ite_eq_left h1]
    linear_combination Complex.I * e1 - (Complex.I * lineMellin (χ l.val.1) φ l.val.2.2.1) * e2 +
      (f l ((Θ₀).mkQ (Aφ(φ) v)) - lineMellin (χ l.val.1) φ l.val.2.2.1 * f l ((Θ₀).mkQ v)) *
        Complex.I_sq

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the rows at width zero, #7406). The squared norm
`c ∫ (1 + τ²)^{-s/2}` of the Riesz vectors of the order-zero jets on the line is positive. -/
private theorem lineCap_kappa_pos {s : ℝ} (hs1 : 1 < s) :
    0 < (lineTwoScalar F : ℝ) * ∫ τ : ℝ, ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
  have hwint : Integrable (fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (s / 2))⁻¹) := by
    simpa only [stripSpacing_line_density] using stripSpacing_line_integrable (s := s) hs1
  have hwpos : 0 < ∫ τ : ℝ, ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
    refine (integral_pos_iff_support_of_nonneg (fun τ ↦ by positivity) hwint).mpr ?_
    have hsupp : Function.support (fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (s / 2))⁻¹) = univ :=
      eq_univ_of_forall fun τ ↦ Function.mem_support.mpr (by positivity)
    rw [hsupp, Real.volume_univ]
    exact ENNReal.zero_lt_top
  exact mul_pos lineTwoScalar_pos hwpos

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the rows at width zero, #7406). The odd moment
`∫ (1 + τ²)^{-s/2} τ` of the Riesz profile vanishes, so the jet of order one of a type does not
see the Riesz vector of the jet of order zero at the same ordinate. -/
private theorem lineCap_odd_moment (s γ : ℝ) :
    ∫ τ : ℝ, (Complex.exp (↑(-γ * τ) * Complex.I) * ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)) *
      Complex.exp (↑(γ * τ) * Complex.I) * (τ : ℂ) ^ 1 = 0 := by
  have hpt (τ : ℝ) : (Complex.exp (↑(-γ * τ) * Complex.I) *
      ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)) * Complex.exp (↑(γ * τ) * Complex.I) * (τ : ℂ) ^ 1 =
      ((((1 + τ ^ 2) ^ (s / 2))⁻¹ * τ : ℝ) : ℂ) := by
    have he : Complex.exp (↑(-γ * τ) * Complex.I) * Complex.exp (↑(γ * τ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show (↑(-γ * τ) * Complex.I + ↑(γ * τ) * Complex.I : ℂ) = 0 by
        push_cast; ring, Complex.exp_zero]
    rw [Complex.ofReal_mul (((1 + τ ^ 2) ^ (s / 2))⁻¹) τ, pow_one]
    linear_combination ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) * (τ : ℂ) * he
  simp_rw [hpt]
  rw [integral_complex_ofReal]
  have hodd := integral_neg_eq_self (fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (s / 2))⁻¹ * τ) volume
  simp only [neg_sq, mul_neg, integral_neg] at hodd
  have h0 : ∫ τ : ℝ, ((1 + τ ^ 2) ^ (s / 2))⁻¹ * τ = 0 := by linarith
  rw [h0, Complex.ofReal_zero]

open Classical in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a jet of order zero, #7406). At width zero
and `3 < s ≤ 5` the coordinates of `A(φ) u₀ - M(γ) u₀`, for the lift `u₀` of the basis vector of
a jet of order zero of type `ω` at `γ`: `-i M'(γ)` at a jet of order one of type `ω` at `γ`, and
zero elsewhere. -/
private theorem lineCap_output_coord (hs3 : 3 < s) (hs5 : s ≤ 5) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (j₀ : jets(χ)) {ω : PontryaginDual C₁} {γ : ℝ}
    (h₀ : j₀.val.1 = ω ∧ j₀.val.2.2.1 = γ ∧ j₀.val.2.2.2 = 0) (l : jets(χ)) :
    f l ((Θ₀).mkQ (Aφ(φ) (Sₐ(x j₀)))) - lineMellin (χ ω) φ γ * f l ((Θ₀).mkQ (Sₐ(x j₀))) =
      if l.val.1 = ω ∧ l.val.2.2.1 = γ ∧ l.val.2.2.2 = 1 then
        -(Complex.I * deriv (lineMellin (χ ω) φ) γ) else 0 := by
  obtain ⟨rfl, rfl, h0⟩ := h₀
  have hsec : (Θ₀).mkQ (Sₐ(x j₀)) = x j₀ :=
    ((Θ₀).quotientEquivOrthogonal_symm_eq_mk _
      ((Θ₀).quotientEquivOrthogonal (x j₀)).property).symm.trans
      ((Θ₀).quotientEquivOrthogonal.symm_apply_apply (x j₀))
  rw [lineCap_coord_conv a hα hs hs3 hs5 φ χ x f hb, hsec]
  let l0 : jets(χ) :=
    ⟨(l.val.1, l.val.2.1, l.val.2.2.1, 0), lt_of_le_of_lt (Nat.zero_le _) l.property⟩
  have htr : tr(Sₐ(x j₀), χ l.val.1, l.val.2.2.1) = f l0 (x j₀) := by
    rw [← lineCap_jet_tr0 a hα hs χ x f hb l0 (ω := l.val.1) (γ := l.val.2.2.1) ⟨rfl, rfl, rfl⟩,
      hsec]
  by_cases hl : l = j₀
  · subst hl
    rw [hb.1.1, ite_eq_right (by omega), ite_eq_right (fun h ↦ by have := h.2.2; omega)]
    ring
  · rw [hb.1.2.1 _ _ (Ne.symm hl)]
    by_cases h1 : l.val.2.2.2 = 1
    · rw [ite_eq_left h1, htr]
      by_cases hc : l.val.1 = j₀.val.1 ∧ l.val.2.2.1 = j₀.val.2.2.1
      · have hl0 : l0 = j₀ := Subtype.ext (Prod.ext hc.1 (Prod.ext
          ((lineSob_jetIndex_data χ l).1.trans (lineSob_jetIndex_data χ j₀).1.symm)
          (Prod.ext hc.2 h0.symm)))
        rw [hl0, hb.1.1, ite_eq_left ⟨hc.1, hc.2, h1⟩, hc.1, hc.2]
        ring
      · have hl0 : l0 ≠ j₀ := by
          intro h
          have e1 : l0.val.1 = j₀.val.1 := congrArg (fun i : jets(χ) ↦ i.val.1) h
          have e2 : l0.val.2.2.1 = j₀.val.2.2.1 := congrArg (fun i : jets(χ) ↦ i.val.2.2.1) h
          exact hc ⟨e1, e2⟩
        rw [hb.1.2.1 _ _ (Ne.symm hl0), ite_eq_right (fun h ↦ hc ⟨h.1, h.2.1⟩)]
        ring
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.2.2)]
      ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a jet of order zero, #7406). A vector of the
orthogonal complement of the theta subspace whose coordinates all vanish is zero. -/
theorem lineCap_eq_zero_of_coords (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f)) {D : W(s)}
    (hD : D ∈ (Θ₀)ᗮ) (hc : ∀ l : jets(χ), f l ((Θ₀).mkQ D) = 0) : D = 0 := by
  have hq : (Θ₀).mkQ D = 0 :=
    lineMid_eq_of_coords x f hb.1 (fun l ↦ by rw [hc l, map_zero])
  have hmem : D ∈ Θ₀ := (Submodule.Quotient.mk_eq_zero _).mp hq
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmem hD)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a jet of order zero, #7406). At width zero
and `3 < s ≤ 5`, if a zero of type `ω` at `γ` keeps the jets `j₀`, `j₁` of orders zero and one,
the output of `j₀` is exactly `G(A(φ) u₀) = A(φ) u₀ - M(γ) u₀ + i M'(γ) u₁`, where `u₀`, `u₁` are
the lifts of the basis vectors of `j₀`, `j₁`. -/
private theorem lineCap_output_two (hs3 : 3 < s) (hs5 : s ≤ 5) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (j₀ j₁ : jets(χ)) {ω : PontryaginDual C₁} {γ : ℝ}
    (h₀ : j₀.val.1 = ω ∧ j₀.val.2.2.1 = γ ∧ j₀.val.2.2.2 = 0)
    (h₁ : j₁.val.1 = ω ∧ j₁.val.2.2.1 = γ ∧ j₁.val.2.2.2 = 1) :
    Gₐ (Aφ(φ) (Sₐ(x j₀))) = Aφ(φ) (Sₐ(x j₀)) - lineMellin (χ ω) φ γ • Sₐ(x j₀) +
      (Complex.I * deriv (lineMellin (χ ω) φ) γ) • Sₐ(x j₁) := by
  set D : W(s) := Aφ(φ) (Sₐ(x j₀)) - lineMellin (χ ω) φ γ • Sₐ(x j₀) +
      (Complex.I * deriv (lineMellin (χ ω) φ) γ) • Sₐ(x j₁) - Gₐ (Aφ(φ) (Sₐ(x j₀))) with hD
  have hperp : D ∈ (Θ₀)ᗮ := by
    have e : D = (Aφ(φ) (Sₐ(x j₀)) - Gₐ (Aφ(φ) (Sₐ(x j₀)))) - lineMellin (χ ω) φ γ • Sₐ(x j₀) +
        (Complex.I * deriv (lineMellin (χ ω) φ) γ) • Sₐ(x j₁) := by
      rw [hD]; abel
    rw [e]
    exact (Θ₀)ᗮ.add_mem ((Θ₀)ᗮ.sub_mem ((Θ₀).sub_starProjection_mem_orthogonal _)
      ((Θ₀)ᗮ.smul_mem _ ((Θ₀).quotientEquivOrthogonal (x j₀)).property))
      ((Θ₀)ᗮ.smul_mem _ ((Θ₀).quotientEquivOrthogonal (x j₁)).property)
  have hzero : D = 0 := by
    refine lineCap_eq_zero_of_coords a hα hs χ x f hb hperp fun l ↦ ?_
    have hG : (Θ₀).mkQ (Gₐ (Aφ(φ) (Sₐ(x j₀)))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((Θ₀).starProjection_apply_mem _)
    have hsec : (Θ₀).mkQ (Sₐ(x j₁)) = x j₁ :=
      ((Θ₀).quotientEquivOrthogonal_symm_eq_mk _
        ((Θ₀).quotientEquivOrthogonal (x j₁)).property).symm.trans
        ((Θ₀).quotientEquivOrthogonal.symm_apply_apply (x j₁))
    rw [hD]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hG, sub_zero, hsec]
    rw [lineCap_output_coord a hα hs hs3 hs5 φ χ x f hb j₀ h₀ l]
    by_cases hl : l = j₁
    · subst hl
      rw [ite_eq_left h₁, hb.1.1]
      ring
    · rw [hb.1.2.1 _ _ (Ne.symm hl), ite_eq_right]
      · ring
      · rintro ⟨e1, e2, e3⟩
        refine hl (Subtype.ext (Prod.ext (e1.trans h₁.1.symm) (Prod.ext
          ((lineSob_jetIndex_data χ l).1.trans (lineSob_jetIndex_data χ j₁).1.symm)
          (Prod.ext (e2.trans h₁.2.1.symm) (e3.trans h₁.2.2.symm)))))
  exact (sub_eq_zero.mp hzero).symm

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a jet of order zero, #7406). At width zero
and `3 < s ≤ 5`, if a zero of type `ω` at `γ` keeps only its jet `j₀` of order zero, its output
is `G(A(φ) u₀) = A(φ) u₀ - M(γ) u₀`. -/
private theorem lineCap_output_one (hs3 : 3 < s) (hs5 : s ≤ 5) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (j₀ : jets(χ)) {ω : PontryaginDual C₁} {γ : ℝ}
    (h₀ : j₀.val.1 = ω ∧ j₀.val.2.2.1 = γ ∧ j₀.val.2.2.2 = 0)
    (hone : ∀ l : jets(χ), l.val.1 = ω → l.val.2.2.1 = γ → l.val.2.2.2 ≠ 1) :
    Gₐ (Aφ(φ) (Sₐ(x j₀))) = Aφ(φ) (Sₐ(x j₀)) - lineMellin (χ ω) φ γ • Sₐ(x j₀) := by
  set D : W(s) := Aφ(φ) (Sₐ(x j₀)) - lineMellin (χ ω) φ γ • Sₐ(x j₀) -
      Gₐ (Aφ(φ) (Sₐ(x j₀))) with hD
  have hperp : D ∈ (Θ₀)ᗮ := by
    have e : D = (Aφ(φ) (Sₐ(x j₀)) - Gₐ (Aφ(φ) (Sₐ(x j₀)))) -
        lineMellin (χ ω) φ γ • Sₐ(x j₀) := by
      rw [hD]; abel
    rw [e]
    exact (Θ₀)ᗮ.sub_mem ((Θ₀).sub_starProjection_mem_orthogonal _)
      ((Θ₀)ᗮ.smul_mem _ ((Θ₀).quotientEquivOrthogonal (x j₀)).property)
  have hzero : D = 0 := by
    refine lineCap_eq_zero_of_coords a hα hs χ x f hb hperp fun l ↦ ?_
    have hG : (Θ₀).mkQ (Gₐ (Aφ(φ) (Sₐ(x j₀)))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((Θ₀).starProjection_apply_mem _)
    rw [hD]
    simp only [map_sub, map_smul, smul_eq_mul, hG, sub_zero]
    rw [lineCap_output_coord a hα hs hs3 hs5 φ χ x f hb j₀ h₀ l,
      ite_eq_right (fun h ↦ hone l h.1 h.2.1 h.2.2)]
  exact (sub_eq_zero.mp hzero).symm

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the rows at width zero, #7406). At width zero and
`3 < s ≤ 5`, if the block of a zero `z` has trace norm at most `B`, the output of its jet of
order zero has norm at most `B (c ∫ (1 + τ²)^{-s/2})^{-1/2}`: the block applied to the Riesz
vector of that jet is the output times `‖ρ‖²`, since the jet of order one does not see it
(`lineCap_odd_moment`). -/
private theorem lineCap_row (hs5 : s ≤ 5) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (z : zeros(χ, a)) (m₀ : Fin (jetCount(χ, z))) (hm₀ : m₀.val = 0) {B : ℝ}
    (hT : traceNorm (geometricBlock(φ, χ, x, f, z)) ≤ B) :
    ‖Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀))))‖ *
      Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ : ℝ, ((1 + τ ^ 2) ^ (s / 2))⁻¹) ≤ B := by
  have hzb : z.val.2.1 = 0 := by
    have h := mem_Icc.mp z.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  set ρ := lineSobRiesz hs (χ z.val.1) z.val.2.2 with hρdef
  have hρρ : ⟪ρ, ρ⟫_ℂ = (((lineTwoScalar F : ℝ) * ∫ τ : ℝ, ((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) := by
    rw [hρdef, lineSobRiesz_inner_self]
    simp only [sub_self, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [integral_complex_ofReal]
    push_cast
    ring
  have hρn : ‖ρ‖ ^ 2 = (lineTwoScalar F : ℝ) * ∫ τ : ℝ, ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ρ
    rw [hρρ] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact h.symm
  have hcoord (m : Fin (jetCount(χ, z))) : ((f jet(χ, z, m)).comp (Θ₀).mkQL) ρ =
      ∫ g, ρ g * spectralZeroJet (χ z.val.1) 0 z.val.2.2 m.val g ∂μ𝔽 := by
    refine (stripSpacing_functional_apply a hα hI hs₀ χ jet(χ, z, m) (f jet(χ, z, m))
      (hb.2 _) ρ).trans ?_
    show ∫ g, ρ g * spectralZeroJet (χ z.val.1) z.val.2.1 z.val.2.2 m.val g ∂μ𝔽 = _
    generalize m.val = k
    rw [hzb]
  refine traceNorm_rankOneSum_row_le _ _ hT ρ m₀ (fun m hm ↦ ?_) (lineCap_kappa_pos (F := F) hs) ?_
    hρn
  · have hk := (lineSob_jetIndex_data χ jet(χ, z, m)).2
    have hm1 : m.val = 1 := by
      have hlt : (m.val : ℝ) < 2 := by
        have : 2 * (m.val : ℝ) + 1 < s := hk
        linarith
      have hlt' : m.val < 2 := by exact_mod_cast hlt
      have hne : m.val ≠ 0 := fun h ↦ hm (Fin.ext (h.trans hm₀.symm))
      omega
    rw [hcoord, hm1, lineFour_jet_pairing (χ z.val.1) z.val.2.2 1 ρ
      (fun τ ↦ Complex.exp (↑(-z.val.2.2 * τ) * Complex.I) *
        ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)) (by fun_prop)
      (lineSobRiesz_ae_profile hs (χ z.val.1) z.val.2.2), lineCap_odd_moment, mul_zero]
  · rw [hcoord, hm₀, ← lineSobRiesz_inner hs (χ z.val.1) z.val.2.2 ρ, ← hρdef, hρρ]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The analytic step at a pair. Let
`y = A(φ) u₀ - M(γ) u₀ + i M'(γ) u₁` have transform vanishing with its derivative at `γ`, with the
Hölder bound `K |δ|^{2θ}`, and let `M'` be `B₂`-Lipschitz. Then, with `F₀`, `F₁` the transforms of
`u₀`, `u₁` at the midpoint `m` of `γ` and `γ'`, `η = |γ' - γ|/2` and the Hermite defect
`Δ = (m - γ) F₀ + i F₁`: if `c |γ' - γ| ≤ |Δ|` and `|F₀| ≤ 1/c`, then
`|M'(γ)| c |γ' - γ| ≤ ‖y‖ (c_F K)^{1/2} η^θ η + B₂ η² / c`. The transform of `y` at `m` is
`M'(γ) Δ + (M(m) - M(γ) - (m - γ) M'(γ)) F₀`. -/
private theorem lineCap_pair_analytic (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽)
    (ψ : PontryaginDual C𝔽) (u₀ u₁ y : W(s)) {γ γ' K θ B₂ c : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hhol : ∀ δ : ℝ, ∫ τ : ℝ, τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
        (intervalSobolevDensity (-0) 0 s τ)⁻¹ ≤ K * |δ| ^ (2 * θ))
    (hM2 : ∀ a b, ‖deriv (lineMellin ψ φ) a - deriv (lineMellin ψ φ) b‖ ≤ B₂ * |a - b|)
    (hy : y = Aφ(φ) u₀ - lineMellin ψ φ γ • u₀ +
      (Complex.I * deriv (lineMellin ψ φ) γ) • u₁)
    (hY0 : tr(y, ψ, γ) = 0) (hY1 : tr'(y, ψ, γ) = 0)
    (hD1 : c * |γ' - γ| ≤ ‖(((γ + γ') / 2 - γ : ℝ) : ℂ) * tr(u₀, ψ, (γ + γ') / 2) +
      Complex.I * tr(u₁, ψ, (γ + γ') / 2)‖)
    (hD2 : ‖tr(u₀, ψ, (γ + γ') / 2)‖ ≤ c⁻¹) :
    ‖deriv (lineMellin ψ φ) γ‖ * (c * |γ' - γ|) ≤
      ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K) * (|γ' - γ| / 2) ^ θ * (|γ' - γ| / 2) +
        B₂ * (|γ' - γ| / 2) ^ 2 / c := by
  obtain ⟨_, _, _, _, hM⟩ := lineMid_mellin_bounds φ
  have hMd := (hM ψ).1
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = (γ' - γ) / 2 := ⟨_, rfl⟩
  have hmid : (γ + γ') / 2 = γ + d := by rw [hddef]; ring
  have hmid' : (γ + γ') / 2 - γ = d := by rw [hmid]; ring
  have hdabs : |d| = |γ' - γ| / 2 := by rw [hddef, abs_div, abs_two]
  have hHol := lineCap_holder hs3 ψ y hK hθ hhol hY0 hY1 ((γ + γ') / 2)
  rw [hmid', hdabs] at hHol
  have hpow : (|γ' - γ| / 2) ^ (2 * θ) = ((|γ' - γ| / 2) ^ θ) ^ 2 := by
    rw [← Real.rpow_natCast ((|γ' - γ| / 2) ^ θ) 2, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  have hsq : Real.sqrt ((lineTwoScalar F : ℝ) * (K * (|γ' - γ| / 2) ^ (2 * θ))) =
      Real.sqrt ((lineTwoScalar F : ℝ) * K) * (|γ' - γ| / 2) ^ θ := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), hpow, Real.sqrt_sq (by positivity)]
  rw [hsq] at hHol
  obtain ⟨r, hr⟩ := lineCap_riesz_tr hs ψ ((γ + γ') / 2)
  have hconv := (lineCap_conv hα hs hs3 φ ψ u₀ ((γ + γ') / 2)).1
  have hYm : tr(y, ψ, (γ + γ') / 2) =
      (lineMellin ψ φ ((γ + γ') / 2) - lineMellin ψ φ γ) * tr(u₀, ψ, (γ + γ') / 2) +
        (Complex.I * deriv (lineMellin ψ φ) γ) * tr(u₁, ψ, (γ + γ') / 2) := by
    rw [← hr, hy, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hr, hr,
      hr, hconv]
    ring
  have hT2 := lineMid_taylor hMd hM2 γ d
  rw [← hmid] at hT2
  have hd2 : d ^ 2 = (|γ' - γ| / 2) ^ 2 := by rw [← hdabs, sq_abs]
  rw [hd2] at hT2
  rw [hmid'] at hD1
  have hB2 : 0 ≤ B₂ * (|γ' - γ| / 2) ^ 2 := (norm_nonneg _).trans hT2
  calc ‖deriv (lineMellin ψ φ) γ‖ * (c * |γ' - γ|)
      ≤ ‖deriv (lineMellin ψ φ) γ‖ *
          ‖(d : ℂ) * tr(u₀, ψ, (γ + γ') / 2) + Complex.I * tr(u₁, ψ, (γ + γ') / 2)‖ :=
        mul_le_mul_of_nonneg_left hD1 (norm_nonneg _)
    _ = ‖tr(y, ψ, (γ + γ') / 2) - (lineMellin ψ φ ((γ + γ') / 2) - lineMellin ψ φ γ -
          (d : ℂ) * deriv (lineMellin ψ φ) γ) * tr(u₀, ψ, (γ + γ') / 2)‖ := by
        rw [← norm_mul, hYm]
        congr 1
        ring
    _ ≤ ‖tr(y, ψ, (γ + γ') / 2)‖ + ‖lineMellin ψ φ ((γ + γ') / 2) - lineMellin ψ φ γ -
          (d : ℂ) * deriv (lineMellin ψ φ) γ‖ * ‖tr(u₀, ψ, (γ + γ') / 2)‖ := by
        rw [← norm_mul]
        exact norm_sub_le _ _
    _ ≤ ‖y‖ * (Real.sqrt ((lineTwoScalar F : ℝ) * K) * (|γ' - γ| / 2) ^ θ) * (|γ' - γ| / 2) +
          B₂ * (|γ' - γ| / 2) ^ 2 * c⁻¹ :=
        add_le_add hHol (mul_le_mul hT2 hD2 (norm_nonneg _) hB2)
    _ = _ := by ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The core of
`lineCap_multiplePair_spacing`, at the literal width zero, with the exponent `(s - 3)/4`. -/
private theorem lineCap_pair_core (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (hs3 : 3 < s) (hs5 : s ≤ 5) (hdef : LineCapHermiteDefect a hα hs χ x)
    (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ C : ℝ, ∀ z z' : zeros(χ, a), z'.val.1 = z.val.1 → z' ≠ z →
      (2 : WithTop ℤ) ≤ order(χ, a, z.val) → (2 : WithTop ℤ) ≤ order(χ, a, z'.val) →
      (∀ w : zeros(χ, a), w.val.1 = z.val.1 → w ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ |w.val.2.2 - z.val.2.2|) →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ ((s - 3) / 4) := by
  obtain ⟨c, η₀, hc, hη₀, hdef⟩ := hdef
  obtain ⟨B₀, hB₀⟩ := hbdd
  obtain ⟨B₁, B₂, hB₁, hB₂, hM⟩ := lineMid_mellin_bounds φ
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (s - 3) / 4 := ⟨_, rfl⟩
  rw [← hθdef]
  have hθ0 : 0 < θ := by rw [hθdef]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθdef]; linarith
  obtain ⟨K, hK, hhol⟩ := stripSpacing_line_holder (s := s) hθ0.le hθ1 (by rw [hθdef]; linarith)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (lineTwoScalar F : ℝ) * ∫ τ : ℝ, ((1 + τ ^ 2) ^ (s / 2))⁻¹ :=
    ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact lineCap_kappa_pos (F := F) hs
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max B₀ 0 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact le_max_right _ _
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = B / Real.sqrt κ * Real.sqrt ((lineTwoScalar F : ℝ) * K) :=
    ⟨_, rfl⟩
  have hP : 0 ≤ P := by rw [hPdef]; positivity
  refine ⟨(P + B₂ * η₀ ^ (1 - θ) / c) / (2 * c) + B₁ / (2 * η₀) ^ θ, ?_⟩
  intro z z' hsame hne h2 h2' hnear
  have hT : traceNorm (geometricBlock(φ, χ, x, f, z)) ≤ B := by
    have h := hB₀ ⟨{z}, rfl⟩
    simp only [Finset.sum_singleton] at h
    rw [hBdef]
    exact h.trans (le_max_left _ _)
  clear hB₀
  have hzb (w : zeros(χ, a)) : w.val.2.1 = 0 := by
    have h := mem_Icc.mp w.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hγne : z'.val.2.2 ≠ z.val.2.2 := fun h ↦
    hne (Subtype.ext (Prod.ext hsame (Prod.ext ((hzb z').trans (hzb z).symm) h)))
  obtain ⟨hMd, hM1, hM2⟩ := hM (χ z.val.1)
  show ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤ _
  have hh : 0 < |z'.val.2.2 - z.val.2.2| := abs_pos.mpr (sub_ne_zero.mpr hγne)
  have hC1 : 0 ≤ (P + B₂ * η₀ ^ (1 - θ) / c) / (2 * c) := by positivity
  have hC2 : 0 ≤ B₁ / (2 * η₀) ^ θ := by positivity
  have hhθ : 0 ≤ |z'.val.2.2 - z.val.2.2| ^ θ := Real.rpow_nonneg hh.le θ
  by_cases hfar : 2 * η₀ < |z'.val.2.2 - z.val.2.2|
  · have hfar' : B₁ ≤ B₁ / (2 * η₀) ^ θ * |z'.val.2.2 - z.val.2.2| ^ θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfar.le hθ0.le) hB₁
    calc ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤ B₁ := hM1 _
      _ ≤ B₁ / (2 * η₀) ^ θ * |z'.val.2.2 - z.val.2.2| ^ θ := hfar'
      _ ≤ _ := by rw [add_mul]; linarith [mul_nonneg hC1 hhθ]
  push Not at hfar
  -- The jets of orders zero and one at `z`.
  have hcount : 1 < jetCount(χ, z) := by
    rw [spectralStripMultiplicity_boundary le_rfl (Or.inr (hzb z))]
    refine (lt_spectralBoundaryMultiplicity _ _ _).mpr ⟨?_, by push_cast; linarith⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (lineTwo_order_ne_top (χ z.val.1)
      (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I))
    rw [← hn] at h2 ⊢
    rw [WithTop.untop₀_coe]
    have : (2 : ℤ) ≤ n := WithTop.coe_le_coe.mp h2
    omega
  obtain ⟨m₀, hm₀⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 1 := ⟨⟨1, hcount⟩, rfl⟩
  have hy := lineCap_output_two a hα hs hs3 hs5 φ χ x f hb jet(χ, z, m₀) jet(χ, z, m₁)
    (ω := z.val.1) (γ := z.val.2.2) ⟨rfl, rfl, hm₀⟩ ⟨rfl, rfl, hm₁⟩
  have hrow := lineCap_row a hα hs hs5 φ χ x f hb z m₀ hm₀ hT
  rw [← hκdef] at hrow
  -- The transform of the output vanishes with its derivative at `γ`.
  have hq : (Θ₀).mkQ (Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀))))) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((Θ₀).starProjection_apply_mem _)
  have hY0 : tr(Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀)))), χ z.val.1, z.val.2.2) = 0 := by
    rw [← lineCap_jet_tr0 a hα hs χ x f hb jet(χ, z, m₀) (ω := z.val.1) (γ := z.val.2.2)
      ⟨rfl, rfl, hm₀⟩, hq, map_zero]
  have hY1 : tr'(Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀)))), χ z.val.1, z.val.2.2) = 0 := by
    rw [lineCap_jet_tr1 a hα hs χ x f hb jet(χ, z, m₁) (ω := z.val.1) (γ := z.val.2.2)
      ⟨rfl, rfl, hm₁⟩, hq, map_zero, mul_zero]
  -- The Hermite defect (B1).
  have hcap (w : zeros(χ, a)) (hw : (2 : WithTop ℤ) ≤ order(χ, a, w.val)) :
      ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, w.val) := by
    rw [lineCap_ceil_eq_two hs3 hs5, Nat.cast_ofNat]
    exact hw
  obtain ⟨hD1, hD2⟩ := hdef z z' hsame hne (hcap z h2) (hcap z' h2') hnear hfar m₀ m₁ hm₀ hm₁
  have hkey := lineCap_pair_analytic hα hs hs3 φ (χ z.val.1) (Sₐ(x jet(χ, z, m₀)))
    (Sₐ(x jet(χ, z, m₁))) (Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀))))) hK hθ0.le hhol hM2 hy hY0 hY1
    hD1 hD2
  have hy_le : ‖Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀))))‖ ≤ B / Real.sqrt κ := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hκ)]
    exact hrow
  have hkey' : ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ * (c * |z'.val.2.2 - z.val.2.2|) ≤
      P * (|z'.val.2.2 - z.val.2.2| / 2) ^ θ * (|z'.val.2.2 - z.val.2.2| / 2) +
        B₂ * (|z'.val.2.2 - z.val.2.2| / 2) ^ 2 / c := by
    refine hkey.trans ?_
    have e : ‖Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀))))‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K) *
        (|z'.val.2.2 - z.val.2.2| / 2) ^ θ * (|z'.val.2.2 - z.val.2.2| / 2) ≤
        P * (|z'.val.2.2 - z.val.2.2| / 2) ^ θ * (|z'.val.2.2 - z.val.2.2| / 2) := by
      rw [hPdef]
      gcongr
    linarith
  have hfin := lineCap_final hc hh hfar hθ0.le hθ1 hP hB₂ hkey'
  calc ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖
      ≤ (P + B₂ * η₀ ^ (1 - θ) / c) / (2 * c) * |z'.val.2.2 - z.val.2.2| ^ θ := hfin
    _ ≤ _ := by rw [add_mul]; linarith [mul_nonneg hC2 hhθ]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (below the cap, #7406). The core of
`lineSob_belowCap_spacing`, at the literal width zero, with the exponent `(s - 3)/4`: at a simple
zero the block is rank one and `stripSpacing_line_core` applies. -/
private theorem lineCap_simple_core (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (hs3 : 3 < s) (hs5 : s ≤ 5) (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ C : ℝ, ∀ z z' : zeros(χ, a), z'.val.1 = z.val.1 → z' ≠ z → order(χ, a, z.val) = 1 →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ ((s - 3) / 4) := by
  obtain ⟨B₀, hB₀⟩ := hbdd
  have hθ0 : 0 ≤ (s - 3) / 4 := by linarith
  obtain ⟨K, hK, hhol⟩ := stripSpacing_line_holder (s := s) hθ0 (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := stripSpacing_line_core a hα hI hs₀ rfl hs3 φ χ x f hb (max B₀ 0) K
    ((s - 3) / 4) hK hθ0 hhol
  refine ⟨C, fun z z' hsame hne h1 ↦ ?_⟩
  have hT : traceNorm (geometricBlock(φ, χ, x, f, z)) ≤ max B₀ 0 := by
    have h := hB₀ ⟨{z}, rfl⟩
    simp only [Finset.sum_singleton] at h
    exact h.trans (le_max_left _ _)
  have hzb (w : zeros(χ, a)) : w.val.2.1 = 0 := by
    have h := mem_Icc.mp w.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hcount : jetCount(χ, z) = 1 := by
    have hN : (order(χ, a, z.val)).untop₀.toNat = 1 := by rw [h1]; rfl
    rw [spectralStripMultiplicity_boundary le_rfl (Or.inr (hzb z)), spectralBoundaryMultiplicity,
      hN, lineCap_ceil_eq_two hs3 hs5]
    rfl
  obtain ⟨m₀, hm₀⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨m₀', hm₀'⟩ : ∃ m : Fin (jetCount(χ, z')), m.val = 0 :=
    ⟨⟨0, stripSpacing_zero_lt_multiplicity_boundary (χ z'.val.1) le_rfl (Or.inr (hzb z')) hs
      z'.property.2⟩, rfl⟩
  have hone : ∀ l : jets(χ), l.val.1 = z.val.1 → l.val.2.2.1 = z.val.2.2 → l.val.2.2.2 ≠ 1 := by
    intro l hl1 hl2 hl3
    let w : zeros(χ, a) :=
      ⟨(l.val.1, l.val.2.1, l.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα l⟩
    have hwz : w = z := Subtype.ext (Prod.ext hl1 (Prod.ext
      ((lineSob_jetIndex_data χ l).1.trans (hzb z).symm) hl2))
    have hl : l.val.2.2.2 < jetCount(χ, w) := l.property
    rw [hwz, hcount] at hl
    omega
  have hout := lineCap_output_one a hα hs hs3 hs5 φ χ x f hb jet(χ, z, m₀) ⟨rfl, rfl, hm₀⟩ hone
  have hsum : geometricBlock(φ, χ, x, f, z) =
      (⟨((f jet(χ, z, m₀)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀))))),
        smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _) := by
    refine Finset.sum_eq_single m₀ (fun m _ hm ↦ absurd (Fin.ext ?_) hm) (by simp)
    have := m.isLt
    omega
  rw [hsum, traceNorm_smulRight, hout] at hT
  have hne' : z'.val.2.2 ≠ z.val.2.2 := fun h ↦
    hne (Subtype.ext (Prod.ext hsame (Prod.ext ((hzb z').trans (hzb z).symm) h)))
  exact hC jet(χ, z, m₀) jet(χ, z', m₀') hsame hm₀ hm₀' hne' hT

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The spacing
bound of `lineSob_lineMellinSpacing_of_blocks_bddAbove` at the literal width zero and
`3 < s ≤ 5`, with the exponent `(s - 3)/4`. -/
private theorem lineCap_lineMellinSpacing_core (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (hs3 : 3 < s) (hs5 : s ≤ 5) (hdef : LineCapHermiteDefect a hα hs χ x)
    (hbdd : blocksBdd(φ, χ, x, f)) :
    LineMellinSpacing a χ φ ((s - 3) / 4) := by
  have hmem (q : PontryaginDual C₁ × ℝ) (hq : 0 < lorder(χ, a, q)) :
      (0 : ℝ) ∈ Icc (-0) 0 ∧ 0 < order(χ, a, ((q.1, 0, q.2) : _ × ℝ × ℝ)) :=
    ⟨by simp, by simpa using hq⟩
  refine lineMellinSpacing_of_simple_of_multiplePair a χ φ (by linarith) (by linarith) ?_ ?_
  · obtain ⟨C, hC⟩ := lineCap_simple_core a hα hs φ χ x f hb hs3 hs5 hbdd
    refine ⟨C, fun p p' hsame hne h1 hp' ↦ ?_⟩
    have hp : 0 < lorder(χ, a, p) := by rw [h1]; exact zero_lt_one
    let z : zeros(χ, a) := ⟨(p.1, 0, p.2), hmem p hp⟩
    let z' : zeros(χ, a) := ⟨(p'.1, 0, p'.2), hmem p' hp'⟩
    exact hC z z' hsame (fun h ↦ hne (Prod.ext hsame (congrArg (fun w ↦ w.val.2.2) h)))
      (by simpa [z] using h1)
  · obtain ⟨C, hC⟩ := lineCap_pair_core a hα hs φ χ x f hb hs3 hs5 hdef hbdd
    refine ⟨C, fun p p' hsame hne h2 h2' hnear ↦ ?_⟩
    have hp : 0 < lorder(χ, a, p) := lt_of_lt_of_le (by norm_num) h2
    have hp' : 0 < lorder(χ, a, p') := lt_of_lt_of_le (by norm_num) h2'
    let z : zeros(χ, a) := ⟨(p.1, 0, p.2), hmem p hp⟩
    let z' : zeros(χ, a) := ⟨(p'.1, 0, p'.2), hmem p' hp'⟩
    refine hC z z' hsame (fun h ↦ hne (Prod.ext hsame (congrArg (fun w ↦ w.val.2.2) h)))
      (by simpa [z] using h2) (by simpa [z'] using h2') ?_
    intro w hw hwz
    have hw0 : w.val.2.1 = 0 := by
      have h := mem_Icc.mp w.property.1
      exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
    refine hnear (w.val.1, w.val.2.2) hw (fun h ↦ hwz (Subtype.ext ?_)) ?_
    · have h1 : w.val.1 = p.1 := congrArg Prod.fst h
      have h2 : w.val.2.2 = p.2 := congrArg Prod.snd h
      exact Prod.ext h1 (Prod.ext hw0 h2)
    · have := w.property.2
      rw [hw0] at this
      simpa using this

end Core

/-! ## The forward direction at width zero and `3 < s ≤ 5` -/

section Blocks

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
local notation "lineDeriv(" φ ", " χ ", " z ")" =>
  ‖deriv (fun u : ℝ ↦ mellin(φ, χ (z).val.1, (u : ℂ) * Complex.I)) (z).val.2.2‖

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). B2 of the
scope note on #7406 at `3 < s ≤ 5`, from B1: at width zero, the open statement
`spectralStripGeometricKernel_blocks_bddAbove` for one test `φ` and one Markushevich basis
(its conclusion `hbdd`), together with the lower bound `LineCapHermiteDefect` for the Hermite
defect of the basis, bounds the derivative of the Mellin transform `M` of the test on the line at
a zero `z` of order at least `⌈(s - 1)/2⌉ = 2` whose nearest zero `z'` of the same angular type
also has order at least two: `|M'(γ)| ≤ C |γ' - γ|^θ` (here with `θ = (s - 3)/4`).
Deviation: The frozen statement is for every `s > 3`, without the hypothesis `hdef`; this is its
case `s ≤ 5`, with B1 (`LineCapHermiteDefect`) as a hypothesis. The hypothesis `hbdd` is the
conclusion of the open statement, which stays open. The basepoint choice `hχ` is not used.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). Let `u₀`, `u₁`
be the lifts of the basis vectors of the jets `(z, 0)`, `(z, 1)` and `y = G(A(φ) u₀)` the output.
Exactly `y = A(φ) u₀ - M(γ) u₀ + i M'(γ) u₁`: both sides differ by a vector orthogonal to the
theta subspace whose jets vanish (the jets of order at most one are the transform and `-i` times
its derivative, and convolution multiplies the transform by `M`). So at the midpoint `m` the
transform of `y` is `M'(γ) Δ + r F₀(m)`, with `Δ` the Hermite defect and `|r| ≤ B₂ η²`. The row
of `(z, 0)` bounds `‖y‖` (the Riesz vector of that jet is not seen by the jet `(z, 1)`), the
transform of `y` vanishes to first order at `γ` with a derivative Hölder of order `θ`
(`stripSpacing_line_holder`), and B1 bounds `|Δ|` below and `|F₀(m)|` above. -/
theorem lineCap_multiplePair_spacing (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs3 : 3 < s) (hs5 : s ≤ 5)
    (hdef : LineCapHermiteDefect a hα hs χ x) (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ θ C : ℝ, 0 < θ ∧ ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z.val) →
      ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z'.val) →
      (∀ w : zeros(χ, a, α), w.val.1 = z.val.1 → w ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ |w.val.2.2 - z.val.2.2|) →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ θ := by
  have _hχ : IsSpectralBasepointChoice χ := hχ
  subst hline
  obtain ⟨C, hC⟩ := lineCap_pair_core a hα hs φ χ x f hb hs3 hs5 hdef hbdd
  refine ⟨(s - 3) / 4, C, by linarith, fun z z' hsame hne h2 h2' hnear ↦ ?_⟩
  rw [lineCap_ceil_eq_two hs3 hs5, Nat.cast_ofNat] at h2 h2'
  exact hC z z' hsame hne h2 h2' hnear

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). B3 of the
scope note on #7406 at `3 < s ≤ 5`: at width zero, the open statement for one test `φ` and one
Markushevich basis bounds the derivative of the Mellin transform `M` of the test on the line at
a zero `z` of order below `⌈(s - 1)/2⌉ = 2`, that is a simple zero, towards every other zero `z'`
of the same angular type: `|M'(γ)| ≤ C |γ' - γ|^θ` (here with `θ = (s - 3)/4`).
Deviation: The frozen statement is for every `s > 3`; this is its case `s ≤ 5`. The hypothesis
`hbdd` is the conclusion of the open statement, which stays open. The basepoint choice `hχ` is
not used.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The block of a
simple zero is rank one with output `A(φ) u - M(γ) u`, and `stripSpacing_line_core` (#7893)
applies, with the Hölder bound `stripSpacing_line_holder`. -/
theorem lineSob_belowCap_spacing (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs3 : 3 < s) (hs5 : s ≤ 5)
    (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ θ C : ℝ, 0 < θ ∧ ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      order(χ, a, z.val) < ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ θ := by
  have _hχ : IsSpectralBasepointChoice χ := hχ
  subst hline
  obtain ⟨C, hC⟩ := lineCap_simple_core a hα hs φ χ x f hb hs3 hs5 hbdd
  refine ⟨(s - 3) / 4, C, by linarith, fun z z' hsame hne hlt ↦ hC z z' hsame hne ?_⟩
  rw [lineCap_ceil_eq_two hs3 hs5, Nat.cast_ofNat] at hlt
  have h0 := z.property.2
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (lineTwo_order_ne_top
    (χ z.val.1) (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I))
  rw [← hn] at h0 hlt ⊢
  have h0' : (0 : ℤ) < n := WithTop.coe_lt_coe.mp h0
  have hlt' : n < (2 : ℤ) := WithTop.coe_lt_coe.mp hlt
  have : n = 1 := by omega
  rw [this]
  rfl

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). B4 of the
scope note on #7406 at `3 < s ≤ 5`, from B1: there is an exponent `θ > 0`, depending on `s`
only (here `θ = (s - 3)/4`), such that at width zero the open statement for one test `φ` and one
Markushevich basis, with the lower bound `LineCapHermiteDefect` for the Hermite defect of the
basis, gives the spacing bound `LineMellinSpacing a χ φ θ`: `|M'(γ)| ≤ C |γ' - γ|^θ` for every
pair of distinct zeros of one angular type on the line.
Deviation: The frozen statement is for every `s > 3`, without the hypothesis on the Hermite
defect; this is its case `s ≤ 5`, with B1 (`LineCapHermiteDefect`) as a hypothesis. The
hypothesis on the blocks is the conclusion of the open statement, which stays open.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). At `s ≤ 5` a
zero below the cap is simple: `lineSob_belowCap_spacing` at simple zeros,
`lineCap_multiplePair_spacing` at pairs of nearest zeros of order at least two, and
`lineMellinSpacing_of_simple_of_multiplePair` combines them. -/
theorem lineSob_lineMellinSpacing_of_blocks_bddAbove (hs3 : 3 < s) (hs5 : s ≤ 5) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (φ : BruhatCompactSupport C𝔽)
      (χ : PontryaginDual C₁ → PontryaginDual C𝔽), IsSpectralBasepointChoice χ →
      ∀ (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs)),
        Bases(χ, x, f) → α = 0 → LineCapHermiteDefect a hα hs χ x →
          blocksBdd(φ, χ, x, f) → LineMellinSpacing a χ φ θ := by
  refine ⟨(s - 3) / 4, by linarith, fun φ χ _ x f hb hline hdef hbdd ↦ ?_⟩
  subst hline
  exact lineCap_lineMellinSpacing_core a hα hs φ χ x f hb hs3 hs5 hdef hbdd

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). B5 of the
scope note on #7406 at `3 < s ≤ 5`, from B1: at width zero, if the open statement holds for
every test with one Markushevich basis whose Hermite defect satisfies `LineCapHermiteDefect`,
and every test sees only finitely many angular types, then the zeros on the line `Re = a` are
polynomially separated: `LinePolySep a χ`.
Deviation: The frozen statement is for every `s > 3`, without the hypothesis `hdef`; this is its
case `s ≤ 5`, with B1 as a hypothesis. The hypothesis `hbdd` is the conclusion of the open
statement for every test, which stays open.
Reconstruction: The paper gives no estimate for the geometric component (p. 472).
`lineSob_lineMellinSpacing_of_blocks_bddAbove` for every test, and
`linePolySep_test_of_forall_spacing` (the converse half of
`linePolySep_iff_forall_lineMellinSpacing_of_finite`, which needs no norm section). -/
theorem linePolySep_of_blocks_bddAbove_line_sob_of_finite
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs3 : 3 < s) (hs5 : s ≤ 5)
    (hdef : LineCapHermiteDefect a hα hs χ x)
    (hfin : ∀ φ : BruhatCompactSupport C𝔽,
      {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ, χ ω, w) ≠ 0}.Finite)
    (hbdd : ∀ φ : BruhatCompactSupport C𝔽, blocksBdd(φ, χ, x, f)) :
    LinePolySep a χ := by
  obtain ⟨θ, hθ, hsp⟩ := lineSob_lineMellinSpacing_of_blocks_bddAbove (F := F) a hα hs hs3 hs5
  intro φ₀
  obtain ⟨c, hc, N, hN⟩ := linePolySep_test_of_forall_spacing a χ hθ (fun _ _ ↦ True)
    (fun φ ↦ (hsp φ χ hχ x f hb hline hdef (hbdd φ)).imp
      fun _ hC p p' h1 h2 h3 h4 _ ↦ hC p p' h1 h2 h3 h4) φ₀ (hfin φ₀)
  exact ⟨c, hc, N, fun p p' h1 h2 h3 h4 h5 ↦ hN p p' h1 h2 h3 h4 trivial h5⟩

end Blocks

end RiemannMasullo
