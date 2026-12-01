module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSeparation
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapPairs
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSobolev
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineFourSufficient
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSobSufficient
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineFourMultiple
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing

/-! # The forward direction at width zero and `5 < s ≤ 9`, from two bounds on the cap lifts

Theorem 10.4.3.5(2), p. 472 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove`), at width
`α = 0` and Sobolev order `5 < s ≤ 9` (#7406). There a zero of order `N` keeps the jets of orders
`k < min(N, c_s)`, with `c_s = ⌈(s - 1)/2⌉ ∈ {3, 4}`. `Sec4b_LineCapPairs` is the case
`3 < s ≤ 5` (`c_s = 2`); this file follows it, with the jets of every order.

* `LineCapHigherJetBound` (not a statement of the paper): at a pair of nearest zeros `γ`, `γ'` of
  one angular type that both keep `c_s` jets, the transforms `F̃_k = (-i)^k F_k` of the lifts of
  the basis vectors of the jets `(γ, k)`, `2 ≤ k < c_s`, are at most `C |γ' - γ|^k` at the
  midpoint. It is the second hypothesis of the cap pairs, beside `LineCapHermiteDefect` (B1).
* The jet calculus of order `k` on the line: the moments `tr_k(v, t) = ∫ v χ_ω (iL)^k e^{itL}`
  are the derivatives of the transform for `2k + 1 < s` (`lineCapHigh_trk_hasDerivAt`), they are
  Hölder (`lineCapHigh_trk_holder`, `lineCapHigh_moment_holder`), convolution acts on them by the
  Leibniz rule (`lineCapHigh_trk_conv`), and a retained jet of order `k` is `(-i)^k tr_k`
  (`lineCapHigh_jet_trk`).
* `lineCapHigh_output`: the output of the jet `(z, p)` is exactly
  `A(φ) u_p - ∑_{m ≥ p} C(m, p) (-i)^{m-p} M^{(m-p)}(γ) u_m`; `lineCapHigh_midpoint` is its
  transform at the midpoint for `p = 0`.
* `lineCap_multiplePair_spacing_high` (B2): from B1 and `LineCapHigherJetBound`, the open
  statement for one test bounds `|M'(γ)|` by `C |γ' - γ|` at pairs of nearest zeros that both
  keep `c_s` jets.
* `lineSob_belowCap_spacing_high` (B3): at a zero of order `n < c_s`, simple zeros by
  `stripSpacing_line_core`, `n ∈ {2, 3}` by Rolle with multiplicity at the top retained jet
  (`lineCapHigh_belowCap_step`).
* `lineMellinSpacing_of_belowCap_of_capPair`, `lineSob_lineMellinSpacing_of_blocks_bddAbove_high`
  (B4): they combine into `LineMellinSpacing` with `θ = (s + 1 - 2 c_s)/4`.
* `linePolySep_of_blocks_bddAbove_line_sob_of_finite_high` (B5): with finitely many types per
  test, `LinePolySep`.

The statement over `ℚ` (B6) is in `Sec4b_Isolated`, the only file that imports this one. The
open statement stays open; every result here that concerns it takes its conclusion as a
hypothesis, and B1 and `LineCapHigherJetBound` are hypotheses too.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set UniformSpace
open scoped NNReal ENNReal NumberField.AdeleRing TensorProduct Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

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
local notation "transform(" χ ", " x ", " j ", " t ")" =>
  ∫ g, Sₐ(x j) g * (((χ (j).val.1) g : ℂ) * Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))
    ∂μ𝔽

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero and `s > 5`, #7406).
Not a statement of the paper: it is the second analytic input of the cap pairs at `5 < s ≤ 9`,
beside `LineCapHermiteDefect` (B1), a proposition that is only used as a hypothesis. For the
basis vectors `x` of a Markushevich basis realizing the strip jets it says: there are `C` and
`η₀ > 0` such that, whenever a zero `z` at the ordinate `γ` and its nearest zero `z'` of the same
angular type, at `γ'`, both have order at least `c_s = ⌈(s - 1)/2⌉` and `|γ' - γ| ≤ 2 η₀`, then for
every jet `(z, k)` of order `2 ≤ k` the transform `F_k` of the lift of its basis vector satisfies,
at the midpoint `m = (γ + γ')/2`, `|(-i)^k F_k(m)| ≤ C |γ' - γ|^k`. The normalisation is the one
`spectralZeroJet` gives (multiplication by `L^k`, without `1/k!`): `F̃_k = (-i)^k F_k` has
`F̃_k^{(j)}(γ) = δ_{jk}` for `j < c_s` and vanishes with its first `c_s - 1` derivatives at the
other zeros of the type; it is the transform of the vector of least norm with these jets, and
near `γ` it behaves like `(t - γ)^k/k!`. The bound says that at the midpoint it has, up to a
constant, the size `|γ' - γ|^k` of that polynomial model. Since `|(-i)^k| = 1` it is the same bound
for `F_k`. In the output of the jet `(z, 0)`, whose transform at `m` is
`M'(γ) Δ + ∑_{2 ≤ k < c_s} M^{(k)}(γ) ((m - γ)^k/k! F₀(m) - F̃_k(m)) + O(|γ' - γ|^{c_s}) F₀(m)`
(`Δ` the Hermite defect of `LineCapHermiteDefect`), it makes the terms `k ≥ 2` of order
`|γ' - γ|²`. At `3 < s ≤ 5` (`c_s = 2`) it is vacuous. The functionals of the basis do not enter.
It is not proved in Lean.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is the
hypothesis that the cap pairs at `5 < s ≤ 9` need besides B1 in the scope note on #7406 (§3.1,
the terms `k ≥ 2` of the midpoint expansion), for one basis. -/
def LineCapHigherJetBound (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → H(a, hα, hs)) : Prop :=
  ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
    ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z.val) →
    ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z'.val) →
    (∀ w : zeros(χ, a, α), w.val.1 = z.val.1 → w ≠ z →
      |z'.val.2.2 - z.val.2.2| ≤ |w.val.2.2 - z.val.2.2|) →
    |z'.val.2.2 - z.val.2.2| ≤ 2 * η₀ →
    ∀ m : Fin (jetCount(χ, z)), 2 ≤ m.val →
      ‖(-Complex.I) ^ m.val * transform(χ, x, jet(χ, z, m), (z.val.2.2 + z'.val.2.2) / 2)‖ ≤
        C * |z'.val.2.2 - z.val.2.2| ^ m.val

end Defect

section Arith

/-- Paper: Theorem 10.4.3.5(2), p. 472 (Rolle with multiplicity, #7406).
If `h₀` has derivatives `h₁, …, h_n` on `ℝ`, all of `h₀, …, h_{n-1}` vanish at an endpoint `p` of
`[a, b]`, and `h₀` vanishes at both endpoints, then `h_n` vanishes at a point of `(a, b)`
(`exists_hasDerivAt_eq_zero` `n` times, on shrinking intervals that keep the endpoint `p`). -/
private theorem lineCapHigh_rolle_real {n : ℕ} (hn : 1 ≤ n) :
    ∀ {h : ℕ → ℝ → ℝ}, (∀ j < n, ∀ x, HasDerivAt (h j) (h (j + 1) x) x) →
    ∀ {a b p : ℝ}, a < b → (p = a ∨ p = b) → (∀ j < n, h j p = 0) → h 0 a = 0 → h 0 b = 0 →
    ∃ ξ ∈ Ioo a b, h n ξ = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro h hh a b p hab _ _ ha hb
    have hc : ContinuousOn (h 0) (Icc a b) := fun x _ ↦
      (hh 0 one_pos x).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hab hc (ha.trans hb.symm)
      fun x _ ↦ hh 0 one_pos x
    exact ⟨ξ, hξ, hξ0⟩
  | succ n hn ih =>
    intro h hh a b p hab hp h0 ha hb
    have hc : ContinuousOn (h 0) (Icc a b) := fun x _ ↦
      (hh 0 (by omega) x).continuousAt.continuousWithinAt
    obtain ⟨ξ₁, hξ₁, hξ₁0⟩ := exists_hasDerivAt_eq_zero hab hc (ha.trans hb.symm)
      fun x _ ↦ hh 0 (by omega) x
    have hh' : ∀ j < n, ∀ x, HasDerivAt (h (j + 1)) (h (j + 1 + 1) x) x :=
      fun j hj x ↦ hh (j + 1) (by omega) x
    have h0' : ∀ j < n, h (j + 1) p = 0 := fun j hj ↦ h0 (j + 1) (by omega)
    have hp1 : h 1 p = 0 := h0 1 (by omega)
    rcases hp with rfl | rfl
    · obtain ⟨ξ, hξ, hξ0⟩ := ih (h := fun j ↦ h (j + 1)) hh' hξ₁.1 (Or.inl rfl) h0' hp1 hξ₁0
      exact ⟨ξ, ⟨hξ.1, hξ.2.trans hξ₁.2⟩, hξ0⟩
    · obtain ⟨ξ, hξ, hξ0⟩ := ih (h := fun j ↦ h (j + 1)) hh' hξ₁.2 (Or.inr rfl) h0' hξ₁0 hp1
      exact ⟨ξ, ⟨hξ₁.1.trans hξ.1, hξ.2⟩, hξ0⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (Rolle with multiplicity, #7406). Let `H₀` be complex
with derivatives `H₁, …, H_n`, `H₀, …, H_{n-1}` vanishing at `γ`, `H₀` vanishing at `γ' ≠ γ`, and
`|H_n(x) - H_n(y)| ≤ A |x - y|^β`. Then `|H_n(γ)| ≤ 2 A |γ' - γ|^β`: `lineCapHigh_rolle_real` on the
real and imaginary parts (`stripSpacing_rolle` is the case `n = 1`). -/
private theorem lineCapHigh_rolle {n : ℕ} (hn : 1 ≤ n) {H : ℕ → ℝ → ℂ}
    (hH : ∀ j < n, ∀ x, HasDerivAt (H j) (H (j + 1) x) x) {γ γ' A β : ℝ} (hne : γ' ≠ γ)
    (h0 : ∀ j < n, H j γ = 0) (h1 : H 0 γ' = 0) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hhol : ∀ x y, ‖H n x - H n y‖ ≤ A * |x - y| ^ β) :
    ‖H n γ‖ ≤ 2 * A * |γ' - γ| ^ β := by
  have hre : ∀ j < n, ∀ x, HasDerivAt (fun x ↦ (H j x).re) (H (j + 1) x).re x :=
    fun j hj x ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hH j hj x)
  have him : ∀ j < n, ∀ x, HasDerivAt (fun x ↦ (H j x).im) (H (j + 1) x).im x :=
    fun j hj x ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hH j hj x)
  have hzero (ξ : ℝ) (hξ : ξ ∈ Ioo (min γ γ') (max γ γ')) : |γ - ξ| ^ β ≤ |γ' - γ| ^ β := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hβ
    rcases le_total γ γ' with h | h
    · rw [min_eq_left h, max_eq_right h] at hξ
      rw [abs_of_nonpos (by linarith [hξ.1]), abs_of_nonneg (by linarith)]
      linarith [hξ.2]
    · rw [min_eq_right h, max_eq_left h] at hξ
      rw [abs_of_nonneg (by linarith [hξ.2]), abs_of_nonpos (by linarith)]
      linarith [hξ.1]
  have hlt : min γ γ' < max γ γ' := min_lt_max.mpr hne.symm
  have hp : γ = min γ γ' ∨ γ = max γ γ' := by
    rcases le_total γ γ' with h | h
    · exact Or.inl (min_eq_left h).symm
    · exact Or.inr (max_eq_left h).symm
  have hends (f : ℝ → ℝ) (hf0 : f γ = 0) (hf1 : f γ' = 0) :
      f (min γ γ') = 0 ∧ f (max γ γ') = 0 := by
    rcases le_total γ γ' with h | h
    · rw [min_eq_left h, max_eq_right h]; exact ⟨hf0, hf1⟩
    · rw [min_eq_right h, max_eq_left h]; exact ⟨hf1, hf0⟩
  obtain ⟨ha₁, hb₁⟩ := hends (fun x ↦ (H 0 x).re) (by simp [h0 0 hn]) (by simp [h1])
  obtain ⟨ha₂, hb₂⟩ := hends (fun x ↦ (H 0 x).im) (by simp [h0 0 hn]) (by simp [h1])
  obtain ⟨ξ₁, hξ₁, h₁⟩ := lineCapHigh_rolle_real hn (h := fun j x ↦ (H j x).re) hre hlt hp
    (fun j hj ↦ by simp [h0 j hj]) ha₁ hb₁
  obtain ⟨ξ₂, hξ₂, h₂⟩ := lineCapHigh_rolle_real hn (h := fun j x ↦ (H j x).im) him hlt hp
    (fun j hj ↦ by simp [h0 j hj]) ha₂ hb₂
  have hr : |(H n γ).re| ≤ A * |γ' - γ| ^ β := by
    have h := (Complex.abs_re_le_norm (H n γ - H n ξ₁)).trans (hhol γ ξ₁)
    rw [Complex.sub_re, show (H n ξ₁).re = 0 from h₁, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hzero ξ₁ hξ₁) hA)
  have hi : |(H n γ).im| ≤ A * |γ' - γ| ^ β := by
    have h := (Complex.abs_im_le_norm (H n γ - H n ξ₂)).trans (hhol γ ξ₂)
    rw [Complex.sub_im, show (H n ξ₂).im = 0 from h₂, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hzero ξ₂ hξ₂) hA)
  calc ‖H n γ‖ ≤ |(H n γ).re| + |(H n γ).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ A * |γ' - γ| ^ β + A * |γ' - γ| ^ β := add_le_add hr hi
    _ = 2 * A * |γ' - γ| ^ β := by ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (Taylor at a zero of high order, #7406). If `H₀` has
derivatives `H₁, …, H_c`, all of `H₀, …, H_c` vanish at `γ` and `|H_c(t) - H_c(γ)| ≤ A |t - γ|^β`,
then `|H₀(t)| ≤ A |t - γ|^β |t - γ|^c` (the mean value inequality `c` times). -/
private theorem lineCapHigh_taylor (c : ℕ) :
    ∀ {H : ℕ → ℝ → ℂ}, (∀ j < c, ∀ x, HasDerivAt (H j) (H (j + 1) x) x) →
    ∀ {γ A β : ℝ}, 0 ≤ A → 0 ≤ β → (∀ j ≤ c, H j γ = 0) →
    (∀ x, ‖H c x - H c γ‖ ≤ A * |x - γ| ^ β) → ∀ t, ‖H 0 t‖ ≤ A * |t - γ| ^ β * |t - γ| ^ c := by
  induction c with
  | zero =>
    intro H _ γ A β _ _ h0 hhol t
    have h := hhol t
    rw [h0 0 le_rfl, sub_zero] at h
    simpa using h
  | succ c ih =>
    intro H hH γ A β hA hβ h0 hhol t
    have h1 := ih (H := fun j ↦ H (j + 1)) (fun j hj x ↦ hH (j + 1) (by omega) x) hA hβ
      (fun j hj ↦ h0 (j + 1) (by omega)) hhol
    have hbound : ∀ u ∈ uIcc γ t, ‖H (0 + 1) u‖ ≤ A * |t - γ| ^ β * |t - γ| ^ c := by
      intro u hu
      have hu' : |u - γ| ≤ |t - γ| := by
        rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      refine (h1 u).trans ?_
      gcongr
    have h := (convex_uIcc γ t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hH 0 (by omega) u).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
    rw [h0 0 (by omega), sub_zero, Real.norm_eq_abs] at h
    calc ‖H 0 t‖ ≤ A * |t - γ| ^ β * |t - γ| ^ c * |t - γ| := h
      _ = _ := by ring

end Arith

section Arith2

local notation "d(" α ", " s ")" => intervalSobolevDensity (-α) α s

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the weight, #7406). At width
zero `τ^{2k} / (1 + τ²)^{s/2}` is integrable for `2k + 1 < s`. -/
private theorem lineCapHigh_moment_integrable {s : ℝ} (k : ℕ) (hk : 2 * (k : ℝ) + 1 < s) :
    Integrable (fun τ : ℝ ↦ τ ^ (2 * k) * (d(0, s) τ)⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := s - 2 * k)
    (by simp; linarith)
  refine h.mono' ((measurable_id.pow_const _).mul
    (stripSpacing_density_measurable 0 s).inv).aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
  have hp : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have hq : (0 : ℝ) ≤ ((1 + τ ^ 2) ^ (s / 2))⁻¹ := inv_nonneg.mpr (by positivity)
  have h2k : (0 : ℝ) ≤ τ ^ (2 * k) := by rw [pow_mul]; positivity
  rw [stripSpacing_line_density, Real.norm_of_nonneg (mul_nonneg h2k hq),
    Real.norm_eq_abs, sq_abs, show -(s - 2 * (k : ℝ)) / 2 = (k : ℝ) + -(s / 2) by ring,
    Real.rpow_add hp, Real.rpow_neg hp.le, Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_right ?_ hq
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg τ) (by linarith) k

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Hölder control of the moments, #7406). For
`n ≥ 1`, `0 ≤ β ≤ 1` and `2n + 2β + 1 < s` there is `K` with
`∫ τ^{2n} |e^{iδτ} - 1|² / (1 + τ²)^{s/2} ≤ K |δ|^{2β}` for every `δ`: since
`τ^{2n} (1 + τ²)^{-s/2} ≤ τ² (1 + τ²)^{-(s - 2n + 2)/2}`, this is `stripSpacing_line_holder` at the
order `s - 2(n - 1)`. -/
private theorem lineCapHigh_moment_holder {s β : ℝ} (n : ℕ) (hn : 1 ≤ n) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hβs : 2 * (n : ℝ) + 2 * β + 1 < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, ∫ τ : ℝ, τ ^ (2 * n) *
        ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 * (d(0, s) τ)⁻¹ ≤
      K * |δ| ^ (2 * β) := by
  obtain ⟨K, hK, hhol⟩ := stripSpacing_line_holder (s := s - 2 * (n - 1 : ℕ)) hβ0 hβ1
    (by push_cast [Nat.cast_sub hn]; linarith)
  refine ⟨K, hK, fun δ ↦ (integral_mono_of_nonneg (ae_of_all _ fun τ ↦ ?_) ?_
    (ae_of_all _ fun τ ↦ ?_)).trans (hhol δ)⟩
  · have h2k : (0 : ℝ) ≤ τ ^ (2 * n) := by rw [pow_mul]; positivity
    exact mul_nonneg (mul_nonneg h2k (sq_nonneg _))
      (inv_nonneg.mpr (by rw [stripSpacing_line_density]; positivity))
  · refine ((stripSpacing_line_integrable_sq (s := s - 2 * (n - 1 : ℕ))
      (by push_cast [Nat.cast_sub hn]; linarith)).const_mul 4).mono' ?_ (ae_of_all _ fun τ ↦ ?_)
    · exact ((measurable_id.pow_const 2).mul ((by fun_prop : Measurable fun τ : ℝ ↦
        Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1).norm.pow_const 2) |>.mul
        (stripSpacing_density_measurable 0 _).inv).aestronglyMeasurable
    · have hq : (0 : ℝ) ≤ (d(0, s - 2 * (n - 1 : ℕ)) τ)⁻¹ :=
        inv_nonneg.mpr (by rw [stripSpacing_line_density]; positivity)
      have h2 := (stripSpacing_norm_exp_line_sub_one δ τ).1
      have h4 : ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1)]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hq)]
      calc τ ^ 2 * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
            (d(0, s - 2 * (n - 1 : ℕ)) τ)⁻¹ ≤ τ ^ 2 * 4 * (d(0, s - 2 * (n - 1 : ℕ)) τ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (sq_nonneg τ)) hq
        _ = 4 * (τ ^ 2 * (d(0, s - 2 * (n - 1 : ℕ)) τ)⁻¹) := by ring
  · have hp : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    rw [stripSpacing_line_density, stripSpacing_line_density]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [add_tsub_cancel_right]
    have hE : 0 ≤ ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 := sq_nonneg _
    have hsplit : ((1 + τ ^ 2) ^ ((s - 2 * (m : ℝ)) / 2))⁻¹ =
        (1 + τ ^ 2) ^ m * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
      rw [← Real.rpow_natCast (1 + τ ^ 2) m, ← Real.rpow_neg hp.le, ← Real.rpow_neg hp.le,
        ← Real.rpow_add hp]
      congr 1
      ring
    rw [hsplit]
    have hτ : τ ^ (2 * (m + 1)) ≤ τ ^ 2 * (1 + τ ^ 2) ^ m := by
      rw [mul_add, mul_one, pow_add, pow_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg τ) (by linarith) m)
        (sq_nonneg τ)
    have hq : (0 : ℝ) ≤ ((1 + τ ^ 2) ^ (s / 2))⁻¹ := inv_nonneg.mpr (by positivity)
    calc τ ^ (2 * (m + 1)) * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
          ((1 + τ ^ 2) ^ (s / 2))⁻¹
        ≤ τ ^ 2 * (1 + τ ^ 2) ^ m * ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
          ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by gcongr
      _ = _ := by ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets kept at width zero, #7406). For `5 < s ≤ 9`
a zero keeps at most `c_s = ⌈(s - 1)/2⌉ ∈ {3, 4}` jets, and `2 c_s - 1 < s ≤ 2 c_s + 1`. -/
private theorem lineCapHigh_ceil {s : ℝ} (hs5 : 5 < s) (hs9 : s ≤ 9) :
    (Nat.ceil ((s - 1) / 2) = 3 ∨ Nat.ceil ((s - 1) / 2) = 4) ∧
      2 * (Nat.ceil ((s - 1) / 2) : ℝ) - 1 < s ∧ s ≤ 2 * (Nat.ceil ((s - 1) / 2) : ℝ) + 1 := by
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (s - 1) / 2 by linarith)
  have h2 := Nat.le_ceil ((s - 1) / 2)
  refine ⟨?_, by linarith, by linarith⟩
  have h3 : (2 : ℝ) < Nat.ceil ((s - 1) / 2) := by linarith
  have h4 : (Nat.ceil ((s - 1) / 2) : ℝ) < 5 := by linarith
  have h3' : 2 < Nat.ceil ((s - 1) / 2) := by exact_mod_cast h3
  have h4' : Nat.ceil ((s - 1) / 2) < 5 := by exact_mod_cast h4
  omega

end Arith2

section RowLe

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the rows of the geometric blocks, #7406).
`traceNorm_rankOneSum_row_le` with any test vector: if the block `∑ₘ Λₘ(·) wₘ` has trace norm at
most `B` and `ρ` is seen by `Λ_{m₀}` only, with value `λ ≠ 0`, then `‖w_{m₀}‖ |λ| ≤ B ‖ρ‖` (apply
it to `(λ/‖ρ‖²) ρ`). -/
private theorem lineCapHigh_row_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (Λ : Fin n → StrongDual ℂ H) (w : Fin n → H) {B : ℝ}
    (hT : traceNorm (∑ m, (⟨(Λ m).smulRight (w m), smulRight_mem_nuclearEndomorphisms _ _⟩ :
      nuclearEndomorphisms H)) ≤ B) (ρ : H) (m₀ : Fin n) (h0 : ∀ m, m ≠ m₀ → Λ m ρ = 0)
    {lam : ℝ} (hlam : lam ≠ 0) (hΛ : Λ m₀ ρ = (lam : ℂ)) :
    ‖w m₀‖ * |lam| ≤ B * ‖ρ‖ := by
  have hρ : ρ ≠ 0 := fun h ↦ hlam (by rw [h, map_zero] at hΛ; exact_mod_cast hΛ.symm)
  have hν : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hκ : 0 < lam ^ 2 / ‖ρ‖ ^ 2 := div_pos (pow_pos (abs_pos.mpr hlam) 2 |>.trans_eq
    (sq_abs lam)) (pow_pos hν 2)
  have h := traceNorm_rankOneSum_row_le Λ w hT (((lam / ‖ρ‖ ^ 2 : ℝ) : ℂ) • ρ) m₀
    (fun m hm ↦ by rw [map_smul, h0 m hm, smul_zero]) hκ
    (by rw [map_smul, hΛ, smul_eq_mul, ← Complex.ofReal_mul]; congr 1; ring)
    (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp)
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq_eq_abs, Real.sqrt_sq hν.le, mul_div_assoc',
    div_le_iff₀ hν] at h
  exact h

end RowLe

section Weights

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the weight, #7406). The integral
of an odd function on `ℝ` vanishes, whether it converges or not. -/
private theorem lineCapHigh_integral_odd {g : ℝ → ℝ} (hg : ∀ τ, g (-τ) = -g τ) :
    ∫ τ, g τ = 0 := by
  have h := integral_neg_eq_self g volume
  simp only [hg, integral_neg] at h
  linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the weight, #7406). The weight
`(1 + τ²)^{-s/2}` is continuous. -/
private theorem lineCapHigh_weight_continuous (s : ℝ) (hs : 0 ≤ s) :
    Continuous (fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (s / 2))⁻¹) :=
  ((continuous_const.add (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by linarith)).inv₀
    fun τ ↦ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + τ ^ 2) _).ne'

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the weight, #7406). For
`2j + 3 < s`, `∫ (a₀ + b₁ τ + a₂ τ²) τ^{2j} w = a₀ ∫ τ^{2j} w + a₂ ∫ τ^{2j+2} w`, with
`w = (1 + τ²)^{-s/2}`: the odd part does not contribute. -/
private theorem lineCapHigh_poly_even {s : ℝ} (a₀ b₁ a₂ : ℝ) (j : ℕ)
    (hj : 2 * (j : ℝ) + 3 < s) :
    ∫ τ : ℝ, (a₀ + b₁ * τ + a₂ * τ ^ 2) * τ ^ (2 * j) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ =
      a₀ * (∫ τ : ℝ, τ ^ (2 * j) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) +
        a₂ * ∫ τ : ℝ, τ ^ (2 * (j + 1)) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
  have h0 := lineCapHigh_moment_integrable (s := s) j (by linarith)
  have h2 := lineCapHigh_moment_integrable (s := s) (j + 1) (by push_cast; linarith)
  simp only [stripSpacing_line_density] at h0 h2
  have h1 : Integrable (fun τ : ℝ ↦ τ ^ (2 * j + 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) := by
    refine (h0.add h2).mono' (by fun_prop) (ae_of_all _ fun τ ↦ ?_)
    have hq : (0 : ℝ) ≤ ((1 + τ ^ 2) ^ (s / 2))⁻¹ := inv_nonneg.mpr (by positivity)
    rw [norm_mul, Real.norm_of_nonneg hq, norm_pow, Real.norm_eq_abs, Pi.add_apply, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hq
    have ha : |τ| ^ (2 * j + 1) ≤ τ ^ (2 * j) + τ ^ (2 * (j + 1)) := by
      rw [show τ ^ (2 * j) = |τ| ^ (2 * j) by rw [pow_mul, pow_mul, sq_abs],
        show τ ^ (2 * (j + 1)) = |τ| ^ (2 * j + 2) by rw [pow_mul, ← sq_abs, ← pow_mul]; ring_nf]
      rcases le_total |τ| 1 with h | h
      · have := pow_le_pow_of_le_one (abs_nonneg τ) h (show 2 * j ≤ 2 * j + 1 by omega)
        have : 0 ≤ |τ| ^ (2 * j + 2) := by positivity
        linarith
      · have := pow_le_pow_right₀ h (show 2 * j + 1 ≤ 2 * j + 2 by omega)
        have : 0 ≤ |τ| ^ (2 * j) := by positivity
        linarith
    exact ha
  have hodd : ∫ τ : ℝ, b₁ * (τ ^ (2 * j + 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) = 0 :=
    lineCapHigh_integral_odd fun τ ↦ by rw [Odd.neg_pow ⟨j, rfl⟩, neg_sq]; ring
  have hsplit : (fun τ : ℝ ↦ (a₀ + b₁ * τ + a₂ * τ ^ 2) * τ ^ (2 * j) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) =
      fun τ ↦ a₀ * (τ ^ (2 * j) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) +
        b₁ * (τ ^ (2 * j + 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) +
        a₂ * (τ ^ (2 * (j + 1)) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) := by
    funext τ; ring
  have hA : Integrable (fun τ : ℝ ↦ a₀ * (τ ^ (2 * j) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) +
      b₁ * (τ ^ (2 * j + 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹)) := (h0.const_mul a₀).add (h1.const_mul b₁)
  rw [hsplit, integral_add hA (h2.const_mul _), integral_add (h0.const_mul _) (h1.const_mul _),
    hodd, integral_const_mul, integral_const_mul]
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the weight, #7406).
`∫ (a₀ + a₂ τ²) τ^m w = 0` for odd `m` (odd integrand). -/
private theorem lineCapHigh_poly_odd {s : ℝ} (a₀ a₂ : ℝ) {m : ℕ} (hm : Odd m) :
    ∫ τ : ℝ, (a₀ + 0 * τ + a₂ * τ ^ 2) * τ ^ m * ((1 + τ ^ 2) ^ (s / 2))⁻¹ = 0 :=
  lineCapHigh_integral_odd fun τ ↦ by rw [hm.neg_pow, neg_sq]; ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the weight, #7406).
`∫ b₁ τ · τ^m w = 0` for even `m` (odd integrand). -/
private theorem lineCapHigh_poly_lin {s : ℝ} (b₁ : ℝ) {m : ℕ} (hm : Even m) :
    ∫ τ : ℝ, (0 + b₁ * τ + 0 * τ ^ 2) * τ ^ m * ((1 + τ ^ 2) ^ (s / 2))⁻¹ = 0 :=
  lineCapHigh_integral_odd fun τ ↦ by rw [hm.neg_pow, neg_sq]; ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the weight, #7406). The even moments
`∫ τ^{2k} (1 + τ²)^{-s/2}`, `2k + 1 < s`, are positive. -/
private theorem lineCapHigh_mom_pos {s : ℝ} (k : ℕ) (hk : 2 * (k : ℝ) + 1 < s) :
    0 < ∫ τ : ℝ, τ ^ (2 * k) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
  have h := lineCapHigh_moment_integrable (s := s) k hk
  simp only [stripSpacing_line_density] at h
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 1)
    ((continuous_pow _).mul (lineCapHigh_weight_continuous s (by linarith))) h
    (fun τ ↦ mul_nonneg (by rw [pow_mul]; positivity) (inv_nonneg.mpr (by positivity))) ?_
  simp only [one_pow, one_mul]
  positivity

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the weight, #7406). Strict
Cauchy–Schwarz for the moments `m_j = ∫ τ^j (1 + τ²)^{-s/2}`, `s > 5`: `m₂² < m₀ m₄`, since
`m₄ - m₂²/m₀ = ∫ (τ² - m₂/m₀)² (1 + τ²)^{-s/2} > 0`. -/
private theorem lineCapHigh_mom_cs {s : ℝ} (hs5 : 5 < s) :
    (∫ τ : ℝ, τ ^ (2 * 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) ^ 2 <
      (∫ τ : ℝ, τ ^ (2 * 0) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) *
        ∫ τ : ℝ, τ ^ (2 * 2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
  have hm0 := lineCapHigh_mom_pos (s := s) 0 (by push_cast; linarith)
  have hm2 := lineCapHigh_mom_pos (s := s) 1 (by push_cast; linarith)
  set m₀ := ∫ τ : ℝ, τ ^ (2 * 0) * ((1 + τ ^ 2) ^ (s / 2))⁻¹
  set m₂ := ∫ τ : ℝ, τ ^ (2 * 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹
  set m₄ := ∫ τ : ℝ, τ ^ (2 * 2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹
  set μ := m₂ / m₀
  have hμ : 0 < μ := div_pos hm2 hm0
  -- `∫ (τ² - μ)² w = m₄ - 2 μ m₂ + μ² m₀ = m₄ - m₂²/m₀`.
  have hpos : 0 < ∫ τ : ℝ, (-μ + 0 * τ + 1 * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
    have h0 := lineCapHigh_moment_integrable (s := s) 0 (by push_cast; linarith)
    have h1 := lineCapHigh_moment_integrable (s := s) 1 (by push_cast; linarith)
    have h2 := lineCapHigh_moment_integrable (s := s) 2 (by push_cast; linarith)
    simp only [stripSpacing_line_density] at h0 h1 h2
    have hint : Integrable (fun τ : ℝ ↦ (-μ + 0 * τ + 1 * τ ^ 2) ^ 2 *
        ((1 + τ ^ 2) ^ (s / 2))⁻¹) := by
      refine (((h0.const_mul (μ ^ 2)).sub (h1.const_mul (2 * μ))).add h2).congr
        (ae_of_all _ fun τ ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      ((by fun_prop : Continuous fun τ : ℝ ↦ (-μ + 0 * τ + 1 * τ ^ 2) ^ 2).mul
        (lineCapHigh_weight_continuous s (by linarith))) hint
      (fun τ ↦ mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (by positivity))) ?_
    have h00 : (-μ + 0 * (0 : ℝ) + 1 * 0 ^ 2) ^ 2 * ((1 + (0 : ℝ) ^ 2) ^ (s / 2))⁻¹ = μ ^ 2 := by
      simp
    rw [h00]
    exact pow_ne_zero 2 hμ.ne'
  have hexp : ∫ τ : ℝ, (-μ + 0 * τ + 1 * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹ =
      m₄ - 2 * μ * m₂ + μ ^ 2 * m₀ := by
    have h0 := lineCapHigh_moment_integrable (s := s) 0 (by push_cast; linarith)
    have h1 := lineCapHigh_moment_integrable (s := s) 1 (by push_cast; linarith)
    have h2 := lineCapHigh_moment_integrable (s := s) 2 (by push_cast; linarith)
    simp only [stripSpacing_line_density] at h0 h1 h2
    have hfun : (fun τ : ℝ ↦ (-μ + 0 * τ + 1 * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹) =
        fun τ ↦ (τ ^ (2 * 2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ -
          (2 * μ) * (τ ^ (2 * 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹)) +
          μ ^ 2 * (τ ^ (2 * 0) * ((1 + τ ^ 2) ^ (s / 2))⁻¹) := by
      funext τ; ring
    have hB : Integrable (fun τ : ℝ ↦ τ ^ (2 * 2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ -
        (2 * μ) * (τ ^ (2 * 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹)) := h2.sub (h1.const_mul _)
    rw [hfun, integral_add hB (h0.const_mul _),
      integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const_mul]
  rw [hexp] at hpos
  have : m₂ ^ 2 / m₀ < m₄ := by
    have e : m₄ - 2 * μ * m₂ + μ ^ 2 * m₀ = m₄ - m₂ ^ 2 / m₀ := by
      simp only [μ]; field_simp; ring
    linarith
  rwa [div_lt_iff₀ hm0, mul_comm] at this

end Weights

section Mellin

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Mellin transform of the test on the line, #7406).
Every iterated derivative `M^{(k)}` of `M = lineMellin ψ φ` has derivative `M^{(k+1)}`, and
`|M^{(k)}| ≤ ∫ |φ| |L|^k`, uniformly in the character `ψ` (`M(u) = 𝓜(iu)` with `𝓜` entire,
`spectralStripTest_mellin_iteratedDeriv`). -/
private theorem lineCapHigh_mellin (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽) :
    (∀ (k : ℕ) (t : ℝ), HasDerivAt (iteratedDeriv k (lineMellin ψ φ))
      (iteratedDeriv (k + 1) (lineMellin ψ φ) t) t) ∧
    ∀ (k : ℕ) (t : ℝ), ‖iteratedDeriv k (lineMellin ψ φ) t‖ ≤ ∫ g, ‖φ.val g‖ * |L g| ^ k ∂μ𝔽 := by
  obtain ⟨hd, hq⟩ := spectralStripTest_mellin_iteratedDeriv ψ φ
  let 𝓜 : ℂ → ℂ := fun w ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽
  have hsmooth : ContDiff ℂ ⊤ 𝓜 := hd.contDiff
  have hD (k : ℕ) (u : ℝ) : HasDerivAt
      (fun u : ℝ ↦ Complex.I ^ k * iteratedDeriv k 𝓜 ((u : ℂ) * Complex.I))
      (Complex.I ^ (k + 1) * iteratedDeriv (k + 1) 𝓜 ((u : ℂ) * Complex.I)) u := by
    have h2 : HasDerivAt (fun w : ℂ ↦ w * Complex.I) Complex.I (u : ℂ) := by
      simpa using (hasDerivAt_id (u : ℂ)).mul_const Complex.I
    have hk : DifferentiableAt ℂ (iteratedDeriv k 𝓜) ((u : ℂ) * Complex.I) :=
      (hsmooth.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) _
    have h1 := (hk.hasDerivAt.comp (u : ℂ) h2).comp_ofReal.const_mul (Complex.I ^ k)
    rw [← iteratedDeriv_succ] at h1
    exact h1.congr_deriv (by ring)
  have hform (k : ℕ) : iteratedDeriv k (lineMellin ψ φ) =
      fun u : ℝ ↦ Complex.I ^ k * iteratedDeriv k 𝓜 ((u : ℂ) * Complex.I) := by
    induction k with
    | zero => funext u; simp [𝓜, lineMellin]
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun u ↦ (hD k u).deriv
  refine ⟨fun k t ↦ ?_, fun k t ↦ ?_⟩
  · rw [hform, hform]; exact hD k t
  · rw [hform]
    dsimp only
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, hq k]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (ae_of_all _ fun g ↦ ?_)))
    simp only [norm_mul, lineTwo_twist_line, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_one]

end Mellin

section Moments

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s
local notation "d(" α ", " s ")" => intervalSobolevDensity (-α) α s
local notation "trk(" v ", " ψ ", " k ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * ((Complex.I * (L g : ℂ)) ^ (k) *
    Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))) ∂μ𝔽

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the transform, #7406).
`|(iτ)^k e|² = τ^{2k}` for `|e| = 1`. -/
private theorem lineCapHigh_norm_moment_sq (k : ℕ) (τ : ℝ) (e : ℂ) (he : ‖e‖ = 1) :
    ‖(Complex.I * (τ : ℂ)) ^ k * e‖ ^ 2 = τ ^ (2 * k) := by
  rw [norm_mul, he, mul_one, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the moments of the transform, #7406). At width zero
and `2k + 1 < s`, the moment of order `k` of the transform on the line,
`tr_k(v, t) = ∫ v ψ (iL)^k e^{itL}`, converges and is the inner product with a vector of `W(0, s)`
(`stripSpacing_riesz`); in particular it is linear in `v`. -/
private theorem lineCapHigh_trk_riesz {s : ℝ} (k : ℕ) (hk : 2 * (k : ℝ) + 1 < s)
    (ψ : PontryaginDual C𝔽) (t : ℝ) :
    ∃ r : W(s), ∀ v : W(s), Integrable (fun g ↦ v g * ((ψ g : ℂ) * ((Complex.I * (L g : ℂ)) ^ k *
      Complex.exp ((t : ℂ) * Complex.I * (L g : ℂ))))) μ𝔽 ∧ ⟪r, v⟫_ℂ = trk(v, ψ, k, t) := by
  have hRi : Integrable (fun τ : ℝ ↦ ‖(Complex.I * (τ : ℂ)) ^ k *
      Complex.exp ((t : ℂ) * Complex.I * (τ : ℂ))‖ ^ 2 * (d(0, s) τ)⁻¹) := by
    refine (lineCapHigh_moment_integrable k hk).congr (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    rw [lineCapHigh_norm_moment_sq k τ _ (stripSpacing_norm_exp_line t τ)]
  obtain ⟨r, -, hr⟩ := stripSpacing_riesz (F := F) ψ (fun τ : ℝ ↦ (Complex.I * (τ : ℂ)) ^ k *
    Complex.exp ((t : ℂ) * Complex.I * (τ : ℂ))) (by fun_prop) hRi
  exact ⟨r, hr⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the order-`k` jet calculus on the line, #7406).
For `2k + 3 < s` the moment `t ↦ tr_k(v, t)` has derivative `tr_{k+1}(v, t)` (differentiation under
the integral; `stripSpacing_line_hasDerivAt` is the case `k = 0`). -/
private theorem lineCapHigh_trk_hasDerivAt {s : ℝ} (k : ℕ) (hk : 2 * (k : ℝ) + 3 < s)
    (ψ : PontryaginDual C𝔽) (v : W(s)) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ trk(v, ψ, k, t)) (trk(v, ψ, k + 1, ξ)) ξ := by
  have hint0 (t : ℝ) := ((lineCapHigh_trk_riesz (F := F) k (by linarith) ψ t).choose_spec v).1
  have hint2 := ((lineCapHigh_trk_riesz (F := F) (k + 1) (by push_cast; linarith) ψ ξ).choose_spec
    v).1
  have hint1 : Integrable (fun y ↦ v y * ((ψ y : ℂ) * (L y : ℂ) ^ (k + 1))) μ𝔽 := by
    have hRi : Integrable (fun τ : ℝ ↦ ‖(τ : ℂ) ^ (k + 1)‖ ^ 2 * (d(0, s) τ)⁻¹) := by
      refine (lineCapHigh_moment_integrable (k + 1) (by push_cast; linarith)).congr
        (ae_of_all _ fun τ ↦ ?_)
      dsimp only
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm (k + 1) 2,
        pow_mul |τ|, sq_abs, ← pow_mul]
    exact (stripSpacing_pairing_le (F := F) ψ (fun τ : ℝ ↦ (τ : ℂ) ^ (k + 1)) (by fun_prop)
      hRi v).1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := ξ)
    (F' := fun t y ↦ v y * ((ψ y : ℂ) * ((Complex.I * (L y : ℂ)) ^ (k + 1) *
      Complex.exp ((t : ℂ) * Complex.I * (L y : ℂ))))) univ_mem
    (Eventually.of_forall fun t ↦ (hint0 t).aestronglyMeasurable) (hint0 ξ)
    hint2.aestronglyMeasurable (ae_of_all _ fun y t _ ↦ le_of_eq ?_) hint1.norm
    (ae_of_all _ fun y t _ ↦ ?_)).2
  · simp only [norm_mul, Circle.norm_coe, norm_pow, Complex.norm_I, one_mul,
      stripSpacing_norm_exp_line, mul_one, Complex.norm_real]
  · have h1 : HasDerivAt (fun w : ℂ ↦ w * Complex.I * (L y : ℂ)) (1 * Complex.I * (L y : ℂ))
        (t : ℂ) := ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).mul_const (L y : ℂ)
    have h2 := (h1.cexp.const_mul (v y * ((ψ y : ℂ) * (Complex.I * (L y : ℂ)) ^ k))).comp_ofReal
      (z := t)
    refine h2.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun t' ↦ ?_)
    · ring
    · dsimp only
      ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the order-`k` jet calculus on the line, #7406).
For `2k + 1 < s`, `|tr_k(v, ξ) - tr_k(v, ξ')| ≤ ‖v‖ (c ∫ τ^{2k} |e^{i(ξ - ξ')τ} - 1|² / d)^{1/2}`
(`stripSpacing_line_deriv_sub_le` is the case `k = 1`). -/
private theorem lineCapHigh_trk_sub_le {s : ℝ} (k : ℕ) (hk : 2 * (k : ℝ) + 1 < s)
    (ψ : PontryaginDual C𝔽) (v : W(s)) (ξ ξ' : ℝ) :
    ‖trk(v, ψ, k, ξ) - trk(v, ψ, k, ξ')‖ ≤
      ‖v‖ * Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ : ℝ, τ ^ (2 * k) *
        ‖Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 * (d(0, s) τ)⁻¹) := by
  let R : ℝ → ℂ := fun τ ↦ (Complex.I * (τ : ℂ)) ^ k *
    (Complex.exp ((ξ : ℂ) * Complex.I * (τ : ℂ)) - Complex.exp ((ξ' : ℂ) * Complex.I * (τ : ℂ)))
  have hR (τ : ℝ) : ‖R τ‖ ^ 2 =
      τ ^ (2 * k) * ‖Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 := by
    have he : Complex.exp ((ξ : ℂ) * Complex.I * (τ : ℂ)) -
        Complex.exp ((ξ' : ℂ) * Complex.I * (τ : ℂ)) =
        Complex.exp (((ξ' : ℂ) * Complex.I) * (τ : ℂ)) *
          (Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [show R τ = ((Complex.I * (τ : ℂ)) ^ k * Complex.exp (((ξ' : ℂ) * Complex.I) * (τ : ℂ))) *
      (Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1) by simp only [R, he]; ring,
      norm_mul, mul_pow, lineCapHigh_norm_moment_sq k τ _ (stripSpacing_norm_exp_line ξ' τ)]
  have hRi : Integrable (fun τ : ℝ ↦ ‖R τ‖ ^ 2 * (d(0, s) τ)⁻¹) := by
    refine ((lineCapHigh_moment_integrable k hk).const_mul 4).mono' ?_ (ae_of_all _ fun τ ↦ ?_)
    · exact ((by fun_prop : Measurable R).norm.pow_const 2 |>.mul
        (stripSpacing_density_measurable 0 s).inv).aestronglyMeasurable
    · have hq : (0 : ℝ) ≤ (d(0, s) τ)⁻¹ :=
        inv_nonneg.mpr (by rw [stripSpacing_line_density]; positivity)
      have h2 := (stripSpacing_norm_exp_line_sub_one (ξ - ξ') τ).1
      have h2k : (0 : ℝ) ≤ τ ^ (2 * k) := by rw [pow_mul]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hq), hR]
      have h4 : ‖Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1)]
      calc τ ^ (2 * k) * ‖Complex.exp ((((ξ - ξ' : ℝ) : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
            (d(0, s) τ)⁻¹ ≤ τ ^ (2 * k) * 4 * (d(0, s) τ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 h2k) hq
        _ = 4 * (τ ^ (2 * k) * (d(0, s) τ)⁻¹) := by ring
  have hle := (stripSpacing_pairing_le (F := F) ψ R (by fun_prop) hRi v).2
  simp_rw [hR] at hle
  refine le_of_eq_of_le ?_ hle
  rw [← integral_sub ((lineCapHigh_trk_riesz (F := F) k hk ψ ξ).choose_spec v).1
    ((lineCapHigh_trk_riesz (F := F) k hk ψ ξ').choose_spec v).1]
  congr 2
  funext y
  simp only [R]
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the order-`k` jet calculus on the line, #7406).
From a bound `K |δ|^{2β}` on the Hölder integral of order `k`, the moment of order `k` is
`β`-Hölder with constant `‖v‖ (c K)^{1/2}`. -/
private theorem lineCapHigh_trk_holder {s : ℝ} (k : ℕ) (hk : 2 * (k : ℝ) + 1 < s)
    (ψ : PontryaginDual C𝔽) (v : W(s)) {K β : ℝ} (hK : 0 ≤ K)
    (hhol : ∀ δ : ℝ, ∫ τ : ℝ, τ ^ (2 * k) *
        ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 * (d(0, s) τ)⁻¹ ≤
      K * |δ| ^ (2 * β)) (ξ ξ' : ℝ) :
    ‖trk(v, ψ, k, ξ) - trk(v, ψ, k, ξ')‖ ≤
      ‖v‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K) * |ξ - ξ'| ^ β := by
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hpow : |ξ - ξ'| ^ (2 * β) = (|ξ - ξ'| ^ β) ^ 2 := by
    rw [← Real.rpow_natCast (|ξ - ξ'| ^ β) 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
    ring_nf
  calc _ ≤ _ := lineCapHigh_trk_sub_le k hk ψ v ξ ξ'
    _ ≤ ‖v‖ * Real.sqrt ((lineTwoScalar F : ℝ) * (K * |ξ - ξ'| ^ (2 * β))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (hhol (ξ - ξ')) hc.le)) (norm_nonneg _)
    _ = _ := by
        rw [hpow, ← mul_assoc, Real.sqrt_mul (mul_nonneg hc.le hK),
          Real.sqrt_sq (Real.rpow_nonneg (abs_nonneg _) _)]
        ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the order-`k` jet calculus on the line, #7406).
Convolution by the test and the moments, for `2k + 1 < s`: the Leibniz rule
`tr_k(A(φ) v, t) = ∑_{i ≤ k} C(k, i) tr_i(v, t) M^{(k - i)}(t)` (induction on `k`, from
`tr₀(A(φ) v) = M tr₀(v)`, `stripSpacing_conv_of_integrable`). -/
private theorem lineCapHigh_trk_conv {s : ℝ} (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ s)
    (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽) (v : W(s)) :
    ∀ (k : ℕ), 2 * (k : ℝ) + 1 < s → ∀ t : ℝ,
      trk(hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ v, ψ, k, t) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
          (trk(v, ψ, i, t) * iteratedDeriv (k - i) (lineMellin ψ φ) t) := by
  intro k
  induction k with
  | zero =>
    intro _ t
    have hw : Integrable (fun τ : ℝ ↦ Real.exp (2 * ((t : ℂ) * Complex.I).re * τ) *
        (d(0, s) τ)⁻¹) := by
      simpa using stripSpacing_line_integrable (s := s) (by linarith)
    have h := stripSpacing_conv_of_integrable hI hs φ ψ hw v
    simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      iteratedDeriv_zero, pow_zero, one_mul]
    rw [h, mul_comm]
    rfl
  | succ k ih =>
    intro hk t
    have hk' : 2 * (k : ℝ) + 1 < s := by push_cast at hk; linarith
    obtain ⟨hMd, -⟩ := lineCapHigh_mellin φ ψ
    have hA := lineCapHigh_trk_hasDerivAt k (by push_cast at hk; linarith) ψ
      (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ v) t
    rw [show (fun t : ℝ ↦ trk(hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI
      hs φ v, ψ, k, t)) = fun t ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
        (trk(v, ψ, i, t) * iteratedDeriv (k - i) (lineMellin ψ φ) t) from funext (ih hk')] at hA
    have hB : HasDerivAt (fun t ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
        (trk(v, ψ, i, t) * iteratedDeriv (k - i) (lineMellin ψ φ) t))
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
          (trk(v, ψ, i + 1, t) * iteratedDeriv (k - i) (lineMellin ψ φ) t +
            trk(v, ψ, i, t) * iteratedDeriv (k - i + 1) (lineMellin ψ φ) t)) t := by
      refine HasDerivAt.fun_sum fun i hi ↦ ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := lineCapHigh_trk_hasDerivAt i (by
        have : (i : ℝ) ≤ k := by exact_mod_cast hi'
        push_cast at hk; linarith) ψ v t
      exact ((h1.mul (hMd (k - i) t)).const_mul _).congr_deriv (by ring)
    rw [hA.unique hB, Finset.sum_choose_succ_mul (fun i j ↦ trk(v, ψ, i, t) *
      iteratedDeriv j (lineMellin ψ φ) t) k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + 1 - i = k - i + 1 by omega]
    ring

end Moments

section RowAdelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s
local notation "d(" α ", " s ")" => intervalSobolevDensity (-α) α s

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the rows at width zero, #7406). For `s > 5` and a
real polynomial `P(τ) = a₀ + b₁ τ + a₂ τ²` there is a vector `ρ` of `W(0, s)` (profile
`e^{-iγτ} P(τ) (1 + τ²)^{-s/2}`) whose pairing with the jet of order `k` of `η` at `γ` is
`c ∫ P τ^k (1 + τ²)^{-s/2}`, and whose norm is `(c ∫ P² (1 + τ²)^{-s/2})^{1/2}`, with
`c = lineTwoScalar F`. -/
private theorem lineCapHigh_rowVec {s : ℝ} (hs5 : 5 < s) (η : PontryaginDual C𝔽) (γ a₀ b₁ a₂ : ℝ) :
    ∃ ρ : W(s), ‖ρ‖ = Real.sqrt ((lineTwoScalar F : ℝ) *
        ∫ τ : ℝ, (a₀ + b₁ * τ + a₂ * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹) ∧
      ∀ k : ℕ, ∫ y, ρ y * spectralZeroJet η 0 γ k y ∂μ𝔽 =
        (((lineTwoScalar F : ℝ) * ∫ τ : ℝ, (a₀ + b₁ * τ + a₂ * τ ^ 2) * τ ^ k *
          ((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) := by
  let U : ℝ → ℂ := fun τ ↦ Complex.exp (↑(-γ * τ) * Complex.I) *
    (((a₀ + b₁ * τ + a₂ * τ ^ 2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)
  have hU : Measurable U := by fun_prop
  have hpt (τ : ℝ) : ‖U τ‖ ^ 2 * d(0, s) τ =
      (a₀ + b₁ * τ + a₂ * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
    have hp : (0 : ℝ) < (1 + τ ^ 2) ^ (s / 2) := by positivity
    simp only [U, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, stripSpacing_line_density]
    field_simp
  have hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * d(0, s) τ) := by
    simp_rw [hpt]
    have h0 := lineCapHigh_moment_integrable (s := s) 0 (by push_cast; linarith)
    have h1 := lineCapHigh_moment_integrable (s := s) 1 (by push_cast; linarith)
    have h2 := lineCapHigh_moment_integrable (s := s) 2 (by push_cast; linarith)
    refine ((h0.const_mul (3 * a₀ ^ 2)).add ((h1.const_mul (3 * b₁ ^ 2)).add
      (h2.const_mul (3 * a₂ ^ 2)))).mono' (by fun_prop) (ae_of_all _ fun τ ↦ ?_)
    have hq : (0 : ℝ) ≤ ((1 + τ ^ 2) ^ (s / 2))⁻¹ := inv_nonneg.mpr (by positivity)
    simp only [stripSpacing_line_density, Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hq)]
    have hP2 : (a₀ + b₁ * τ + a₂ * τ ^ 2) ^ 2 ≤
        3 * a₀ ^ 2 + 3 * b₁ ^ 2 * τ ^ 2 + 3 * a₂ ^ 2 * (τ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (a₀ - b₁ * τ), sq_nonneg (a₀ - a₂ * τ ^ 2),
        sq_nonneg (b₁ * τ - a₂ * τ ^ 2)]
    calc (a₀ + b₁ * τ + a₂ * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹
        ≤ (3 * a₀ ^ 2 + 3 * b₁ ^ 2 * τ ^ 2 + 3 * a₂ ^ 2 * (τ ^ 2) ^ 2) *
          ((1 + τ ^ 2) ^ (s / 2))⁻¹ := mul_le_mul_of_nonneg_right hP2 hq
      _ = _ := by ring
  refine ⟨stripVec η U hU hUi, ?_, fun k ↦ ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg (stripVec η U hU hUi)), stripVec_norm_sq]
    simp_rw [hpt]
  · rw [lineFour_jet_pairing η γ k _ U hU (stripVec_ae η U hU hUi), Complex.ofReal_mul,
      ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    have he : Complex.exp (↑(-γ * τ) * Complex.I) * Complex.exp (↑(γ * τ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show (↑(-γ * τ) * Complex.I + ↑(γ * τ) * Complex.I : ℂ) = 0 by
        push_cast; ring, Complex.exp_zero]
    have key : U τ * Complex.exp (↑(γ * τ) * Complex.I) * (τ : ℂ) ^ k =
        (((a₀ + b₁ * τ + a₂ * τ ^ 2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) * (τ : ℂ) ^ k := by
      simp only [U]
      linear_combination (((a₀ + b₁ * τ + a₂ * τ ^ 2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) *
        (τ : ℂ) ^ k * he
    dsimp only
    rw [key]
    push_cast
    ring

end RowAdelic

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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the combination step of the forward
direction, #7406). `lineMellinSpacing_of_simple_of_multiplePair` with "simple" replaced by "order
below `c`": a spacing bound `|M'(γ)| ≤ C |γ' - γ|^θ` at zeros of order below `c`, towards any other
zero (`hS`), and one at pairs of nearest zeros of order at least `c` (`hD`), with `0 < θ ≤ 1`,
give `LineMellinSpacing a χ φ θ`. At a zero of order at least `c` whose nearest zero `q` has order
below `c`, the bound at `q` and the Lipschitz bound of `M'` give the bound (for gaps above `1`, the
bound `|M'| ≤ B₁`).
Reconstruction: The paper does not state this; it is B4 of the scope note on #7406 for the forward
direction, with `c = c_s = ⌈(s - 1)/2⌉`. At `3 < s ≤ 5` (`c = 2`) it is
`lineMellinSpacing_of_simple_of_multiplePair`. -/
theorem lineMellinSpacing_of_belowCap_of_capPair (a : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽) (c : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      0 < lorder(χ, a, p) → lorder(χ, a, p) < (c : WithTop ℤ) → 0 < lorder(χ, a, p') →
      ‖deriv (fun u : ℝ ↦ mellin(φ, χ p.1, (u : ℂ) * Complex.I)) p.2‖ ≤
        C * |p'.2 - p.2| ^ θ)
    (hD : ∃ C : ℝ, ∀ p p' : PontryaginDual C₁ × ℝ, p'.1 = p.1 → p' ≠ p →
      (c : WithTop ℤ) ≤ lorder(χ, a, p) → (c : WithTop ℤ) ≤ lorder(χ, a, p') →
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
  by_cases h1 : lorder(χ, a, p) < (c : WithTop ℤ)
  · have h := hCS p p' hsame hne hp h1 hp'
    refine h.trans ?_
    calc CS * |p'.2 - p.2| ^ θ ≤ max CS 0 * |p'.2 - p.2| ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsd
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd
  have h2 : (c : WithTop ℤ) ≤ lorder(χ, a, p) := not_lt.mp h1
  obtain ⟨q, hq1, hqne, hq0, hqd, hqmin⟩ := lineSep_exists_nearestZero a χ p p' hsame hne hp'
  have hsδ : |q.2 - p.2| ^ θ ≤ |p'.2 - p.2| ^ θ :=
    Real.rpow_le_rpow (abs_nonneg _) hqd hθ0.le
  by_cases hq1' : lorder(χ, a, q) < (c : WithTop ℤ)
  · -- The nearest zero is below the cap: the bound at `q`, then the Lipschitz bound of `M'`.
    by_cases hδ1 : |q.2 - p.2| ≤ 1
    · have h := hCS q p hq1.symm (Ne.symm hqne) hq0 hq1' hp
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
  · -- Both zeros are at the cap: the bound at the nearest pair.
    have h2q : (c : WithTop ℤ) ≤ lorder(χ, a, q) := not_lt.mp hq1'
    have h := hCD p q hq1 hqne h2 h2q hqmin
    refine h.trans ?_
    calc CD * |q.2 - p.2| ^ θ ≤ max CD 0 * |q.2 - p.2| ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ max CD 0 * |p'.2 - p.2| ^ θ := mul_le_mul_of_nonneg_left hsδ hCD0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsd

end Transfer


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
local notation "trk(" v ", " ψ ", " k ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * ((Complex.I * (L g : ℂ)) ^ (k) *
    Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ)))) ∂μ𝔽
local notation "tr(" v ", " ψ ", " t ")" =>
  ∫ g, (v) g * (((ψ) g : ℂ) * Complex.exp ((((t) : ℝ) : ℂ) * Complex.I * (L g : ℂ))) ∂μ𝔽

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line, #7406). At width zero a retained
jet `l` of order `k` at `γ` is `(-i)^k` times the moment of order `k` at `γ`:
`tr_k(v, γ) = i^k f_l(v)`, since the jet is `χ_ω e^{iγL} L^k` (`lineFour_spectralZeroJet_eq`). -/
private theorem lineCapHigh_jet_trk (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (l : jets(χ)) (v : W(s)) :
    trk(v, χ l.val.1, l.val.2.2.2, l.val.2.2.1) = Complex.I ^ l.val.2.2.2 * f l ((Θ₀).mkQ v) := by
  rw [stripSpacing_functional_apply a hα hI hs₀ χ l (f l) (hb.2 l) v,
    (lineSob_jetIndex_data χ l).1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [lineFour_spectralZeroJet_eq]
  have he : Complex.exp (↑(l.val.2.2.1 * L g) * Complex.I) =
      Complex.exp ((l.val.2.2.1 : ℂ) * Complex.I * (L g : ℂ)) := by
    congr 1; push_cast; ring
  rw [he, mul_pow]
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line, #7406). `i^k (-i)^{k - p} = i^p`
for `p ≤ k`. -/
private theorem lineCapHigh_I_pow {p k : ℕ} (hpk : p ≤ k) :
    Complex.I ^ k * (-Complex.I) ^ (k - p) = Complex.I ^ p := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hpk
  rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow,
    show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_pow, mul_one]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a jet, #7406). The coordinate at a jet
`l` of `∑ₘ cₘ x_{(z, m)}` is `c_k` if `l` is the jet `(z, k)`, and zero if `l` is at another
point or of another type (biorthogonality). -/
private theorem lineCapHigh_coord_sum (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (z : zeros(χ, a)) (c : ℕ → ℂ) (l : jets(χ))
    [Decidable (l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2)] :
    ∑ m : Fin (jetCount(χ, z)), c m.val * f l (x jet(χ, z, m)) =
      if l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2 then c l.val.2.2.2 else 0 := by
  have hzb (w : zeros(χ, a)) : w.val.2.1 = 0 := by
    have h := mem_Icc.mp w.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  by_cases h : l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2
  · rw [ite_eq_left h]
    have hk : l.val.2.2.2 < jetCount(χ, z) := by
      have hl := l.property
      rw [h.1, (lineSob_jetIndex_data χ l).1, h.2] at hl
      rw [hzb z]
      exact hl
    have hjl : jet(χ, z, (⟨l.val.2.2.2, hk⟩ : Fin (jetCount(χ, z)))) = l :=
      Subtype.ext (Prod.ext h.1.symm (Prod.ext ((hzb z).trans (lineSob_jetIndex_data χ l).1.symm)
        (Prod.ext h.2.symm rfl)))
    rw [Finset.sum_eq_single (⟨l.val.2.2.2, hk⟩ : Fin (jetCount(χ, z))), hjl, hb.1.1, mul_one]
    · intro m _ hm
      have hne : jet(χ, z, m) ≠ l := by
        intro he
        refine hm (Fin.ext ?_)
        rw [← hjl] at he
        exact congrArg (fun j : jets(χ) ↦ j.val.2.2.2) he
      rw [hb.1.2.1 _ _ hne, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : jet(χ, z, m) ≠ l := by
      intro he
      exact h ⟨(congrArg (fun j : jets(χ) ↦ j.val.1) he).symm,
        (congrArg (fun j : jets(χ) ↦ j.val.2.2.1) he).symm⟩
    rw [hb.1.2.1 _ _ hne, mul_zero]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a jet, #7406). The moment of order
`i ≤ k` of the lift `u_p` of the basis vector of the jet `(z, p)`, at the point of a jet `l` of
order `k`, is `i^p` if `l` is at `z` and `i = p`, and zero otherwise (`lineCapHigh_jet_trk` at the
jet of order `i` at the point of `l`, which is retained). -/
private theorem lineCapHigh_trk_lift (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (z : zeros(χ, a)) (p : Fin (jetCount(χ, z))) (l : jets(χ)) (i : ℕ) (hi : i ≤ l.val.2.2.2)
    [Decidable (l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2 ∧ i = p.val)] :
    trk(Sₐ(x jet(χ, z, p)), χ l.val.1, i, l.val.2.2.1) =
      if l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2 ∧ i = p.val then Complex.I ^ i else 0 := by
  have hzb (w : zeros(χ, a)) : w.val.2.1 = 0 := by
    have h := mem_Icc.mp w.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hsec : (Θ₀).mkQ (Sₐ(x jet(χ, z, p))) = x jet(χ, z, p) :=
    ((Θ₀).quotientEquivOrthogonal_symm_eq_mk _
      ((Θ₀).quotientEquivOrthogonal (x jet(χ, z, p))).property).symm.trans
      ((Θ₀).quotientEquivOrthogonal.symm_apply_apply (x jet(χ, z, p)))
  let li : jets(χ) := ⟨(l.val.1, l.val.2.1, l.val.2.2.1, i), lt_of_le_of_lt hi l.property⟩
  have h1 := lineCapHigh_jet_trk a hα hs χ x f hb li (Sₐ(x jet(χ, z, p)))
  change trk(Sₐ(x jet(χ, z, p)), χ l.val.1, i, l.val.2.2.1) = _ at h1
  rw [h1, hsec]
  by_cases h : l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2 ∧ i = p.val
  · have he : jet(χ, z, p) = li := Subtype.ext (Prod.ext h.1.symm (Prod.ext
      ((hzb z).trans (lineSob_jetIndex_data χ l).1.symm) (Prod.ext h.2.1.symm h.2.2.symm)))
    rw [ite_eq_left h, he, hb.1.1, mul_one]
  · have hne : jet(χ, z, p) ≠ li := by
      intro he
      exact h ⟨(congrArg (fun j : jets(χ) ↦ j.val.1) he).symm,
        (congrArg (fun j : jets(χ) ↦ j.val.2.2.1) he).symm,
        (congrArg (fun j : jets(χ) ↦ j.val.2.2.2) he).symm⟩
    rw [ite_eq_right h, hb.1.2.1 _ _ hne, mul_zero]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the convolution matrix at width zero, #7406). The
coordinate of `A(φ) u_p` at a jet `l` of order `k` is `C(k, p) (-i)^{k-p} M^{(k-p)}(γ)` if `l` is at
`z` and `p ≤ k`, and zero otherwise (`lineCapHigh_trk_conv` and `lineCapHigh_trk_lift`). -/
private theorem lineCapHigh_coord_A (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (z : zeros(χ, a)) (p : Fin (jetCount(χ, z))) (l : jets(χ))
    [Decidable (l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2)] :
    f l ((Θ₀).mkQ (Aφ(φ) (Sₐ(x jet(χ, z, p))))) =
      if l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2 then
        (if p.val ≤ l.val.2.2.2 then (l.val.2.2.2.choose p.val : ℂ) *
          (-Complex.I) ^ (l.val.2.2.2 - p.val) *
            iteratedDeriv (l.val.2.2.2 - p.val) (lineMellin (χ z.val.1) φ) z.val.2.2 else 0)
      else 0 := by
  classical
  have hk2 : 2 * (l.val.2.2.2 : ℝ) + 1 < s := (lineSob_jetIndex_data χ l).2
  have hI0 : Complex.I ^ l.val.2.2.2 ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  refine mul_left_cancel₀ hI0 ?_
  rw [← lineCapHigh_jet_trk a hα hs χ x f hb l, lineCapHigh_trk_conv hI hs₀ hs3 φ _ _ _ hk2]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [lineCapHigh_trk_lift a hα hs χ x f hb z p l i
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]]
  generalize hk : l.val.2.2.2 = k at *
  by_cases h : l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2
  · rw [ite_eq_left h]
    have hM : lineMellin (χ l.val.1) φ = lineMellin (χ z.val.1) φ := by rw [h.1]
    by_cases hpk : p.val ≤ k
    · rw [Finset.sum_eq_single p.val]
      · rw [ite_eq_left ⟨h.1, h.2, rfl⟩, hM, h.2, ite_eq_left hpk, ← lineCapHigh_I_pow hpk]
        ring
      · intro i _ hi
        rw [ite_eq_right (fun h' ↦ hi h'.2.2), zero_mul, mul_zero]
      · intro hp
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hpk)) hp
    · rw [ite_eq_right hpk, mul_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [ite_eq_right (fun h' ↦ hpk (by
        rw [← h'.2.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))), zero_mul, mul_zero]
  · rw [ite_eq_right h, mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h' : ¬ (l.val.1 = z.val.1 ∧ l.val.2.2.1 = z.val.2.2 ∧ i = p.val) :=
      fun h'' ↦ h ⟨h''.1, h''.2.1⟩
    rw [ite_eq_right h', zero_mul, mul_zero]

set_option maxHeartbeats 1000000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a jet, #7406). At width zero and `s > 3`,
for the lift `u_p` of the basis vector of the jet `(z, p)` of a zero `z` at `γ` with jets
`(z, 0), …, (z, n - 1)`, the output is exactly
`G(A(φ) u_p) = A(φ) u_p - ∑_{p ≤ m < n} C(m, p) (-i)^{m-p} M^{(m-p)}(γ) u_m`: both sides differ by
a vector orthogonal to the theta subspace whose coordinates all vanish
(`lineCapHigh_coord_A`, `lineCapHigh_coord_sum`, `lineCap_eq_zero_of_coords`). At `p = 0` and
`n = 2` this is the identity of `Sec4b_LineCapPairs` for two jets.
Reconstruction: The paper does not state this; it is the output identity of the scope note on
#7406 (§3.1) for any number of jets. -/
private theorem lineCapHigh_output (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (z : zeros(χ, a)) (p : Fin (jetCount(χ, z))) :
    Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, p)))) = Aφ(φ) (Sₐ(x jet(χ, z, p))) -
      ∑ m : Fin (jetCount(χ, z)), (if p.val ≤ m.val then (m.val.choose p.val : ℂ) *
        (-Complex.I) ^ (m.val - p.val) *
          iteratedDeriv (m.val - p.val) (lineMellin (χ z.val.1) φ) z.val.2.2 else 0) •
        Sₐ(x jet(χ, z, m)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun k ↦ if p.val ≤ k then (k.choose p.val : ℂ) *
      (-Complex.I) ^ (k - p.val) * iteratedDeriv (k - p.val) (lineMellin (χ z.val.1) φ) z.val.2.2
      else 0 := ⟨_, rfl⟩
  have hsec (j : jets(χ)) : (Θ₀).mkQ (Sₐ(x j)) = x j :=
    ((Θ₀).quotientEquivOrthogonal_symm_eq_mk _
      ((Θ₀).quotientEquivOrthogonal (x j)).property).symm.trans
      ((Θ₀).quotientEquivOrthogonal.symm_apply_apply (x j))
  obtain ⟨u, hu⟩ : ∃ u : W(s), u = Aφ(φ) (Sₐ(x jet(χ, z, p))) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : W(s), S = ∑ m : Fin (jetCount(χ, z)), c m.val • Sₐ(x jet(χ, z, m)) :=
    ⟨_, rfl⟩
  have hperp : u - S - Gₐ u ∈ (Θ₀)ᗮ := by
    rw [sub_right_comm, hS]
    exact (Θ₀)ᗮ.sub_mem ((Θ₀).sub_starProjection_mem_orthogonal _)
      ((Θ₀)ᗮ.sum_mem fun m _ ↦ (Θ₀)ᗮ.smul_mem _ ((Θ₀).quotientEquivOrthogonal _).property)
  have hzero : u - S - Gₐ u = 0 := by
    refine lineCap_eq_zero_of_coords a hα hs χ x f hb hperp fun l ↦ ?_
    have hG : (Θ₀).mkQ (Gₐ u) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((Θ₀).starProjection_apply_mem _)
    have hSc : f l ((Θ₀).mkQ S) = ∑ m : Fin (jetCount(χ, z)), c m.val * f l (x jet(χ, z, m)) := by
      rw [hS]
      simp only [map_sum, map_smul, smul_eq_mul, hsec]
    simp only [map_sub, hG, sub_zero]
    rw [hSc, lineCapHigh_coord_sum a hα hs χ x f hb z c l, hu,
      lineCapHigh_coord_A a hα hs hs3 φ χ x f hb z p l, hc, sub_self]
  have h := (sub_eq_zero.mp hzero).symm
  rw [hu, hS, hc] at h
  exact h


/-- Paper: Theorem 10.4.3.5(2), p. 472 (the rows at width zero, #7406). The row of the jet
`(z, m₀)`, tested on the vector of `lineCapHigh_rowVec` for `P`: if no other jet of `z` sees it
(`∫ P τ^m w = 0` for `m ≠ m₀`) and `∫ P τ^{m₀} w ≠ 0`, then a block of trace norm at most `B` gives
`‖G(A(φ) u_{m₀})‖ |c ∫ P τ^{m₀} w| ≤ B (c ∫ P² w)^{1/2}`, with `w = (1 + τ²)^{-s/2}`. -/
private theorem lineCapHigh_row (hs5 : 5 < s) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (z : zeros(χ, a)) (m₀ : Fin (jetCount(χ, z))) (a₀ b₁ a₂ : ℝ)
    (h0 : ∀ m : Fin (jetCount(χ, z)), m ≠ m₀ →
      ∫ τ : ℝ, (a₀ + b₁ * τ + a₂ * τ ^ 2) * τ ^ m.val * ((1 + τ ^ 2) ^ (s / 2))⁻¹ = 0)
    (hlam : ∫ τ : ℝ, (a₀ + b₁ * τ + a₂ * τ ^ 2) * τ ^ m₀.val * ((1 + τ ^ 2) ^ (s / 2))⁻¹ ≠ 0)
    {B : ℝ} (hT : traceNorm (geometricBlock(φ, χ, x, f, z)) ≤ B) :
    ‖Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀))))‖ *
        |(lineTwoScalar F : ℝ) * ∫ τ : ℝ, (a₀ + b₁ * τ + a₂ * τ ^ 2) * τ ^ m₀.val *
          ((1 + τ ^ 2) ^ (s / 2))⁻¹| ≤
      B * Real.sqrt ((lineTwoScalar F : ℝ) *
        ∫ τ : ℝ, (a₀ + b₁ * τ + a₂ * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹) := by
  have hzb : z.val.2.1 = 0 := by
    have h := mem_Icc.mp z.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  obtain ⟨ρ, hρn, hρ⟩ := lineCapHigh_rowVec (F := F) hs5 (χ z.val.1) z.val.2.2 a₀ b₁ a₂
  have hcoord (m : Fin (jetCount(χ, z))) : ((f jet(χ, z, m)).comp (Θ₀).mkQL) ρ =
      (((lineTwoScalar F : ℝ) * ∫ τ : ℝ, (a₀ + b₁ * τ + a₂ * τ ^ 2) * τ ^ m.val *
        ((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) := by
    refine (stripSpacing_functional_apply a hα hI hs₀ χ jet(χ, z, m) (f jet(χ, z, m))
      (hb.2 _) ρ).trans ?_
    show ∫ g, ρ g * spectralZeroJet (χ z.val.1) z.val.2.1 z.val.2.2 m.val g ∂μ𝔽 = _
    generalize m.val = k
    rw [hzb]
    exact hρ k
  rw [← hρn]
  exact lineCapHigh_row_le _ _ hT ρ m₀
    (fun m hm ↦ by rw [hcoord, h0 m hm, mul_zero, Complex.ofReal_zero])
    (mul_ne_zero lineTwoScalar_pos.ne' hlam) (hcoord m₀)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of the top jet, #7406). At width zero
and `s > 3`, the output of the top retained jet `p = n - 1` of a zero with `n` jets is
`G(A(φ) u) = A(φ) u - M(γ) u` (`lineCapHigh_output`; F2 of the even scope on #7406). -/
private theorem lineCapHigh_output_top (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (z : zeros(χ, a)) (p : Fin (jetCount(χ, z))) (htop : p.val + 1 = jetCount(χ, z)) :
    Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, p)))) = Aφ(φ) (Sₐ(x jet(χ, z, p))) -
      lineMellin (χ z.val.1) φ z.val.2.2 • Sₐ(x jet(χ, z, p)) := by
  rw [lineCapHigh_output a hα hs hs3 φ χ x f hb z p, Finset.sum_eq_single p]
  · simp
  · intro m _ hm
    rw [ite_eq_right (fun hpm ↦ hm (Fin.ext (by have := m.isLt; omega))), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 1000000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (below the cap, #7406). The analytic step of B3:
with `p = n - 1` the top jet of `z` and `2n + 1 < s`, the transform `H` of the output
`y = A(φ) u - M(γ) u` vanishes to order `n` at `γ` (`y` lies in the theta subspace) and at every
other zero `γ'` of the type, `H^{(n)}(γ) = n i^{n-1} M'(γ)` (Leibniz), and `H^{(n)}` is `β`-Hölder
with constant `‖y‖ (c K)^{1/2}`; Rolle with multiplicity gives
`n |M'(γ)| ≤ 2 ‖y‖ (c K)^{1/2} |γ' - γ|^β`. -/
private theorem lineCapHigh_belowCap_step (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (z z' : zeros(χ, a)) (hsame : z'.val.1 = z.val.1) (hne : z' ≠ z)
    (p : Fin (jetCount(χ, z))) (htop : p.val + 1 = jetCount(χ, z))
    (hn : 2 * ((p.val : ℝ) + 1) + 1 < s) {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hhol : ∀ δ : ℝ, ∫ τ : ℝ, τ ^ (2 * (p.val + 1)) *
        ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
          (intervalSobolevDensity (-0) 0 s τ)⁻¹ ≤ K * |δ| ^ (2 * β)) :
    ((p.val + 1 : ℕ) : ℝ) * ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤
      2 * (‖Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, p))))‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K)) *
        |z'.val.2.2 - z.val.2.2| ^ β := by
  classical
  have hzb (w : zeros(χ, a)) : w.val.2.1 = 0 := by
    have h := mem_Icc.mp w.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hp : (p.val : ℝ) + 1 = ((p.val + 1 : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨u, hu⟩ : ∃ u : W(s), u = Sₐ(x jet(χ, z, p)) := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : W(s), y = Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, p)))) := ⟨_, rfl⟩
  rw [← hydef]
  have hy : y = Aφ(φ) u - lineMellin (χ z.val.1) φ z.val.2.2 • u := by
    rw [hydef, hu]; exact lineCapHigh_output_top a hα hs hs3 φ χ x f hb z p htop
  have hq : (Θ₀).mkQ y = 0 := by
    rw [hydef]; exact (Submodule.Quotient.mk_eq_zero _).mpr ((Θ₀).starProjection_apply_mem _)
  have hH : ∀ j < p.val + 1, ∀ t : ℝ, HasDerivAt (fun t ↦ trk(y, χ z.val.1, j, t))
      (trk(y, χ z.val.1, j + 1, t)) t := by
    intro j hj t
    refine lineCapHigh_trk_hasDerivAt j ?_ _ y t
    have : (j : ℝ) ≤ p.val := by exact_mod_cast Nat.lt_succ_iff.mp hj
    linarith
  have h0 : ∀ j < p.val + 1, trk(y, χ z.val.1, j, z.val.2.2) = 0 := by
    intro j hj
    have hj' : j < jetCount(χ, z) := htop ▸ hj
    have h := lineCapHigh_jet_trk a hα hs χ x f hb jet(χ, z, (⟨j, hj'⟩ : Fin _)) y
    rw [hq, map_zero, mul_zero] at h
    exact h
  have h1 : trk(y, χ z.val.1, 0, z'.val.2.2) = 0 := by
    have hj' : 0 < jetCount(χ, z') := stripSpacing_zero_lt_multiplicity_boundary (χ z'.val.1)
      le_rfl (Or.inr (hzb z')) hs z'.property.2
    have h := lineCapHigh_jet_trk a hα hs χ x f hb jet(χ, z', (⟨0, hj'⟩ : Fin _)) y
    rw [hq, map_zero, mul_zero] at h
    rw [← hsame]
    exact h
  have hhol' (t t' : ℝ) : ‖trk(y, χ z.val.1, p.val + 1, t) - trk(y, χ z.val.1, p.val + 1, t')‖ ≤
      ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K) * |t - t'| ^ β :=
    lineCapHigh_trk_holder (p.val + 1) (by push_cast; linarith) _ y hK hhol t t'
  have hγne : z'.val.2.2 ≠ z.val.2.2 := fun h ↦
    hne (Subtype.ext (Prod.ext hsame (Prod.ext ((hzb z').trans (hzb z).symm) h)))
  have hR := lineCapHigh_rolle (n := p.val + 1) (by omega)
    (H := fun j t ↦ trk(y, χ z.val.1, j, t)) hH hγne h0 h1
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hβ hhol'
  -- The value of the derivative of order `n` at `γ`.
  have hval : trk(y, χ z.val.1, p.val + 1, z.val.2.2) = ((p.val + 1 : ℕ) : ℂ) *
      Complex.I ^ p.val * deriv (lineMellin (χ z.val.1) φ) z.val.2.2 := by
    obtain ⟨r, hr⟩ := lineCapHigh_trk_riesz (F := F) (s := s) (p.val + 1) (by push_cast; linarith)
      (χ z.val.1) z.val.2.2
    rw [← (hr y).2, hy, inner_sub_right, inner_smul_right, (hr _).2, (hr _).2,
      lineCapHigh_trk_conv hI hs₀ hs3 φ _ _ (p.val + 1) (by push_cast; linarith),
      Finset.sum_range_succ, Finset.sum_eq_single p.val]
    · have hl := lineCapHigh_trk_lift a hα hs χ x f hb z p jet(χ, z, p) p.val le_rfl
      change trk(Sₐ(x jet(χ, z, p)), χ z.val.1, p.val, z.val.2.2) = _ at hl
      rw [← hu, ite_eq_left ⟨rfl, rfl, rfl⟩] at hl
      rw [hl, Nat.choose_succ_self_right, Nat.choose_self, Nat.add_sub_cancel_left,
        Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one]
      push_cast
      ring
    · intro i hi hip
      have hi' : i ≤ p.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hl := lineCapHigh_trk_lift a hα hs χ x f hb z p jet(χ, z, p) i hi'
      change trk(Sₐ(x jet(χ, z, p)), χ z.val.1, i, z.val.2.2) = _ at hl
      rw [← hu, ite_eq_right (fun h ↦ hip h.2.2)] at hl
      rw [hl, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  rw [hval, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
    Complex.norm_natCast] at hR
  exact hR

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets kept at width zero, #7406). A zero of order
`n ≤ c_s` keeps `n` jets. -/
private theorem lineCapHigh_jetCount (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (z : zeros(χ, a)) {n : ℕ} (hn : order(χ, a, z.val) = (n : WithTop ℤ))
    (hnc : n ≤ Nat.ceil ((s - 1) / 2)) : jetCount(χ, z) = n := by
  have hzb : z.val.2.1 = 0 := by
    have h := mem_Icc.mp z.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hN : (order(χ, a, z.val)).untop₀.toNat = n := by
    rw [hn]; rfl
  rw [spectralStripMultiplicity_boundary le_rfl (Or.inr hzb), spectralBoundaryMultiplicity, hN]
  exact min_eq_left hnc

set_option maxHeartbeats 1000000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (below the cap, #7406). The core of
`lineSob_belowCap_spacing_high`, at the literal width zero and `5 < s ≤ 9`, with the exponent
`θ = (s + 1 - 2 c_s)/4`: at a simple zero the block is rank one and `stripSpacing_line_core`
applies; at a zero of order `n ∈ {2, 3}` (`n < c_s`), `lineCapHigh_belowCap_step` with the row of
the top jet tested on the profile `τ` (`n = 2`) or `τ² - m₂/m₀` (`n = 3`), which the lower jets do
not see. -/
private theorem lineCapHigh_belowCap_core (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (hs5 : 5 < s) (hs9 : s ≤ 9) (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ C : ℝ, ∀ z z' : zeros(χ, a), z'.val.1 = z.val.1 → z' ≠ z →
      order(χ, a, z.val) < ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) →
      lineDeriv(φ, χ, z) ≤
        C * |z'.val.2.2 - z.val.2.2| ^ ((s + 1 - 2 * (Nat.ceil ((s - 1) / 2) : ℝ)) / 4) := by
  classical
  obtain ⟨hc34, hcl, hcu⟩ := lineCapHigh_ceil hs5 hs9
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = Nat.ceil ((s - 1) / 2) := ⟨_, rfl⟩
  rw [← hcdef] at hc34 hcl hcu ⊢
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (s + 1 - 2 * (c : ℝ)) / 4 := ⟨_, rfl⟩
  rw [← hθdef]
  have hθ0 : 0 < θ := by rw [hθdef]; linarith
  have hθ1 : θ ≤ 1 / 2 := by rw [hθdef]; linarith
  have hc3 : (3 : ℝ) ≤ c := by rcases hc34 with h | h <;> rw [h] <;> norm_num
  obtain ⟨B₀, hB₀⟩ := hbdd
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max B₀ 0 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact le_max_right _ _
  have hcF : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  -- Simple zeros: `stripSpacing_line_core`.
  obtain ⟨K₁, hK₁, hhol₁⟩ := stripSpacing_line_holder (s := s) hθ0.le (by linarith)
    (by linarith)
  obtain ⟨CS, hCS⟩ := stripSpacing_line_core a hα hI hs₀ rfl (by linarith) φ χ x f hb B K₁ θ hK₁
    hθ0.le hhol₁
  -- Double zeros: the row tested on the profile `τ`.
  obtain ⟨K₂, hK₂, hhol₂⟩ := lineCapHigh_moment_holder (s := s) 2 (by norm_num) hθ0.le
    (by linarith) (by rw [hθdef]; push_cast; linarith)
  obtain ⟨lam₂, hlam₂⟩ : ∃ l : ℝ, l = (lineTwoScalar F : ℝ) *
      ∫ τ : ℝ, (0 + 1 * τ + 0 * τ ^ 2) * τ ^ 1 * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := ⟨_, rfl⟩
  have hlam₂' : ∫ τ : ℝ, (0 + 1 * τ + 0 * τ ^ 2) * τ ^ 1 * ((1 + τ ^ 2) ^ (s / 2))⁻¹ =
      ∫ τ : ℝ, τ ^ (2 * 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
    congr 1; funext τ; ring
  have hlam₂pos : 0 < lam₂ := by
    rw [hlam₂, hlam₂']
    exact mul_pos hcF (lineCapHigh_mom_pos 1 (by push_cast; linarith))
  -- Triple zeros (only at `c = 4`): the row tested on the profile `τ² - m₂/m₀`.
  obtain ⟨m₀, hm₀⟩ : ∃ m : ℝ, m = ∫ τ : ℝ, τ ^ (2 * 0) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m : ℝ, m = ∫ τ : ℝ, τ ^ (2 * 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := ⟨_, rfl⟩
  obtain ⟨m₄, hm₄⟩ : ∃ m : ℝ, m = ∫ τ : ℝ, τ ^ (2 * 2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := ⟨_, rfl⟩
  have hm₀pos : 0 < m₀ := by rw [hm₀]; exact lineCapHigh_mom_pos 0 (by push_cast; linarith)
  have hcs : m₂ ^ 2 < m₀ * m₄ := by rw [hm₀, hm₂, hm₄]; exact lineCapHigh_mom_cs hs5
  obtain ⟨lam₃, hlam₃⟩ : ∃ l : ℝ, l = (lineTwoScalar F : ℝ) *
      ∫ τ : ℝ, (-(m₂ / m₀) + 0 * τ + 1 * τ ^ 2) * τ ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := ⟨_, rfl⟩
  have hlam₃' : ∫ τ : ℝ, (-(m₂ / m₀) + 0 * τ + 1 * τ ^ 2) * τ ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹ =
      -(m₂ / m₀) * m₂ + m₄ := by
    rw [show (2 : ℕ) = 2 * 1 from rfl, lineCapHigh_poly_even _ _ _ 1 (by push_cast; linarith),
      ← hm₂, ← hm₄]
    ring
  have hlam₃pos : 0 < lam₃ := by
    rw [hlam₃, hlam₃']
    refine mul_pos hcF ?_
    rw [neg_mul, ← sub_eq_neg_add, sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hm₀pos, ← sq,
      mul_comm]
    exact hcs
  obtain ⟨K₃, hK₃, hhol₃⟩ : ∃ K : ℝ, 0 ≤ K ∧ (c = 4 → ∀ δ : ℝ, ∫ τ : ℝ, τ ^ (2 * 3) *
      ‖Complex.exp (((δ : ℂ) * Complex.I) * (τ : ℂ)) - 1‖ ^ 2 *
        (intervalSobolevDensity (-0) 0 s τ)⁻¹ ≤ K * |δ| ^ (2 * θ)) := by
    by_cases hc4 : c = 4
    · obtain ⟨K, hK, h⟩ := lineCapHigh_moment_holder (s := s) 3 (by norm_num) hθ0.le
        (by linarith) (by rw [hθdef]; rw [hc4] at hcl ⊢; push_cast at hcl ⊢; linarith)
      exact ⟨K, hK, fun _ ↦ h⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hc4⟩
  -- The constants.
  obtain ⟨S₂, hS₂⟩ : ∃ S : ℝ, S = B * Real.sqrt ((lineTwoScalar F : ℝ) *
      ∫ τ : ℝ, (0 + 1 * τ + 0 * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹) / lam₂ *
        Real.sqrt ((lineTwoScalar F : ℝ) * K₂) := ⟨_, rfl⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S : ℝ, S = B * Real.sqrt ((lineTwoScalar F : ℝ) *
      ∫ τ : ℝ, (-(m₂ / m₀) + 0 * τ + 1 * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹) / lam₃ *
        Real.sqrt ((lineTwoScalar F : ℝ) * K₃) := ⟨_, rfl⟩
  have hS₂0 : 0 ≤ S₂ := by rw [hS₂]; positivity
  have hS₃0 : 0 ≤ S₃ := by rw [hS₃]; positivity
  refine ⟨max CS 0 + S₂ + S₃, fun z z' hsame hne hlt ↦ ?_⟩
  have hT : traceNorm (geometricBlock(φ, χ, x, f, z)) ≤ B := by
    have h := hB₀ ⟨{z}, rfl⟩
    simp only [Finset.sum_singleton] at h
    rw [hBdef]
    exact h.trans (le_max_left _ _)
  have hzb (w : zeros(χ, a)) : w.val.2.1 = 0 := by
    have h := mem_Icc.mp w.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hne' : z'.val.2.2 ≠ z.val.2.2 := fun h ↦
    hne (Subtype.ext (Prod.ext hsame (Prod.ext ((hzb z').trans (hzb z).symm) h)))
  have hh : 0 ≤ |z'.val.2.2 - z.val.2.2| ^ θ := Real.rpow_nonneg (abs_nonneg _) θ
  show ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤ _
  -- The order `n` of `z`.
  obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp (lineTwo_order_ne_top (χ z.val.1)
    (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I))
  have h0 := z.property.2
  rw [← hN] at h0 hlt
  have hN0 : (0 : ℤ) < N := WithTop.coe_lt_coe.mp h0
  have hNc : N < (c : ℤ) := by exact_mod_cast WithTop.coe_lt_coe.mp hlt
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n := ⟨N.toNat, (Int.toNat_of_nonneg hN0.le).symm⟩
  have hn1 : 1 ≤ n := by omega
  have hnc : n < c := by omega
  have hcount : jetCount(χ, z) = n :=
    lineCapHigh_jetCount a χ z (by rw [← hN]; norm_cast) (by rw [← hcdef]; omega)
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
  · -- A simple zero: the block is rank one, `stripSpacing_line_core`.
    obtain ⟨m₀', hm₀'⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨m₀'', hm₀''⟩ : ∃ m : Fin (jetCount(χ, z')), m.val = 0 :=
      ⟨⟨0, stripSpacing_zero_lt_multiplicity_boundary (χ z'.val.1) le_rfl (Or.inr (hzb z')) hs
        z'.property.2⟩, rfl⟩
    have hout := lineCapHigh_output_top a hα hs (by linarith) φ χ x f hb z m₀' (by omega)
    have hsum : geometricBlock(φ, χ, x, f, z) =
        (⟨((f jet(χ, z, m₀')).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀'))))),
          smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _) := by
      refine Finset.sum_eq_single m₀' (fun m _ hm ↦ absurd (Fin.ext ?_) hm) (by simp)
      have := m.isLt
      omega
    rw [hsum, traceNorm_smulRight, hout] at hT
    have h := hCS jet(χ, z, m₀') jet(χ, z', m₀'') hsame hm₀' hm₀'' hne' hT
    refine h.trans ?_
    calc CS * |z'.val.2.2 - z.val.2.2| ^ θ ≤ max CS 0 * |z'.val.2.2 - z.val.2.2| ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hh
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hh
  · -- A double zero: Rolle at the jet of order one.
    obtain ⟨p, hp⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    have hstep := lineCapHigh_belowCap_step a hα hs (by linarith) φ χ x f hb z z' hsame hne p
      (by omega) (by rw [hp]; push_cast; linarith) hK₂ hθ0.le (by rw [hp]; exact hhol₂)
    have hrow := lineCapHigh_row a hα hs hs5 φ χ x f hb z p 0 1 0
      (fun m hm ↦ by
        have hm0 : m.val = 0 := by have := m.isLt; have := Fin.val_ne_of_ne hm; omega
        rw [hm0]
        exact lineCapHigh_poly_lin 1 (by norm_num))
      (by rw [hp, hlam₂']; exact (lineCapHigh_mom_pos 1 (by push_cast; linarith)).ne') hT
    have e₂ : (lineTwoScalar F : ℝ) * ∫ τ : ℝ, (0 + 1 * τ + 0 * τ ^ 2) * τ ^ p.val *
        ((1 + τ ^ 2) ^ (s / 2))⁻¹ = lam₂ := by rw [hp, hlam₂]
    rw [e₂, abs_of_pos hlam₂pos] at hrow
    have hy : ‖Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, p))))‖ ≤ B * Real.sqrt ((lineTwoScalar F : ℝ) *
        ∫ τ : ℝ, (0 + 1 * τ + 0 * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹) / lam₂ := by
      rw [le_div_iff₀ hlam₂pos]; exact hrow
    have h2 : ((p.val + 1 : ℕ) : ℝ) = 2 := by rw [hp]; norm_num
    rw [h2] at hstep
    have hK₂' : 0 ≤ Real.sqrt ((lineTwoScalar F : ℝ) * K₂) := Real.sqrt_nonneg _
    have hmain : ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤
        S₂ * |z'.val.2.2 - z.val.2.2| ^ θ := by
      rw [hS₂]
      nlinarith [mul_le_mul_of_nonneg_right hy (mul_nonneg hK₂' hh)]
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hh)
    linarith [le_max_right CS 0]
  · -- A triple zero (`c = 4`): Rolle at the jet of order two.
    have hc4 : c = 4 := by omega
    obtain ⟨p, hp⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
    have hstep := lineCapHigh_belowCap_step a hα hs (by linarith) φ χ x f hb z z' hsame hne p
      (by omega) (by rw [hp]; rw [hc4] at hcl; push_cast at hcl ⊢; linarith) hK₃ hθ0.le
      (by rw [hp]; exact hhol₃ hc4)
    have hrow := lineCapHigh_row a hα hs hs5 φ χ x f hb z p (-(m₂ / m₀)) 0 1
      (fun m hm ↦ by
        have hm2 : m.val ≠ 2 := fun h ↦ hm (Fin.ext (h.trans hp.symm))
        have hm3 : m.val < 3 := by have := m.isLt; omega
        rcases (by omega : m.val = 0 ∨ m.val = 1) with h | h
        · rw [h]
          show ∫ τ : ℝ, (-(m₂ / m₀) + 0 * τ + 1 * τ ^ 2) * τ ^ (2 * 0) *
            ((1 + τ ^ 2) ^ (s / 2))⁻¹ = 0
          rw [lineCapHigh_poly_even _ _ _ 0 (by push_cast; linarith), ← hm₀]
          rw [show 2 * (0 + 1) = 2 * 1 from rfl, ← hm₂]
          field_simp
          ring
        · rw [h]
          exact lineCapHigh_poly_odd _ _ (by decide))
      (by rw [hp, hlam₃']; rw [hlam₃, hlam₃'] at hlam₃pos
          exact (pos_of_mul_pos_right hlam₃pos hcF.le).ne') hT
    have e₃ : (lineTwoScalar F : ℝ) * ∫ τ : ℝ, (-(m₂ / m₀) + 0 * τ + 1 * τ ^ 2) * τ ^ p.val *
        ((1 + τ ^ 2) ^ (s / 2))⁻¹ = lam₃ := by rw [hp, hlam₃]
    rw [e₃, abs_of_pos hlam₃pos] at hrow
    have hy : ‖Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, p))))‖ ≤ B * Real.sqrt ((lineTwoScalar F : ℝ) *
        ∫ τ : ℝ, (-(m₂ / m₀) + 0 * τ + 1 * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹) / lam₃ := by
      rw [le_div_iff₀ hlam₃pos]; exact hrow
    have h3 : ((p.val + 1 : ℕ) : ℝ) = 3 := by rw [hp]; norm_num
    rw [h3] at hstep
    have hK₃' : 0 ≤ Real.sqrt ((lineTwoScalar F : ℝ) * K₃) := Real.sqrt_nonneg _
    have hmain : ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤
        S₃ * |z'.val.2.2 - z.val.2.2| ^ θ := by
      rw [hS₃]
      nlinarith [mul_le_mul_of_nonneg_right hy (mul_nonneg hK₃' hh),
        norm_nonneg (deriv (lineMellin (χ z.val.1) φ) z.val.2.2)]
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hh)
    linarith [le_max_right CS 0]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the transforms on the line, #7406). The moment of
order zero is the transform. -/
private theorem lineCapHigh_trk_zero (ψ : PontryaginDual C𝔽) (v : W(s)) (t : ℝ) :
    trk(v, ψ, 0, t) = tr(v, ψ, t) := by
  simp only [pow_zero, one_mul]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets kept at width zero, #7406). A zero of
order at least `c_s` keeps `c_s` jets. -/
private theorem lineCapHigh_jetCount_cap (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (z : zeros(χ, a))
    (h : ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z.val)) :
    jetCount(χ, z) = Nat.ceil ((s - 1) / 2) := by
  have hzb : z.val.2.1 = 0 := by
    have h := mem_Icc.mp z.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp (lineTwo_order_ne_top (χ z.val.1)
    (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I))
  rw [← hN] at h
  have h' : ((Nat.ceil ((s - 1) / 2) : ℕ) : ℤ) ≤ N := by exact_mod_cast h
  rw [spectralStripMultiplicity_boundary le_rfl (Or.inr hzb), spectralBoundaryMultiplicity, ← hN,
    WithTop.untop₀_coe]
  exact min_eq_right (by omega)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a jet of order zero, #7406). Splitting
off the terms of orders zero and one of `∑ₘ (-i)^m D_m G_m`. -/
private theorem lineCapHigh_sum_split {n : ℕ} (m₀ m₁ : Fin n) (hm₀ : m₀.val = 0)
    (hm₁ : m₁.val = 1) (D : ℕ → ℂ) (G : Fin n → ℂ) :
    ∑ m : Fin n, (-Complex.I) ^ m.val * D m.val * G m =
      D 0 * G m₀ - Complex.I * D 1 * G m₁ +
        ∑ m : Fin n, if 2 ≤ m.val then D m.val * ((-Complex.I) ^ m.val * G m) else 0 := by
  have hpt (m : Fin n) : (-Complex.I) ^ m.val * D m.val * G m =
      (if m = m₀ then D 0 * G m₀ else 0) + (if m = m₁ then -(Complex.I * D 1 * G m₁) else 0) +
        (if 2 ≤ m.val then D m.val * ((-Complex.I) ^ m.val * G m) else 0) := by
    by_cases h0 : m = m₀
    · subst h0
      rw [ite_eq_left rfl, ite_eq_right (fun h ↦ by have := congrArg Fin.val h; omega),
        ite_eq_right (by omega), hm₀, pow_zero]
      ring
    · by_cases h1 : m = m₁
      · subst h1
        rw [ite_eq_right h0, ite_eq_left rfl, ite_eq_right (by omega), hm₁, pow_one]
        ring
      · have h2 : 2 ≤ m.val := by
          have a0 : m.val ≠ 0 := fun h ↦ h0 (Fin.ext (h.trans hm₀.symm))
          have a1 : m.val ≠ 1 := fun h ↦ h1 (Fin.ext (h.trans hm₁.symm))
          omega
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
        ring
  rw [Finset.sum_congr rfl fun m _ ↦ hpt m, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ m₀, Finset.sum_ite_eq' Finset.univ m₁, ite_eq_left
    (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  ring

set_option maxHeartbeats 1000000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The exact form of the
transform of the output of the jet `(z, 0)`, at any `t`: with `F_k` the transforms of the lifts
of the jets `(z, k)`,
`F_y(t) = M'(γ) ((t - γ) F₀(t) + i F₁(t)) + (M(t) - M(γ) - (t - γ) M'(γ)) F₀(t)
  - ∑_{k ≥ 2} M^{(k)}(γ) (-i)^k F_k(t)`.
Equivalently, with `F̃_k = (-i)^k F_k` and the Taylor remainder `R_c` of order `c`,
`F_y(t) = M'(γ) Δ + ∑_{2 ≤ k < c} M^{(k)}(γ) ((t - γ)^k/k! F₀(t) - F̃_k(t)) + R_c F₀(t)`, `Δ` the
Hermite defect (the form of the scope note on #7406). From `lineCapHigh_output` at `p = 0`.
Reconstruction: The paper does not state this; it is the midpoint expansion of the scope note on
#7406 (§3.1), exact. -/
private theorem lineCapHigh_midpoint (hs3 : 3 < s) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (z : zeros(χ, a)) (m₀ m₁ : Fin (jetCount(χ, z))) (hm₀ : m₀.val = 0) (hm₁ : m₁.val = 1)
    (t : ℝ) :
    tr(Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, m₀)))), χ z.val.1, t) =
      deriv (lineMellin (χ z.val.1) φ) z.val.2.2 *
          (((t - z.val.2.2 : ℝ) : ℂ) * tr(Sₐ(x jet(χ, z, m₀)), χ z.val.1, t) +
            Complex.I * tr(Sₐ(x jet(χ, z, m₁)), χ z.val.1, t)) +
        (lineMellin (χ z.val.1) φ t - lineMellin (χ z.val.1) φ z.val.2.2 -
          ((t - z.val.2.2 : ℝ) : ℂ) * deriv (lineMellin (χ z.val.1) φ) z.val.2.2) *
            tr(Sₐ(x jet(χ, z, m₀)), χ z.val.1, t) -
        ∑ m : Fin (jetCount(χ, z)), if 2 ≤ m.val then
          iteratedDeriv m.val (lineMellin (χ z.val.1) φ) z.val.2.2 *
            ((-Complex.I) ^ m.val * tr(Sₐ(x jet(χ, z, m)), χ z.val.1, t)) else 0 := by
  have hout := lineCapHigh_output a hα hs hs3 φ χ x f hb z m₀
  obtain ⟨r, hr⟩ := lineCapHigh_trk_riesz (F := F) (s := s) 0 (by push_cast; linarith)
    (χ z.val.1) t
  have hr' (v : W(s)) : ⟪r, v⟫_ℂ = tr(v, χ z.val.1, t) := by
    rw [(hr v).2, lineCapHigh_trk_zero]
  have hA : tr(Aφ(φ) (Sₐ(x jet(χ, z, m₀))), χ z.val.1, t) =
      lineMellin (χ z.val.1) φ t * tr(Sₐ(x jet(χ, z, m₀)), χ z.val.1, t) := by
    rw [← lineCapHigh_trk_zero, lineCapHigh_trk_conv hI hs₀ hs3 φ _ _ 0 (by push_cast; linarith)]
    simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      iteratedDeriv_zero, one_mul, lineCapHigh_trk_zero]
    ring
  have hc (m : Fin (jetCount(χ, z))) : (if m₀.val ≤ m.val then (m.val.choose m₀.val : ℂ) *
      (-Complex.I) ^ (m.val - m₀.val) *
        iteratedDeriv (m.val - m₀.val) (lineMellin (χ z.val.1) φ) z.val.2.2 else 0) =
      (-Complex.I) ^ m.val * iteratedDeriv m.val (lineMellin (χ z.val.1) φ) z.val.2.2 := by
    rw [hm₀]; simp
  rw [← hr', hout, inner_sub_right, inner_sum, hr', hA]
  simp only [inner_smul_right]
  simp only [hr', hc]
  -- Split off the terms of orders zero and one.
  have hsplit := lineCapHigh_sum_split m₀ m₁ hm₀ hm₁
    (fun k ↦ iteratedDeriv k (lineMellin (χ z.val.1) φ) z.val.2.2)
    (fun m ↦ tr(Sₐ(x jet(χ, z, m)), χ z.val.1, t))
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hsplit
  rw [hsplit]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cap pairs, #7406). The core of
`lineCap_multiplePair_spacing_high`, at the literal width zero and `5 < s ≤ 9`, for any exponent
`0 < θ ≤ 1`. By `lineCapHigh_midpoint` at the midpoint `m`, `M'(γ) Δ` is the transform of the
output `y` minus `R₁ F₀(m)` plus the terms `k ≥ 2`; the transform of `y` vanishes to order `c_s`
at `γ` with a Hölder derivative of order `c_s - 1`, so it is `O(‖y‖ |γ' - γ|^{c_s - 1})`; the row of
the jet `(z, 0)` tested on the profile `1 - (m₂/m₄) τ²` bounds `‖y‖`; `|R₁| ≤ B₂ η²`; B1 bounds
`|Δ|` below and `|F₀(m)|` above, and `LineCapHigherJetBound` bounds the terms `k ≥ 2` by
`O(|γ' - γ|²)`. So `|M'(γ)| ≤ C |γ' - γ|` for gaps at most `2 η₀`, and `|M'| ≤ B₁` beyond. -/
private theorem lineCapHigh_pair_core (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (hs5 : 5 < s) (hs9 : s ≤ 9) (hdef : LineCapHermiteDefect a hα hs χ x)
    (hjet : LineCapHigherJetBound a hα hs χ x) (hbdd : blocksBdd(φ, χ, x, f)) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ C : ℝ, ∀ z z' : zeros(χ, a), z'.val.1 = z.val.1 → z' ≠ z →
      ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z.val) →
      ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z'.val) →
      (∀ w : zeros(χ, a), w.val.1 = z.val.1 → w ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ |w.val.2.2 - z.val.2.2|) →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ θ := by
  classical
  obtain ⟨hc34, hcl, hcu⟩ := lineCapHigh_ceil hs5 hs9
  have hc3 : 3 ≤ Nat.ceil ((s - 1) / 2) := by omega
  have hc4 : Nat.ceil ((s - 1) / 2) ≤ 4 := by omega
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (s + 1 - 2 * (Nat.ceil ((s - 1) / 2) : ℝ)) / 4 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβdef]; linarith
  have hβ1 : β ≤ 1 := by rw [hβdef]; linarith
  obtain ⟨c₁, η₀, hc₁, hη₀, hdef⟩ := hdef
  obtain ⟨C₂, η₀', hη₀', hjet⟩ := hjet
  obtain ⟨η₁, hη₁def⟩ : ∃ η : ℝ, η = min η₀ η₀' := ⟨_, rfl⟩
  have hη₁ : 0 < η₁ := by rw [hη₁def]; exact lt_min hη₀ hη₀'
  have hη₁₀ : η₁ ≤ η₀ := by rw [hη₁def]; exact min_le_left _ _
  have hη₁₀' : η₁ ≤ η₀' := by rw [hη₁def]; exact min_le_right _ _
  obtain ⟨B₀, hB₀⟩ := hbdd
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max B₀ 0 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact le_max_right _ _
  obtain ⟨B₁, B₂, hB₁, hB₂, hM⟩ := lineMid_mellin_bounds φ
  have hcF : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  -- Bounds on the derivatives of order at most three of `M`.
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ, Bs = ∑ k ∈ Finset.range 4, ∫ g, ‖φ.val g‖ * |L g| ^ k ∂μ𝔽 :=
    ⟨_, rfl⟩
  have hBs0 : 0 ≤ Bs := by
    rw [hBs]; exact Finset.sum_nonneg fun k _ ↦ integral_nonneg fun g ↦ by positivity
  have hMk (ψ : PontryaginDual C𝔽) (k : ℕ) (hk : k < 4) (t : ℝ) :
      ‖iteratedDeriv k (lineMellin ψ φ) t‖ ≤ Bs := by
    refine ((lineCapHigh_mellin φ ψ).2 k t).trans ?_
    rw [hBs]
    exact Finset.single_le_sum (f := fun k ↦ ∫ g, ‖φ.val g‖ * |L g| ^ k ∂μ𝔽)
      (fun k _ ↦ integral_nonneg fun g ↦ by positivity) (Finset.mem_range.mpr hk)
  -- The Hölder bound of the moment of order `c - 1`.
  obtain ⟨K, hK, hhol⟩ := lineCapHigh_moment_holder (s := s) (Nat.ceil ((s - 1) / 2) - 1)
    (by omega) hβ0.le hβ1 (by
      rw [hβdef, Nat.cast_sub (by omega)]; push_cast; linarith)
  -- The row of the jet of order zero, tested on the profile `1 - (m₂/m₄) τ²`.
  obtain ⟨m₀, hm₀⟩ : ∃ m : ℝ, m = ∫ τ : ℝ, τ ^ (2 * 0) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m : ℝ, m = ∫ τ : ℝ, τ ^ (2 * 1) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := ⟨_, rfl⟩
  obtain ⟨m₄, hm₄⟩ : ∃ m : ℝ, m = ∫ τ : ℝ, τ ^ (2 * 2) * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := ⟨_, rfl⟩
  have hm₄pos : 0 < m₄ := by rw [hm₄]; exact lineCapHigh_mom_pos 2 (by push_cast; linarith)
  have hcs : m₂ ^ 2 < m₀ * m₄ := by rw [hm₀, hm₂, hm₄]; exact lineCapHigh_mom_cs hs5
  have hlam' : ∫ τ : ℝ, (1 + 0 * τ + -(m₂ / m₄) * τ ^ 2) * τ ^ (2 * 0) *
      ((1 + τ ^ 2) ^ (s / 2))⁻¹ = m₀ - m₂ ^ 2 / m₄ := by
    rw [lineCapHigh_poly_even _ _ _ 0 (by push_cast; linarith), ← hm₀,
      show 2 * (0 + 1) = 2 * 1 from rfl, ← hm₂]
    ring
  have hlampos : 0 < m₀ - m₂ ^ 2 / m₄ := by
    rw [sub_pos, div_lt_iff₀ hm₄pos]; exact hcs
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = (lineTwoScalar F : ℝ) * (m₀ - m₂ ^ 2 / m₄) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; exact mul_pos hcF hlampos
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = B * Real.sqrt ((lineTwoScalar F : ℝ) *
      ∫ τ : ℝ, (1 + 0 * τ + -(m₂ / m₄) * τ ^ 2) ^ 2 * ((1 + τ ^ 2) ^ (s / 2))⁻¹) / lam :=
    ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  -- The constants.
  obtain ⟨E₁, hE₁⟩ : ∃ E : ℝ, E = 16 * Bs * max C₂ 0 * (1 + 2 * η₁) ^ 4 := ⟨_, rfl⟩
  have hE₁0 : 0 ≤ E₁ := by rw [hE₁]; positivity
  obtain ⟨E₂, hE₂⟩ : ∃ E : ℝ, E = Y * Real.sqrt ((lineTwoScalar F : ℝ) * K) * η₁ ^ β *
      η₁ ^ (Nat.ceil ((s - 1) / 2) - 3) + E₁ + B₂ / c₁ := ⟨_, rfl⟩
  have hE₂0 : 0 ≤ E₂ := by rw [hE₂]; positivity
  refine ⟨(0 + E₂ * c₁ * η₁ ^ (1 - θ) / c₁) / (2 * c₁) + B₁ / (2 * η₁) ^ θ,
    fun z z' hsame hne h2 h2' hnear ↦ ?_⟩
  have hT : traceNorm (geometricBlock(φ, χ, x, f, z)) ≤ B := by
    have h := hB₀ ⟨{z}, rfl⟩
    simp only [Finset.sum_singleton] at h
    rw [hBdef]
    exact h.trans (le_max_left _ _)
  have hzb (w : zeros(χ, a)) : w.val.2.1 = 0 := by
    have h := mem_Icc.mp w.property.1
    exact le_antisymm (by linarith [h.2]) (by linarith [h.1])
  have hγne : z'.val.2.2 ≠ z.val.2.2 := fun h ↦
    hne (Subtype.ext (Prod.ext hsame (Prod.ext ((hzb z').trans (hzb z).symm) h)))
  obtain ⟨hMd, hM1, hM2⟩ := hM (χ z.val.1)
  show ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤ _
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = |z'.val.2.2 - z.val.2.2| := ⟨_, rfl⟩
  rw [← hhdef]
  have hh : 0 < h := by rw [hhdef]; exact abs_pos.mpr (sub_ne_zero.mpr hγne)
  have hC1 : 0 ≤ (0 + E₂ * c₁ * η₁ ^ (1 - θ) / c₁) / (2 * c₁) := by positivity
  have hC2 : 0 ≤ B₁ / (2 * η₁) ^ θ := by positivity
  have hhθ : 0 ≤ h ^ θ := Real.rpow_nonneg hh.le θ
  by_cases hfar : 2 * η₁ < h
  · have hfar' : B₁ ≤ B₁ / (2 * η₁) ^ θ * h ^ θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfar.le hθ0.le) hB₁
    calc ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤ B₁ := hM1 _
      _ ≤ B₁ / (2 * η₁) ^ θ * h ^ θ := hfar'
      _ ≤ _ := by rw [add_mul]; linarith [mul_nonneg hC1 hhθ]
  push Not at hfar
  -- The jets of `z`.
  have hcount : jetCount(χ, z) = Nat.ceil ((s - 1) / 2) := lineCapHigh_jetCount_cap a χ z h2
  obtain ⟨n₀, hn₀⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ m : Fin (jetCount(χ, z)), m.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  -- B1 and the bound on the higher lifts.
  obtain ⟨hD1, hD2⟩ := hdef z z' hsame hne h2 h2' hnear (by rw [← hhdef]; linarith) n₀ n₁ hn₀ hn₁
  have hJ (m : Fin (jetCount(χ, z))) (hm : 2 ≤ m.val) :=
    hjet z z' hsame hne h2 h2' hnear (by rw [← hhdef]; linarith) m hm
  -- The output of the jet of order zero and its transform at the midpoint.
  obtain ⟨y, hydef⟩ : ∃ y : W(s), y = Gₐ (Aφ(φ) (Sₐ(x jet(χ, z, n₀)))) := ⟨_, rfl⟩
  have hq : (Θ₀).mkQ y = 0 := by
    rw [hydef]; exact (Submodule.Quotient.mk_eq_zero _).mpr ((Θ₀).starProjection_apply_mem _)
  have hmid := lineCapHigh_midpoint a hα hs (by linarith) φ χ x f hb z n₀ n₁ hn₀ hn₁
    ((z.val.2.2 + z'.val.2.2) / 2)
  rw [← hydef] at hmid
  -- The transform of `y` vanishes to order `c` at `γ`, with a Hölder derivative of order `c - 1`.
  have hHd : ∀ j < Nat.ceil ((s - 1) / 2) - 1, ∀ t : ℝ, HasDerivAt
      (fun t ↦ trk(y, χ z.val.1, j, t)) (trk(y, χ z.val.1, j + 1, t)) t := by
    intro j hj t
    refine lineCapHigh_trk_hasDerivAt j ?_ _ y t
    have : (j : ℝ) + 2 ≤ Nat.ceil ((s - 1) / 2) := by exact_mod_cast (by omega : j + 2 ≤ _)
    linarith
  have hH0 : ∀ j ≤ Nat.ceil ((s - 1) / 2) - 1, trk(y, χ z.val.1, j, z.val.2.2) = 0 := by
    intro j hj
    have hj' : j < jetCount(χ, z) := by omega
    have h := lineCapHigh_jet_trk a hα hs χ x f hb jet(χ, z, (⟨j, hj'⟩ : Fin _)) y
    rw [hq, map_zero, mul_zero] at h
    exact h
  have hHhol (t : ℝ) : ‖trk(y, χ z.val.1, Nat.ceil ((s - 1) / 2) - 1, t) -
      trk(y, χ z.val.1, Nat.ceil ((s - 1) / 2) - 1, z.val.2.2)‖ ≤
      ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K) * |t - z.val.2.2| ^ β :=
    lineCapHigh_trk_holder _ (by rw [Nat.cast_sub (by omega)]; push_cast; linarith) _ y hK
      hhol t z.val.2.2
  have hTay := lineCapHigh_taylor (Nat.ceil ((s - 1) / 2) - 1)
    (H := fun j t ↦ trk(y, χ z.val.1, j, t)) hHd
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hβ0.le hH0 hHhol
    ((z.val.2.2 + z'.val.2.2) / 2)
  simp only [lineCapHigh_trk_zero] at hTay
  have hmγ : |(z.val.2.2 + z'.val.2.2) / 2 - z.val.2.2| = h / 2 := by
    rw [hhdef, show (z.val.2.2 + z'.val.2.2) / 2 - z.val.2.2 = (z'.val.2.2 - z.val.2.2) / 2 by
      ring, abs_div, abs_two]
  rw [hmγ] at hTay
  -- The row bounds `‖y‖`.
  have hrow := lineCapHigh_row a hα hs hs5 φ χ x f hb z n₀ 1 0 (-(m₂ / m₄))
    (fun m hm ↦ by
      have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext (h.trans hn₀.symm))
      have hm4 : m.val < 4 := by have := m.isLt; omega
      rcases (by omega : m.val = 1 ∨ m.val = 2 ∨ m.val = 3) with h | h | h
      · rw [h]; exact lineCapHigh_poly_odd _ _ (by decide)
      · rw [h]
        show ∫ τ : ℝ, (1 + 0 * τ + -(m₂ / m₄) * τ ^ 2) * τ ^ (2 * 1) *
          ((1 + τ ^ 2) ^ (s / 2))⁻¹ = 0
        rw [lineCapHigh_poly_even _ _ _ 1 (by push_cast; linarith), ← hm₂,
          show 2 * (1 + 1) = 2 * 2 from rfl, ← hm₄]
        field_simp
        ring
      · rw [h]; exact lineCapHigh_poly_odd _ _ (by decide))
    (by
      have e : ∫ τ : ℝ, (1 + 0 * τ + -(m₂ / m₄) * τ ^ 2) * τ ^ n₀.val *
          ((1 + τ ^ 2) ^ (s / 2))⁻¹ = m₀ - m₂ ^ 2 / m₄ := by rw [hn₀]; exact hlam'
      rw [e]; exact hlampos.ne') hT
  have e : (lineTwoScalar F : ℝ) * ∫ τ : ℝ, (1 + 0 * τ + -(m₂ / m₄) * τ ^ 2) * τ ^ n₀.val *
      ((1 + τ ^ 2) ^ (s / 2))⁻¹ = lam := by rw [hlam, ← hlam', hn₀]
  rw [e, abs_of_pos hlam0, ← hydef] at hrow
  have hyY : ‖y‖ ≤ Y := by rw [hY, le_div_iff₀ hlam0]; exact hrow
  -- The estimate.
  obtain ⟨mid, hmiddef⟩ : ∃ t : ℝ, t = (z.val.2.2 + z'.val.2.2) / 2 := ⟨_, rfl⟩
  rw [← hmiddef] at hmid hTay hD1 hD2
  have hJ' (m : Fin (jetCount(χ, z))) (hm : 2 ≤ m.val) := hJ m hm
  simp only [← hmiddef] at hJ'
  have hd : mid - z.val.2.2 = (z'.val.2.2 - z.val.2.2) / 2 := by rw [hmiddef]; ring
  have hTaylor : ‖lineMellin (χ z.val.1) φ mid - lineMellin (χ z.val.1) φ z.val.2.2 -
      ((mid - z.val.2.2 : ℝ) : ℂ) * deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ ≤
      B₂ * (h / 2) ^ 2 := by
    have h1 := lineMid_taylor hMd hM2 z.val.2.2 (mid - z.val.2.2)
    rw [add_sub_cancel] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hd, hhdef, div_pow, div_pow, ← sq_abs (z'.val.2.2 - z.val.2.2)]
  have hRest : ‖∑ m : Fin (jetCount(χ, z)), if 2 ≤ m.val then
      iteratedDeriv m.val (lineMellin (χ z.val.1) φ) z.val.2.2 *
        ((-Complex.I) ^ m.val * tr(Sₐ(x jet(χ, z, m)), χ z.val.1, mid)) else 0‖ ≤
      E₁ * (h / 2) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (m : Fin (jetCount(χ, z))) : ‖if 2 ≤ m.val then
        iteratedDeriv m.val (lineMellin (χ z.val.1) φ) z.val.2.2 *
          ((-Complex.I) ^ m.val * tr(Sₐ(x jet(χ, z, m)), χ z.val.1, mid)) else 0‖ ≤
        Bs * max C₂ 0 * (1 + 2 * η₁) ^ 4 * h ^ 2 := by
      by_cases hm : 2 ≤ m.val
      · rw [ite_eq_left hm, norm_mul]
        have hm4 : m.val < 4 := by have := m.isLt; omega
        have hb1 := hMk (χ z.val.1) m.val hm4 z.val.2.2
        have hb2 : ‖(-Complex.I) ^ m.val * tr(Sₐ(x jet(χ, z, m)), χ z.val.1, mid)‖ ≤
            max C₂ 0 * h ^ m.val := by
          refine (hJ' m hm).trans ?_
          rw [← hhdef]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have hpow : h ^ m.val ≤ (1 + 2 * η₁) ^ 4 * h ^ 2 := by
          obtain ⟨k, hk⟩ : ∃ k, m.val = k + 2 := ⟨m.val - 2, by omega⟩
          calc h ^ m.val = h ^ k * h ^ 2 := by rw [hk, pow_add]
            _ ≤ (1 + 2 * η₁) ^ 4 * h ^ 2 := mul_le_mul_of_nonneg_right
                ((pow_le_pow_left₀ hh.le (by linarith) k).trans
                  (pow_le_pow_right₀ (by linarith) (by omega))) (sq_nonneg h)
        calc ‖iteratedDeriv m.val (lineMellin (χ z.val.1) φ) z.val.2.2‖ *
              ‖(-Complex.I) ^ m.val * tr(Sₐ(x jet(χ, z, m)), χ z.val.1, mid)‖
            ≤ Bs * (max C₂ 0 * h ^ m.val) :=
              mul_le_mul hb1 hb2 (norm_nonneg _) hBs0
          _ ≤ Bs * (max C₂ 0 * ((1 + 2 * η₁) ^ 4 * h ^ 2)) := by gcongr
          _ = _ := by ring
      · rw [ite_eq_right hm, norm_zero]; positivity
    calc ∑ m : Fin (jetCount(χ, z)), ‖if 2 ≤ m.val then
          iteratedDeriv m.val (lineMellin (χ z.val.1) φ) z.val.2.2 *
            ((-Complex.I) ^ m.val * tr(Sₐ(x jet(χ, z, m)), χ z.val.1, mid)) else 0‖
        ≤ ∑ _m : Fin (jetCount(χ, z)), Bs * max C₂ 0 * (1 + 2 * η₁) ^ 4 * h ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (jetCount(χ, z) : ℝ) * (Bs * max C₂ 0 * (1 + 2 * η₁) ^ 4 * h ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 4 * (Bs * max C₂ 0 * (1 + 2 * η₁) ^ 4 * h ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hcount]; exact_mod_cast hc4
      _ = E₁ * (h / 2) ^ 2 := by rw [hE₁]; ring
  -- The output at the midpoint.
  have hFy : ‖tr(y, χ z.val.1, mid)‖ ≤
      Y * Real.sqrt ((lineTwoScalar F : ℝ) * K) * η₁ ^ β *
        η₁ ^ (Nat.ceil ((s - 1) / 2) - 3) * (h / 2) ^ 2 := by
    refine hTay.trans ?_
    have hh2 : h / 2 ≤ η₁ := by linarith
    have hp : (h / 2) ^ (Nat.ceil ((s - 1) / 2) - 1) =
        (h / 2) ^ (Nat.ceil ((s - 1) / 2) - 3) * (h / 2) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hp]
    have h1 : (h / 2) ^ β ≤ η₁ ^ β := Real.rpow_le_rpow (by positivity) hh2 hβ0.le
    have h2 : (h / 2) ^ (Nat.ceil ((s - 1) / 2) - 3) ≤ η₁ ^ (Nat.ceil ((s - 1) / 2) - 3) :=
      pow_le_pow_left₀ (by positivity) hh2 _
    have hs : 0 ≤ Real.sqrt ((lineTwoScalar F : ℝ) * K) := Real.sqrt_nonneg _
    calc ‖y‖ * Real.sqrt ((lineTwoScalar F : ℝ) * K) * (h / 2) ^ β *
          ((h / 2) ^ (Nat.ceil ((s - 1) / 2) - 3) * (h / 2) ^ 2)
        ≤ Y * Real.sqrt ((lineTwoScalar F : ℝ) * K) * η₁ ^ β *
          (η₁ ^ (Nat.ceil ((s - 1) / 2) - 3) * (h / 2) ^ 2) := by gcongr
      _ = _ := by ring
  -- Combine.
  have hkey : ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ * (c₁ * h) ≤
      0 * (h / 2) ^ θ * (h / 2) + E₂ * c₁ * (h / 2) ^ 2 / c₁ := by
    have hD1' : c₁ * h ≤ ‖((mid - z.val.2.2 : ℝ) : ℂ) * tr(Sₐ(x jet(χ, z, n₀)), χ z.val.1, mid) +
        Complex.I * tr(Sₐ(x jet(χ, z, n₁)), χ z.val.1, mid)‖ := by rw [hhdef]; exact hD1
    have hD2' : ‖tr(Sₐ(x jet(χ, z, n₀)), χ z.val.1, mid)‖ ≤ c₁⁻¹ := hD2
    have hsplit : deriv (lineMellin (χ z.val.1) φ) z.val.2.2 *
        (((mid - z.val.2.2 : ℝ) : ℂ) * tr(Sₐ(x jet(χ, z, n₀)), χ z.val.1, mid) +
          Complex.I * tr(Sₐ(x jet(χ, z, n₁)), χ z.val.1, mid)) =
        tr(y, χ z.val.1, mid) - (lineMellin (χ z.val.1) φ mid -
          lineMellin (χ z.val.1) φ z.val.2.2 -
            ((mid - z.val.2.2 : ℝ) : ℂ) * deriv (lineMellin (χ z.val.1) φ) z.val.2.2) *
              tr(Sₐ(x jet(χ, z, n₀)), χ z.val.1, mid) +
        ∑ m : Fin (jetCount(χ, z)), (if 2 ≤ m.val then
          iteratedDeriv m.val (lineMellin (χ z.val.1) φ) z.val.2.2 *
            ((-Complex.I) ^ m.val * tr(Sₐ(x jet(χ, z, m)), χ z.val.1, mid)) else 0) := by
      rw [hmid]; ring
    have hB2h : 0 ≤ B₂ * (h / 2) ^ 2 := by positivity
    calc ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ * (c₁ * h)
        ≤ ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ *
          ‖((mid - z.val.2.2 : ℝ) : ℂ) * tr(Sₐ(x jet(χ, z, n₀)), χ z.val.1, mid) +
            Complex.I * tr(Sₐ(x jet(χ, z, n₁)), χ z.val.1, mid)‖ :=
          mul_le_mul_of_nonneg_left hD1' (norm_nonneg _)
      _ = ‖tr(y, χ z.val.1, mid) - (lineMellin (χ z.val.1) φ mid -
          lineMellin (χ z.val.1) φ z.val.2.2 -
            ((mid - z.val.2.2 : ℝ) : ℂ) * deriv (lineMellin (χ z.val.1) φ) z.val.2.2) *
              tr(Sₐ(x jet(χ, z, n₀)), χ z.val.1, mid) +
          ∑ m : Fin (jetCount(χ, z)), (if 2 ≤ m.val then
            iteratedDeriv m.val (lineMellin (χ z.val.1) φ) z.val.2.2 *
              ((-Complex.I) ^ m.val * tr(Sₐ(x jet(χ, z, m)), χ z.val.1, mid)) else 0)‖ := by
          rw [← norm_mul, hsplit]
      _ ≤ ‖tr(y, χ z.val.1, mid)‖ + ‖lineMellin (χ z.val.1) φ mid -
          lineMellin (χ z.val.1) φ z.val.2.2 -
            ((mid - z.val.2.2 : ℝ) : ℂ) * deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖ *
              ‖tr(Sₐ(x jet(χ, z, n₀)), χ z.val.1, mid)‖ +
          ‖∑ m : Fin (jetCount(χ, z)), (if 2 ≤ m.val then
            iteratedDeriv m.val (lineMellin (χ z.val.1) φ) z.val.2.2 *
              ((-Complex.I) ^ m.val * tr(Sₐ(x jet(χ, z, m)), χ z.val.1, mid)) else 0)‖ := by
          rw [← norm_mul]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ Y * Real.sqrt ((lineTwoScalar F : ℝ) * K) * η₁ ^ β *
            η₁ ^ (Nat.ceil ((s - 1) / 2) - 3) * (h / 2) ^ 2 + B₂ * (h / 2) ^ 2 * c₁⁻¹ +
          E₁ * (h / 2) ^ 2 :=
          add_le_add (add_le_add hFy (mul_le_mul hTaylor hD2' (norm_nonneg _) hB2h)) hRest
      _ = 0 * (h / 2) ^ θ * (h / 2) + E₂ * c₁ * (h / 2) ^ 2 / c₁ := by
          rw [hE₂]; field_simp; ring
  have hfin := lineCap_final hc₁ hh hfar hθ0.le hθ1 le_rfl (by positivity) hkey
  calc ‖deriv (lineMellin (χ z.val.1) φ) z.val.2.2‖
      ≤ (0 + E₂ * c₁ * η₁ ^ (1 - θ) / c₁) / (2 * c₁) * h ^ θ := hfin
    _ ≤ _ := by rw [add_mul]; linarith [mul_nonneg hC2 hhθ]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the exponent of the forward direction, #7406). For
`s > 5` the exponent `(s + 1 - 2 c_s)/4` lies in `(0, 1]`. -/
private theorem lineCapHigh_theta_pos {s : ℝ} (hs5 : 5 < s) :
    0 < (s + 1 - 2 * (Nat.ceil ((s - 1) / 2) : ℝ)) / 4 ∧
      (s + 1 - 2 * (Nat.ceil ((s - 1) / 2) : ℝ)) / 4 ≤ 1 := by
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (s - 1) / 2 by linarith)
  have h2 := Nat.le_ceil ((s - 1) / 2)
  constructor <;> linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero,
#7406). The spacing bound of `lineSob_lineMellinSpacing_of_blocks_bddAbove_high` at the literal
width zero and `5 < s ≤ 9`, with the exponent `(s + 1 - 2 c_s)/4`: `lineCapHigh_belowCap_core`
and `lineCapHigh_pair_core`, combined by `lineMellinSpacing_of_belowCap_of_capPair`. -/
private theorem lineCapHigh_lineMellinSpacing_core (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : jets(χ) → Hs) (f : jets(χ) → StrongDual ℂ Hs) (hb : Bases(χ, x, f))
    (hs5 : 5 < s) (hs9 : s ≤ 9) (hdef : LineCapHermiteDefect a hα hs χ x)
    (hjet : LineCapHigherJetBound a hα hs χ x) (hbdd : blocksBdd(φ, χ, x, f)) :
    LineMellinSpacing a χ φ ((s + 1 - 2 * (Nat.ceil ((s - 1) / 2) : ℝ)) / 4) := by
  obtain ⟨hθ0, hθ1⟩ := lineCapHigh_theta_pos hs5
  have hmem (q : PontryaginDual C₁ × ℝ) (hq : 0 < lorder(χ, a, q)) :
      (0 : ℝ) ∈ Icc (-0) 0 ∧ 0 < order(χ, a, ((q.1, 0, q.2) : _ × ℝ × ℝ)) :=
    ⟨by simp, by simpa using hq⟩
  refine lineMellinSpacing_of_belowCap_of_capPair a χ φ (Nat.ceil ((s - 1) / 2)) hθ0 hθ1 ?_ ?_
  · obtain ⟨C, hC⟩ := lineCapHigh_belowCap_core a hα hs φ χ x f hb hs5 hs9 hbdd
    refine ⟨C, fun p p' hsame hne hp hlt hp' ↦ ?_⟩
    let z : zeros(χ, a) := ⟨(p.1, 0, p.2), hmem p hp⟩
    let z' : zeros(χ, a) := ⟨(p'.1, 0, p'.2), hmem p' hp'⟩
    exact hC z z' hsame (fun h ↦ hne (Prod.ext hsame (congrArg (fun w ↦ w.val.2.2) h)))
      (by simpa [z] using hlt)
  · obtain ⟨C, hC⟩ := lineCapHigh_pair_core a hα hs φ χ x f hb hs5 hs9 hdef hjet hbdd hθ0 hθ1
    refine ⟨C, fun p p' hsame hne h2 h2' hnear ↦ ?_⟩
    have hc0 : (0 : WithTop ℤ) < ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) := by
      have : 0 < Nat.ceil ((s - 1) / 2) := Nat.ceil_pos.mpr (by linarith)
      exact_mod_cast this
    have hp : 0 < lorder(χ, a, p) := lt_of_lt_of_le hc0 h2
    have hp' : 0 < lorder(χ, a, p') := lt_of_lt_of_le hc0 h2'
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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406).
B2 of the scope note on #7406 at `5 < s ≤ 9`, from B1 and `LineCapHigherJetBound`: at width zero,
the open statement `spectralStripGeometricKernel_blocks_bddAbove` for one test `φ` and one
Markushevich basis (its conclusion `hbdd`), together with the lower bound `LineCapHermiteDefect`
for the Hermite defect of the basis and the bound `LineCapHigherJetBound` on its higher cap lifts,
bounds the derivative of the Mellin transform `M` of the test on the line at a zero `z` of order at
least `c_s = ⌈(s - 1)/2⌉ ∈ {3, 4}` whose nearest zero `z'` of the same angular type also has order
at least `c_s`: `|M'(γ)| ≤ C |γ' - γ|^θ` (here with `θ = 1`).
Deviation: The frozen statement is for every `s > 3`, without the hypotheses `hdef`, `hjet`; this
is its case `5 < s ≤ 9`, with B1 (`LineCapHermiteDefect`) and `LineCapHigherJetBound` as
hypotheses. The hypothesis `hbdd` is the conclusion of the open statement, which stays open. The
basepoint choice `hχ` is not used.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). Let `u_k` be
the lifts of the basis vectors of the jets `(z, k)`, `k < c_s`, and `y = G(A(φ) u₀)` the output.
Exactly `y = A(φ) u₀ - ∑_k (-i)^k M^{(k)}(γ) u_k` (`lineCapHigh_output`), so at the midpoint `m`
the transform of `y` is `M'(γ) Δ + R₁ F₀(m) - ∑_{k ≥ 2} M^{(k)}(γ) F̃_k(m)`
(`lineCapHigh_midpoint`). The row of `(z, 0)`, tested on a vector that the jets of orders
`1, …, c_s - 1` do not see, bounds `‖y‖`; the transform of `y` vanishes to order `c_s` at `γ`,
with a Hölder derivative of order `c_s - 1`; B1 bounds `|Δ|` below and `|F₀(m)|` above, and
`LineCapHigherJetBound` bounds `|F̃_k(m)|` by `C |γ' - γ|^k`. -/
theorem lineCap_multiplePair_spacing_high (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs5 : 5 < s) (hs9 : s ≤ 9)
    (hdef : LineCapHermiteDefect a hα hs χ x) (hjet : LineCapHigherJetBound a hα hs χ x)
    (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ θ C : ℝ, 0 < θ ∧ ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z.val) →
      ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) ≤ order(χ, a, z'.val) →
      (∀ w : zeros(χ, a, α), w.val.1 = z.val.1 → w ≠ z →
        |z'.val.2.2 - z.val.2.2| ≤ |w.val.2.2 - z.val.2.2|) →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ θ := by
  have _hχ : IsSpectralBasepointChoice χ := hχ
  subst hline
  obtain ⟨C, hC⟩ := lineCapHigh_pair_core a hα hs φ χ x f hb hs5 hs9 hdef hjet hbdd one_pos le_rfl
  exact ⟨1, C, one_pos, hC⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406).
B3 of the scope note on #7406 at `5 < s ≤ 9`: at width zero, the open statement for one test `φ`
and one Markushevich basis bounds the derivative of the Mellin transform `M` of the test on the
line at a zero `z` of order below `c_s = ⌈(s - 1)/2⌉ ∈ {3, 4}`, towards every other zero `z'` of the
same angular type: `|M'(γ)| ≤ C |γ' - γ|^θ` (here with `θ = (s + 1 - 2 c_s)/4`).
Deviation: The frozen statement is for every `s > 3`; this is its case `5 < s ≤ 9`. The
hypothesis `hbdd` is the conclusion of the open statement, which stays open. The basepoint choice
`hχ` is not used.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). At a simple zero
the block is rank one with output `A(φ) u - M(γ) u` and `stripSpacing_line_core` (#7893) applies.
At a zero of order `n ∈ {2, 3}` the output of the top retained jet `n - 1` is
`(A(φ) - M(γ)) u` (`lineCapHigh_output_top`); its transform vanishes to order `n` at `γ` and at
every other zero, its derivative of order `n` at `γ` is `n i^{n-1} M'(γ)`, and Rolle with
multiplicity on its real and imaginary parts (F5 of the even scope on #7406) gives the bound, with
the Hölder input `lineCapHigh_moment_holder` (`stripSpacing_line_holder` at the order
`s - 2(n - 1)`). -/
theorem lineSob_belowCap_spacing_high (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs5 : 5 < s) (hs9 : s ≤ 9)
    (hbdd : blocksBdd(φ, χ, x, f)) :
    ∃ θ C : ℝ, 0 < θ ∧ ∀ z z' : zeros(χ, a, α), z'.val.1 = z.val.1 → z' ≠ z →
      order(χ, a, z.val) < ((Nat.ceil ((s - 1) / 2) : ℕ) : WithTop ℤ) →
      lineDeriv(φ, χ, z) ≤ C * |z'.val.2.2 - z.val.2.2| ^ θ := by
  have _hχ : IsSpectralBasepointChoice χ := hχ
  subst hline
  obtain ⟨C, hC⟩ := lineCapHigh_belowCap_core a hα hs φ χ x f hb hs5 hs9 hbdd
  exact ⟨_, C, (lineCapHigh_theta_pos hs5).1, hC⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width
zero, #7406). B4 of the scope note on #7406 at `5 < s ≤ 9`, from B1 and `LineCapHigherJetBound`:
there is an exponent `θ > 0`, depending on `s` only (here `θ = (s + 1 - 2 c_s)/4`), such that at
width zero the open statement for one test `φ` and one Markushevich basis, with the lower bound
`LineCapHermiteDefect` for the Hermite defect of the basis and the bound `LineCapHigherJetBound`
on its higher cap lifts, gives the spacing bound `LineMellinSpacing a χ φ θ`:
`|M'(γ)| ≤ C |γ' - γ|^θ` for every pair of distinct zeros of one angular type on the line.
Deviation: The frozen statement is for every `s > 3`, without the hypotheses on the cap lifts;
this is its case `5 < s ≤ 9`, with B1 (`LineCapHermiteDefect`) and `LineCapHigherJetBound` as
hypotheses. The hypothesis on the blocks is the conclusion of the open statement, which stays
open.
Reconstruction: The paper gives no estimate for the geometric component (p. 472).
`lineSob_belowCap_spacing_high` at zeros of order below `c_s`,
`lineCap_multiplePair_spacing_high` at pairs of nearest zeros of order at least `c_s`, and
`lineMellinSpacing_of_belowCap_of_capPair` combines them. -/
theorem lineSob_lineMellinSpacing_of_blocks_bddAbove_high (hs5 : 5 < s) (hs9 : s ≤ 9) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (φ : BruhatCompactSupport C𝔽)
      (χ : PontryaginDual C₁ → PontryaginDual C𝔽), IsSpectralBasepointChoice χ →
      ∀ (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs)),
        Bases(χ, x, f) → α = 0 → LineCapHermiteDefect a hα hs χ x →
          LineCapHigherJetBound a hα hs χ x → blocksBdd(φ, χ, x, f) →
            LineMellinSpacing a χ φ θ := by
  refine ⟨_, (lineCapHigh_theta_pos hs5).1, fun φ χ _ x f hb hline hdef hjet hbdd ↦ ?_⟩
  subst hline
  exact lineCapHigh_lineMellinSpacing_core a hα hs φ χ x f hb hs5 hs9 hdef hjet hbdd

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at
width zero, #7406). B5 of the scope note on #7406 at `5 < s ≤ 9`, from B1 and
`LineCapHigherJetBound`: at width zero, if the open statement holds for every test with one
Markushevich basis that satisfies `LineCapHermiteDefect` and `LineCapHigherJetBound`, and every
test sees only finitely many angular types, then the zeros on the line `Re = a` are polynomially
separated: `LinePolySep a χ`.
Deviation: The frozen statement is for every `s > 3`, without the hypotheses `hdef`, `hjet`; this
is its case `5 < s ≤ 9`, with them as hypotheses. The hypothesis `hbdd` is the conclusion of the
open statement for every test, which stays open.
Reconstruction: The paper gives no estimate for the geometric component (p. 472).
`lineSob_lineMellinSpacing_of_blocks_bddAbove_high` for every test, and
`linePolySep_test_of_forall_spacing` (the converse half of
`linePolySep_iff_forall_lineMellinSpacing_of_finite`, which needs no norm section). -/
theorem linePolySep_of_blocks_bddAbove_line_sob_of_finite_high
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs5 : 5 < s) (hs9 : s ≤ 9)
    (hdef : LineCapHermiteDefect a hα hs χ x) (hjet : LineCapHigherJetBound a hα hs χ x)
    (hfin : ∀ φ : BruhatCompactSupport C𝔽,
      {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ, χ ω, w) ≠ 0}.Finite)
    (hbdd : ∀ φ : BruhatCompactSupport C𝔽, blocksBdd(φ, χ, x, f)) :
    LinePolySep a χ := by
  obtain ⟨θ, hθ, hsp⟩ := lineSob_lineMellinSpacing_of_blocks_bddAbove_high (F := F) a hα hs hs5 hs9
  intro φ₀
  obtain ⟨c, hc, N, hN⟩ := linePolySep_test_of_forall_spacing a χ hθ (fun _ _ ↦ True)
    (fun φ ↦ (hsp φ χ hχ x f hb hline hdef hjet (hbdd φ)).imp
      fun _ hC p p' h1 h2 h3 h4 _ ↦ hC p p' h1 h2 h3 h4) φ₀ (hfin φ₀)
  exact ⟨c, hc, N, fun p p' h1 h2 h3 h4 h5 ↦ hN p p' h1 h2 h3 h4 trivial h5⟩

end Blocks

end RiemannMasullo
