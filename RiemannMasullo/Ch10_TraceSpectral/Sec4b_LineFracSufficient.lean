module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineFourSufficient
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_RatTypes
public import RiemannMasullo.ForMathlib.Analysis.Fourier.FracEnergy
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec3_TraceClass
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Polynomial separation of the zeros gives the geometric bound at width zero and `2 < s ≤ 3`

Theorem 10.4.3.5(2), p. 472 (`Isolated.spectralStripGeometricKernel_blocks_bddAbove`), at width
`α = 0` and Sobolev order `2 < s ≤ 3`: polynomial separation of the zeros on the line
(`LinePolySep`) implies the conclusion of the open statement for every test and every
Markushevich basis realizing the strip jets (`lineFrac_blocks_bddAbove_of_linePolySep`). With the
forward half of `Sec4b_LineRelSep` this places the row `α = 0, 2 < s < 3` between `LinePolySep`
and `LineRelPolySep` (`lineMid_between`), and likewise at `s = 3` (`lineThree_between`). This
file does not import `Sec4b_Isolated`.

The proof is that of `lineFour_blocks_bddAbove_of_linePolySep` (`Sec4b_LineFourSufficient`)
with the local energy at order four replaced by the Gagliardo form of the norm,
`fracEnergy 1 (s/2 - 1)` (`ForMathlib/Analysis/Fourier/FracEnergy`): the `L²` norms of `ψ` and
`ψ'` plus the jump terms `½ ∫∫ |G t - G u|² J(t - u)`. At `s ≤ 3` every zero keeps one jet, of
order zero, so the coordinates of a profile vector are values of its profile.
- B0: a vector of `W(s)` with admissible profile `ψ` has squared norm `(2πc)⁻¹ fracEnergy ψ`
  (`lineFrac_profile_norm_sq`).
- B1: the scaled bump has the coordinates of the basis vector, so the lift has squared norm
  `O(h^{1-s})` (`lineFrac_lift_norm_sq_le`).
- B2: the lift is a limit of Bessel combinations (`lineSob_section_approx_le_three`). Cutting
  them off at distance `R` changes their energy by a defect that tends to zero; the non-local
  hole-filling step and the discrete Lyapunov argument then give one decay rate `θ < 1` for every
  configuration of zeros (`lineFrac_localized`).
- B3: the row is `O((1 + |γ| + κ)^{-N})` times the norm of the lift (`lineFrac_row_le`), by the
  multiplier bound with a uniform bound far from the ordinate (`fracEnergy_mul_le_min`).
- B4: polynomial separation and the zero counts make the rows summable, as at order four.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set UniformSpace
open scoped NNReal ENNReal NumberField.AdeleRing TensorProduct Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## Admissible profiles: sums, shells, weighted energies and cut-offs -/

section FracReal

variable {m : ℕ} {δ : ℝ}

/-- The iterated derivatives of order `≤ m` of a sum of `C^m` functions. -/
private theorem fracIter_add {ψ φ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ) (hφ : ContDiff ℝ m φ) {k : ℕ}
    (hk : k ≤ m) : iteratedDeriv k (fun x ↦ ψ x + φ x) =
      fun x ↦ iteratedDeriv k ψ x + iteratedDeriv k φ x :=
  funext fun x ↦ iteratedDeriv_fun_add ((hψ.of_le (by exact_mod_cast hk)).contDiffAt)
    ((hφ.of_le (by exact_mod_cast hk)).contDiffAt)

/-- The iterated derivatives of order `≤ m` of a constant multiple of a `C^m` function. -/
private theorem fracIter_const_mul (a : ℂ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ) {k : ℕ}
    (hk : k ≤ m) : iteratedDeriv k (fun x ↦ a * ψ x) = fun x ↦ a * iteratedDeriv k ψ x :=
  funext fun x ↦ iteratedDeriv_const_mul a ((hψ.of_le (by exact_mod_cast hk)).contDiffAt)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the energy of the norm at order `2(m + δ)`, #7406). The
energy of a sum is at most twice the sum of the energies.
Reconstruction: The paper does not use it; `besselEnergy_add_le` for each derivative. -/
private theorem lineFrac_energy_add_le {ψ φ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ) (hφ : ContDiff ℝ m φ) :
    fracEnergy m δ (fun x ↦ ψ x + φ x) ≤ 2 * fracEnergy m δ ψ + 2 * fracEnergy m δ φ := by
  unfold fracEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [fracIter_add hψ hφ hk']
  have h := besselEnergy_add_le δ
    ((hψ.continuous_iteratedDeriv k (by exact_mod_cast hk')).measurable)
    ((hφ.continuous_iteratedDeriv k (by exact_mod_cast hk')).measurable)
  calc (m.choose k : ℝ≥0∞) * besselEnergy δ (fun x ↦ iteratedDeriv k ψ x + iteratedDeriv k φ x)
      ≤ (m.choose k : ℝ≥0∞) * (2 * besselEnergy δ (iteratedDeriv k ψ) +
          2 * besselEnergy δ (iteratedDeriv k φ)) := by gcongr
    _ = _ := by ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (admissible profiles at order `2(m + δ)`, #7406). Sums of
admissible profiles are admissible.
Reconstruction: The paper does not use this class; see `FracAdmissible`. -/
private theorem lineFrac_admissible_add {ψ φ : ℝ → ℂ} (hψ : FracAdmissible m δ ψ)
    (hφ : FracAdmissible m δ φ) : FracAdmissible m δ (fun x ↦ ψ x + φ x) := by
  obtain ⟨c1, i1, l1, e1⟩ := hψ
  obtain ⟨c2, i2, l2, e2⟩ := hφ
  refine ⟨c1.add c2, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [fracIter_add c1 c2 hk]
    exact (i1 k hk).add (i2 k hk)
  · rw [fracIter_add c1 c2 hk]
    exact (l1 k hk).add (l2 k hk)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) e1,
      ENNReal.mul_ne_top (by simp) e2⟩) (lineFrac_energy_add_le c1 c2)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (admissible profiles at order `2(m + δ)`, #7406). The
energy is homogeneous of degree two.
Reconstruction: The paper does not use it; `besselEnergy_const_mul` for each derivative. -/
private theorem lineFrac_energy_const_mul (a : ℂ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ) :
    fracEnergy m δ (fun x ↦ a * ψ x) = ‖a‖ₑ ^ 2 * fracEnergy m δ ψ := by
  unfold fracEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fracIter_const_mul a hψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    besselEnergy_const_mul]
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (admissible profiles at order `2(m + δ)`, #7406). Constant
multiples of admissible profiles are admissible.
Reconstruction: The paper does not use this class; see `FracAdmissible`. -/
private theorem lineFrac_admissible_const_mul (a : ℂ) {ψ : ℝ → ℂ} (hψ : FracAdmissible m δ ψ) :
    FracAdmissible m δ (fun x ↦ a * ψ x) := by
  obtain ⟨c1, i1, l1, e1⟩ := hψ
  refine ⟨contDiff_const.mul c1, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [fracIter_const_mul a c1 hk]
    exact (i1 k hk).const_mul a
  · rw [fracIter_const_mul a c1 hk]
    exact (l1 k hk).const_mul a
  · rw [lineFrac_energy_const_mul a c1]
    exact ENNReal.mul_ne_top (by simp) e1

/-- Paper: Theorem 10.4.3.5(2), p. 472 (admissible profiles at order `2(m + δ)`, #7406). The zero
profile is admissible.
Reconstruction: The paper does not use this class; see `FracAdmissible`. -/
private theorem lineFrac_admissible_zero : FracAdmissible m δ (fun _ : ℝ ↦ (0 : ℂ)) := by
  have hz (k : ℕ) : iteratedDeriv k (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := by
    funext x
    rw [iteratedDeriv_const]
    simp
  refine ⟨contDiff_const, fun k _ ↦ ?_, fun k _ ↦ ?_, ?_⟩
  · rw [hz]
    exact integrable_zero _ _ _
  · rw [hz]
    exact MemLp.zero
  · unfold fracEnergy
    simp only [hz]
    simp [besselEnergy]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (admissible profiles at order `2(m + δ)`, #7406). Finite
sums of admissible profiles are admissible.
Reconstruction: The paper does not use this class; see `FracAdmissible`. -/
private theorem lineFrac_admissible_finsetSum {ι : Type*} (T : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ t ∈ T, FracAdmissible m δ (f t)) :
    FracAdmissible m δ (fun x ↦ ∑ t ∈ T, f t x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (lineFrac_admissible_zero : FracAdmissible m δ (fun _ : ℝ ↦ (0 : ℂ)))
  | insert b T hb ih =>
    simp only [Finset.sum_insert hb]
    exact lineFrac_admissible_add (hf b (Finset.mem_insert_self b T))
      (ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht))

/-- Paper: Theorem 10.4.3.5(2), p. 472 (admissible profiles at order `2(m + δ)`, #7406).
Differences of admissible profiles are admissible.
Reconstruction: The paper does not use this class; see `FracAdmissible`. -/
private theorem lineFrac_admissible_sub {ψ φ : ℝ → ℂ} (hψ : FracAdmissible m δ ψ)
    (hφ : FracAdmissible m δ φ) : FracAdmissible m δ (fun x ↦ ψ x - φ x) := by
  have h := lineFrac_admissible_add hψ (lineFrac_admissible_const_mul (-1) hφ)
  have e : (fun x ↦ ψ x + -1 * φ x) = fun x ↦ ψ x - φ x := funext fun x ↦ by ring
  rwa [e] at h

private theorem measurable_abs_sub (γ : ℝ) : Measurable fun t : ℝ ↦ |t - γ| := by fun_prop

private theorem measurableSet_fracShell (γ a b : ℝ) :
    MeasurableSet {t : ℝ | a ≤ |t - γ| ∧ |t - γ| < b} :=
  (measurableSet_le measurable_const (measurable_abs_sub γ)).inter
    (measurableSet_lt (measurable_abs_sub γ) measurable_const)

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the tails of the hole-filling argument, #7406). The energy
at distance at least `k` from `γ` is the sum of the energies of the shells `n + k ≤ |t - γ| <
n + k + 1`.
Reconstruction: The paper does not use it; countable additivity of the integral. -/
private theorem lineFrac_tail_eq_tsum_shell (ψ : ℝ → ℂ) (γ : ℝ) (k : ℕ) :
    fracTail m δ ψ γ k = ∑' n : ℕ, fracShell m δ ψ γ (n + k) := by
  have hU : {t : ℝ | (k : ℝ) ≤ |t - γ|} = ⋃ n : ℕ,
      {t : ℝ | ((n + k : ℕ) : ℝ) ≤ |t - γ| ∧ |t - γ| < ((n + k : ℕ) : ℝ) + 1} := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      have hk : k ≤ ⌊|t - γ|⌋₊ := Nat.le_floor h
      refine ⟨⌊|t - γ|⌋₊ - k, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hk]
        exact Nat.floor_le (abs_nonneg _)
      · rw [Nat.sub_add_cancel hk]
        exact Nat.lt_floor_add_one _
    · rintro ⟨n, h1, -⟩
      have : (k : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k n
      linarith
  have hd : Pairwise (Disjoint on fun n : ℕ ↦
      {t : ℝ | ((n + k : ℕ) : ℝ) ≤ |t - γ| ∧ |t - γ| < ((n + k : ℕ) : ℝ) + 1}) := by
    intro n n' hnn'
    refine Set.disjoint_left.mpr fun t h1 h2 ↦ hnn' ?_
    simp only [mem_ofPred_eq] at h1 h2
    have a1 : ((n + k : ℕ) : ℝ) < ((n' + k : ℕ) : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
    have b1 : ((n' + k : ℕ) : ℝ) < ((n + k : ℕ) : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
    have a2 : n + k < n' + k + 1 := by exact_mod_cast a1
    have b2 : n' + k < n + k + 1 := by exact_mod_cast b1
    omega
  unfold fracTail fracShell
  rw [hU, lintegral_iUnion (fun n ↦ measurableSet_fracShell γ _ _) hd]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the tails of the hole-filling argument, #7406). The energy
is the tail at distance zero.
Reconstruction: The paper does not use it; `fracEnergy_eq_lintegral_fracDensity`. -/
private theorem lineFrac_energy_eq_tail_zero {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ) (γ : ℝ) :
    fracEnergy m δ ψ = fracTail m δ ψ γ ((0 : ℕ) : ℝ) := by
  rw [fracEnergy_eq_lintegral_fracDensity hψ, fracTail]
  have : {t : ℝ | ((0 : ℕ) : ℝ) ≤ |t - γ|} = univ := by
    ext t
    simp
  rw [this, Measure.restrict_univ]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the tails of the hole-filling argument, #7406). A tail is
at most the energy.
Reconstruction: The paper does not use it. -/
private theorem lineFrac_tail_le_energy {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ) (γ R : ℝ) :
    fracTail m δ ψ γ R ≤ fracEnergy m δ ψ := by
  rw [fracEnergy_eq_lintegral_fracDensity hψ]
  exact setLIntegral_le_lintegral _ _

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the shells of the hole-filling argument, #7406). A shell
is at most the energy.
Reconstruction: The paper does not use it. -/
private theorem lineFrac_shell_le_energy {ψ : ℝ → ℂ} (hψ : ContDiff ℝ m ψ) (γ : ℝ) (n : ℕ) :
    fracShell m δ ψ γ n ≤ fracEnergy m δ ψ := by
  rw [fracEnergy_eq_lintegral_fracDensity hψ]
  exact setLIntegral_le_lintegral _ _

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the shells of the hole-filling argument, #7406). For an
admissible profile the shell energies are a summable real sequence whose sum is the energy and
whose tails are the tails of the profile.
Reconstruction: The paper does not use it; the input of `tail_iterate_nonlocal`. -/
private theorem lineFrac_shell_toReal_facts {ψ : ℝ → ℂ} (hψ : FracAdmissible m δ ψ) (γ : ℝ) :
    Summable (fun n : ℕ ↦ (fracShell m δ ψ γ n).toReal) ∧
    (∀ k : ℕ, ∑' n : ℕ, (fracShell m δ ψ γ (n + k)).toReal = (fracTail m δ ψ γ k).toReal) ∧
    ∑' n : ℕ, (fracShell m δ ψ γ n).toReal = (fracEnergy m δ ψ).toReal := by
  have hfin (n : ℕ) : fracShell m δ ψ γ n ≠ ⊤ :=
    ne_top_of_le_ne_top hψ.2.2.2 (lineFrac_shell_le_energy hψ.1 γ n)
  have htail (k : ℕ) : ∑' n : ℕ, (fracShell m δ ψ γ (n + k)).toReal =
      (fracTail m δ ψ γ k).toReal := by
    rw [lineFrac_tail_eq_tsum_shell, ENNReal.tsum_toReal_eq fun n ↦ hfin _]
  have h0 : ∑' n : ℕ, fracShell m δ ψ γ n = fracEnergy m δ ψ := by
    rw [lineFrac_energy_eq_tail_zero hψ.1 γ, lineFrac_tail_eq_tsum_shell]
    simp
  refine ⟨ENNReal.summable_toReal (by rw [h0]; exact hψ.2.2.2), htail, ?_⟩
  rw [← ENNReal.tsum_toReal_eq hfin, h0]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the shell decomposition of the row bounds, #7406). The
weight `min(B (1 + |t - γ|)^{2N}, B')` against the energy density, cut into the shells
`k ≤ |t - γ| < k + 1`, `k < K`, and the tail at distance `K`, is at most
`∑_{k < K} B (k + 2)^{2N} T(k) + B' T(K)`, with `T` the tails.
Reconstruction: The paper does not use it; `lineFour_weighted_le_tails` for the non-local energy
density. -/
private theorem lineFrac_lintegral_min_weight_le_tails (ψ : ℝ → ℂ) (γ B B' : ℝ) (N K : ℕ) :
    ∫⁻ t, ENNReal.ofReal (min (B * (1 + |t - γ|) ^ (2 * N)) B') * fracDensity m δ ψ t ≤
      ∑ k ∈ Finset.range K, ENNReal.ofReal (B * ((k : ℝ) + 2) ^ (2 * N)) * fracTail m δ ψ γ k +
        ENNReal.ofReal B' * fracTail m δ ψ γ K := by
  set A : Set ℝ := {t : ℝ | (K : ℝ) ≤ |t - γ|} with hAdef
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_abs_sub γ)
  rw [← lintegral_add_compl _ hA, add_comm]
  refine add_le_add ?_ ?_
  · have hAc : Aᶜ = ⋃ k ∈ Finset.range K, {t : ℝ | (k : ℝ) ≤ |t - γ| ∧ |t - γ| < k + 1} := by
      ext t
      simp only [hAdef, mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion, Finset.mem_range,
        exists_prop]
      constructor
      · intro h
        refine ⟨⌊|t - γ|⌋₊, Nat.floor_lt (abs_nonneg _) |>.mpr h, Nat.floor_le (abs_nonneg _),
          Nat.lt_floor_add_one _⟩
      · rintro ⟨k, hk, -, h2⟩
        have : ((k : ℝ) + 1) ≤ K := by exact_mod_cast hk
        linarith
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range K))
        (fun k : ℕ ↦ {t : ℝ | (k : ℝ) ≤ |t - γ| ∧ |t - γ| < k + 1}) := by
      intro n _ n' _ hnn'
      refine Set.disjoint_left.mpr fun t h1 h2 ↦ hnn' ?_
      simp only [mem_ofPred_eq] at h1 h2
      have a1 : (n : ℝ) < n' + 1 := lt_of_le_of_lt h1.1 h2.2
      have b1 : (n' : ℝ) < n + 1 := lt_of_le_of_lt h2.1 h1.2
      have a2 : n < n' + 1 := by exact_mod_cast a1
      have b2 : n' < n + 1 := by exact_mod_cast b1
      omega
    rw [hAc, lintegral_biUnion_finset hdisj (fun k _ ↦ measurableSet_fracShell γ _ _)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc ∫⁻ t in {t : ℝ | (k : ℝ) ≤ |t - γ| ∧ |t - γ| < k + 1},
          ENNReal.ofReal (min (B * (1 + |t - γ|) ^ (2 * N)) B') * fracDensity m δ ψ t
        ≤ ∫⁻ t in {t : ℝ | (k : ℝ) ≤ |t - γ| ∧ |t - γ| < k + 1},
          ENNReal.ofReal (B * ((k : ℝ) + 2) ^ (2 * N)) * fracDensity m δ ψ t := by
          refine setLIntegral_mono' (measurableSet_fracShell γ _ _) fun t ht ↦ ?_
          rcases le_or_gt B 0 with hB | hB
          · have h1 : min (B * (1 + |t - γ|) ^ (2 * N)) B' ≤ 0 :=
              (min_le_left _ _).trans (mul_nonpos_of_nonpos_of_nonneg hB (by positivity))
            rw [ENNReal.ofReal_of_nonpos h1, zero_mul]
            exact zero_le
          · gcongr
            refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
            exact pow_le_pow_left₀ (by positivity) (by linarith [ht.2]) _
      _ = ENNReal.ofReal (B * ((k : ℝ) + 2) ^ (2 * N)) *
          ∫⁻ t in {t : ℝ | (k : ℝ) ≤ |t - γ| ∧ |t - γ| < k + 1}, fracDensity m δ ψ t :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          exact lintegral_mono_set fun t ht ↦ ht.1
  · calc ∫⁻ t in A, ENNReal.ofReal (min (B * (1 + |t - γ|) ^ (2 * N)) B') * fracDensity m δ ψ t
        ≤ ∫⁻ t in A, ENNReal.ofReal B' * fracDensity m δ ψ t :=
          setLIntegral_mono' hA fun t _ ↦ by gcongr; exact min_le_right _ _
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the cut-offs of the hole-filling argument at
`2 < s ≤ 3`, #7406). There is `B` such that for every centre `γ` and radius `R ≥ 0` some `C²`
function `η` is one on `|x - γ| ≤ R`, zero on `|x - γ| ≥ R + 1`, and has derivatives of order
`≤ 2` bounded by `B`, and those of `1 - η` bounded by `B + 1`.
Reconstruction: The paper does not use it; `η(x) = h(x - γ - R) + h(γ - R - x) - 1` for the
smooth step `h = lineFourStep`. -/
theorem lineFrac_cutoff : ∃ B : ℝ, 0 ≤ B ∧ ∀ γ R : ℝ, 0 ≤ R → ∃ η : ℝ → ℂ,
    ContDiff ℝ 2 η ∧ (∀ i ≤ 2, ∀ x, ‖iteratedDeriv i η x‖ ≤ B) ∧
    (∀ i ≤ 2, ∀ x, ‖iteratedDeriv i (fun x ↦ 1 - η x) x‖ ≤ B + 1) ∧
    (∀ x, |x - γ| ≤ R → η x = 1) ∧ (∀ x, R + 1 ≤ |x - γ| → η x = 0) := by
  obtain ⟨B₀, hB₀, hB⟩ := lineFourStep_bound
  have hstep (i : ℕ) (hi : i ≤ 2) (y : ℝ) : ‖iteratedDeriv i lineFourStep y‖ ≤ B₀ := by
    interval_cases i
    · simpa using (hB y).1
    · simpa [iteratedDeriv_one] using (hB y).2.1
    · exact (hB y).2.2
  have hone {y : ℝ} (hy : y ≤ 0) : lineFourStep y = 1 := by
    rw [lineFourStep, Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  have hzero {y : ℝ} (hy : 1 / 4 ≤ y) : lineFourStep y = 0 := by
    rw [lineFourStep, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  have hconst (i : ℕ) (x : ℝ) : ‖iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x‖ ≤ 1 := by
    rw [iteratedDeriv_const]
    split_ifs <;> simp
  refine ⟨2 * B₀ + 1, by positivity, fun γ R hR ↦ ?_⟩
  set f₁ : ℝ → ℂ := fun x ↦ lineFourStep (x - (γ + R)) with hf₁
  set f₂ : ℝ → ℂ := fun x ↦ lineFourStep ((γ - R) - x) with hf₂
  have c1 : ContDiff ℝ 2 f₁ := lineFourStep_contDiff.comp (contDiff_id.sub contDiff_const)
  have c2 : ContDiff ℝ 2 f₂ := lineFourStep_contDiff.comp (contDiff_const.sub contDiff_id)
  have d1 (i : ℕ) (x : ℝ) : ‖iteratedDeriv i f₁ x‖ ≤ B₀ ∨ 2 < i := by
    rcases le_or_gt i 2 with hi | hi
    · left
      rw [hf₁, congrFun (iteratedDeriv_comp_sub_const i lineFourStep (γ + R)) x]
      exact hstep i hi _
    · exact Or.inr hi
  have d2 (i : ℕ) (x : ℝ) : ‖iteratedDeriv i f₂ x‖ ≤ B₀ ∨ 2 < i := by
    rcases le_or_gt i 2 with hi | hi
    · left
      rw [hf₂, congrFun (iteratedDeriv_comp_const_sub i lineFourStep (γ - R)) x, norm_smul,
        norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hstep i hi _
    · exact Or.inr hi
  set η : ℝ → ℂ := fun x ↦ f₁ x + f₂ x - 1 with hη
  have hc : ContDiff ℝ 2 η := (c1.add c2).sub contDiff_const
  have hit (i : ℕ) (hi : i ≤ 2) (x : ℝ) : ‖iteratedDeriv i η x‖ ≤ 2 * B₀ + 1 := by
    have h1 : ContDiffAt ℝ i f₁ x := (c1.of_le (by exact_mod_cast hi)).contDiffAt
    have h2 : ContDiffAt ℝ i f₂ x := (c2.of_le (by exact_mod_cast hi)).contDiffAt
    have e : iteratedDeriv i η x = iteratedDeriv i f₁ x + iteratedDeriv i f₂ x -
        iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x := by
      rw [hη, iteratedDeriv_fun_sub (h1.add h2) contDiffAt_const, iteratedDeriv_fun_add h1 h2]
    rw [e]
    have e1 := (d1 i x).resolve_right (by omega)
    have e2 := (d2 i x).resolve_right (by omega)
    calc ‖iteratedDeriv i f₁ x + iteratedDeriv i f₂ x - iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x‖
        ≤ ‖iteratedDeriv i f₁ x‖ + ‖iteratedDeriv i f₂ x‖ +
          ‖iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 2 * B₀ + 1 := by linarith [hconst i x]
  refine ⟨η, hc, hit, fun i hi x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : ContDiffAt ℝ i η x := (hc.of_le (by exact_mod_cast hi)).contDiffAt
    rw [iteratedDeriv_fun_sub contDiffAt_const h1]
    calc ‖iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x - iteratedDeriv i η x‖
        ≤ ‖iteratedDeriv i (fun _ : ℝ ↦ (1 : ℂ)) x‖ + ‖iteratedDeriv i η x‖ := norm_sub_le _ _
      _ ≤ 2 * B₀ + 1 + 1 := by linarith [hconst i x, hit i hi x]
  · have ha : x - (γ + R) ≤ 0 := by linarith [le_abs_self (x - γ)]
    have hb : (γ - R) - x ≤ 0 := by linarith [neg_abs_le (x - γ)]
    simp only [hη, hf₁, hf₂, hone ha, hone hb]
    norm_num
  · rcases le_abs'.mp hx with h | h
    · have ha : x - (γ + R) ≤ 0 := by linarith
      have hb : 1 / 4 ≤ (γ - R) - x := by linarith
      simp only [hη, hf₁, hf₂, hone ha, hzero hb]
      norm_num
    · have ha : 1 / 4 ≤ x - (γ + R) := by linarith
      have hb : (γ - R) - x ≤ 0 := by linarith
      simp only [hη, hf₁, hf₂, hzero ha, hone hb]
      norm_num

end FracReal

/-! ## B0: profile vectors at `2 < s ≤ 3` -/

section Line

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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the vectors of one angular type at width zero, every
order). A vector of `W(s)` has profile `ψ` for `η` when it is
`conj η · (c⁻¹ angularInvFourier ψ ∘ L)` (`LineFourHasProfile` at every order): its pairing with
the jet of order zero of `η` at `t` is `ψ t` (`lineFrac_profile_jet_zero`), and at `2 < s ≤ 3` its
squared norm is `(2π c)⁻¹ fracEnergy 1 (s/2 - 1) ψ` (`lineFrac_profile_norm_sq`).
Reconstruction: The paper does not use it; see `lineFourLogProfile`. -/
def LineSobHasProfile (s : ℝ) (η : PontryaginDual C𝔽) (v : W(s)) (ψ : ℝ → ℂ) : Prop :=
  (v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * lineFourLogProfile F ψ (L y)

omit [NumberField F] in
private theorem lineFrac_exponent {s : ℝ} : ((1 : ℕ) : ℝ) + (s / 2 - 1) = s / 2 := by
  push_cast
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the frequency-side profiles at width zero and
`2 < s < 4`). For an admissible profile `ψ` at order `s`, its inverse transform `U` is
integrable, its transform is `ψ` again, and `∫ |U|² (1 + τ²)^{s/2} = (2π)⁻¹ fracEnergy ψ`.
Reconstruction: The paper does not state this; it is `lintegral_weight_eq_fracEnergy` with
`m = 1`, `δ = s/2 - 1`, and Fourier inversion. -/
theorem lineFrac_angularInvFourier_facts {s : ℝ} (hs2 : 2 < s) (hs4 : s < 4) {ψ : ℝ → ℂ}
    (hψ : FracAdmissible 1 (s / 2 - 1) ψ) :
    Measurable (angularInvFourier ψ) ∧ Integrable (angularInvFourier ψ) ∧
    (∀ t : ℝ, ∫ τ, angularInvFourier ψ τ * Complex.exp (↑(t * τ) * Complex.I) = ψ t) ∧
    Integrable (fun τ : ℝ ↦ ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) ∧
    ∫ τ, ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) =
      (2 * Real.pi)⁻¹ * (fracEnergy 1 (s / 2 - 1) ψ).toReal := by
  obtain ⟨hc, hi, hl, hE⟩ := hψ
  have hψc : Continuous ψ := hc.continuous
  have hψi : Integrable ψ := by simpa using hi 0 (by norm_num)
  have hU : Measurable (angularInvFourier ψ) := measurable_angularInvFourier hψc.measurable
  have hG := lintegral_weight_eq_fracEnergy (m := 1) (δ := s / 2 - 1) (by linarith) (by linarith)
    hc hi hl
  rw [lineFrac_exponent] at hG
  have hw : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ (s / 2)) * ‖angularInvFourier ψ τ‖ₑ ^ 2 < ⊤ := by
    rw [hG]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE.lt_top
  have hUi : Integrable (angularInvFourier ψ) :=
    integrable_of_lintegral_weight_lt_top (σ := s / 2) (by linarith) hU hw
  have hpt (τ : ℝ) : ENNReal.ofReal (‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) =
      ENNReal.ofReal ((1 + τ ^ 2) ^ (s / 2)) * ‖angularInvFourier ψ τ‖ₑ ^ 2 := by
    rw [mul_comm, ENNReal.ofReal_mul (by positivity), ofReal_norm_sq_eq_enorm_sq]
  have hmeas : Measurable (fun τ : ℝ ↦ ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) :=
    (hU.norm.pow_const 2).mul (by fun_prop)
  refine ⟨hU, hUi, fun t ↦ integral_angularInvFourier_mul_cexp hψi hψc hUi t, ?_, ?_⟩
  · refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun τ ↦ by positivity)]
    simp_rw [hpt]
    exact hw
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun τ ↦ by positivity)
      hmeas.aestronglyMeasurable]
    simp_rw [hpt]
    rw [hG, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The log-line profile of an admissible function is measurable, and its weighted square is
integrable with integral `c⁻² (2π)⁻¹ fracEnergy ψ`. -/
private theorem lineFrac_logProfile_facts {s : ℝ} (hs2 : 2 < s) (hs4 : s < 4) {ψ : ℝ → ℂ}
    (hψ : FracAdmissible 1 (s / 2 - 1) ψ) :
    Measurable (lineFourLogProfile F ψ) ∧
    Integrable (fun τ ↦ ‖lineFourLogProfile F ψ τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ) ∧
    ∫ τ, ‖lineFourLogProfile F ψ τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ =
      ((lineTwoScalar F : ℝ)⁻¹) ^ 2 *
        ((2 * Real.pi)⁻¹ * (fracEnergy 1 (s / 2 - 1) ψ).toReal) := by
  obtain ⟨hm, -, -, hwi, hw⟩ := lineFrac_angularInvFourier_facts hs2 hs4 hψ
  have hpt (τ : ℝ) : ‖lineFourLogProfile F ψ τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ =
      ((lineTwoScalar F : ℝ)⁻¹) ^ 2 *
        (‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) := by
    rw [lineSob_density, lineFourLogProfile, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr lineTwoScalar_pos.le)]
    ring
  refine ⟨measurable_const.mul hm, ?_, ?_⟩
  · simp_rw [hpt]
    exact hwi.const_mul _
  · simp_rw [hpt]
    rw [integral_const_mul, hw]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (profile vectors at width zero and `2 < s < 4`). Every
admissible function is the profile of a vector of `W(s)`, for every character.
Reconstruction: The paper does not state this; `stripVec` with `lineFrac_logProfile_facts`. -/
theorem lineFrac_exists_profile {s : ℝ} (hs2 : 2 < s) (hs4 : s < 4) (η : PontryaginDual C𝔽)
    {ψ : ℝ → ℂ} (hψ : FracAdmissible 1 (s / 2 - 1) ψ) : ∃ v : W(s), LineSobHasProfile s η v ψ := by
  obtain ⟨hm, hi, -⟩ := lineFrac_logProfile_facts (F := F) hs2 hs4 hψ
  exact ⟨stripVec (α := 0) η (lineFourLogProfile F ψ) hm hi, stripVec_ae η _ hm hi⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B0 of #7406, the norm at width zero and
`2 < s ≤ 3`). At
`2 < s ≤ 3` the squared norm of a vector with admissible profile `ψ` is
`(2π c)⁻¹ fracEnergy 1 (s/2 - 1) ψ` (`lineSob_norm_sq` and `lintegral_weight_eq_fracEnergy`).
Reconstruction: The paper does not state this; it is the Gagliardo form of the Sobolev norm on
the frequency line, the analogue of `weighted_plancherel_two` at order four. -/
theorem lineFrac_profile_norm_sq {s : ℝ} (hs2 : 2 < s) (hs3 : s ≤ 3) {η : PontryaginDual C𝔽}
    {v : W(s)} {ψ : ℝ → ℂ} (hψ : FracAdmissible 1 (s / 2 - 1) ψ)
    (hv : LineSobHasProfile s η v ψ) :
    ‖v‖ ^ 2 = (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ * (fracEnergy 1 (s / 2 - 1) ψ).toReal := by
  obtain ⟨hm, -, hI⟩ := lineFrac_logProfile_facts (F := F) hs2 (by linarith) hψ
  rw [lineSob_norm_sq s v (fun y ↦ star (η y : ℂ)) (fun y ↦ by simp) _ hm hv]
  simp_rw [← lineSob_density]
  rw [hI]
  have hc : (lineTwoScalar F : ℝ) ≠ 0 := lineTwoScalar_pos.ne'
  field_simp

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line at `2 < s < 4`). The pairing of a
vector with admissible profile `ψ` with the jet of order zero of its character at `t` is `ψ t`.
Reconstruction: The paper does not state this; `lineFour_jet_pairing` and Fourier inversion. -/
theorem lineFrac_profile_jet_zero {s : ℝ} (hs2 : 2 < s) (hs4 : s < 4) {η : PontryaginDual C𝔽}
    {v : W(s)} {ψ : ℝ → ℂ} (hψ : FracAdmissible 1 (s / 2 - 1) ψ)
    (hv : LineSobHasProfile s η v ψ) (t : ℝ) :
    ∫ y, v y * spectralZeroJet η 0 t 0 y ∂μ𝔽 = ψ t := by
  obtain ⟨hm, -, hinv, -⟩ := lineFrac_angularInvFourier_facts hs2 hs4 hψ
  have hU : Measurable (lineFourLogProfile F ψ) := measurable_const.mul hm
  rw [lineFour_jet_pairing η t 0 v _ hU hv]
  unfold lineFourLogProfile
  simp only [pow_zero, mul_one]
  simp_rw [mul_assoc]
  rw [integral_const_mul, hinv t, ← mul_assoc]
  have hc : (lineTwoScalar F : ℂ) ≠ 0 := by exact_mod_cast lineTwoScalar_pos.ne'
  push_cast
  field_simp

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the jets on the line, every order). A vector with a
profile for `η` pairs to zero with every jet of a character `θ` that differs from `η` at a
norm-one class.
Reconstruction: The paper does not state this; orthogonality of the angular components
(`lineTwo_integral_orthogonal`). -/
theorem lineSob_profile_jet_other {s : ℝ} {η θ : PontryaginDual C𝔽} {v : W(s)} {ψ : ℝ → ℂ}
    (hv : LineSobHasProfile s η v ψ) (k : (ideleClassNorm F).ker)
    (hk : (η k.val : ℂ) ≠ (θ k.val : ℂ)) (t : ℝ) (m : ℕ) :
    ∫ y, v y * spectralZeroJet θ 0 t m y ∂μ𝔽 = 0 := by
  calc ∫ y, v y * spectralZeroJet θ 0 t m y ∂μ𝔽 =
        ∫ y, star (η y : ℂ) * (fun τ ↦ lineFourLogProfile F ψ τ *
          Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m) (L y) * (θ y : ℂ) ∂μ𝔽 := by
        refine integral_congr_ae (hv.mono fun y hy ↦ ?_)
        dsimp only at hy ⊢
        rw [hy, lineFour_spectralZeroJet_eq]
        ring
    _ = 0 := lineTwo_integral_orthogonal k hk (fun τ ↦ lineFourLogProfile F ψ τ *
          Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m)

/-- The angular inverse transform of an integrable function is additive. -/
private theorem angularInvFourier_add_apply {ψ φ : ℝ → ℂ} (hψ : Integrable ψ) (hφ : Integrable φ)
    (τ : ℝ) : angularInvFourier (fun ξ ↦ ψ ξ + φ ξ) τ =
      angularInvFourier ψ τ + angularInvFourier φ τ := by
  have hb (f : ℝ → ℂ) (hf : Integrable f) :
      Integrable (fun ξ ↦ f ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)) :=
    hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun ξ ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  simp only [angularInvFourier, add_mul]
  rw [integral_add (hb ψ hψ) (hb φ hφ)]
  ring

/-- The angular inverse transform commutes with constant multiples. -/
private theorem angularInvFourier_const_mul_apply (a : ℂ) (ψ : ℝ → ℂ) (τ : ℝ) :
    angularInvFourier (fun ξ ↦ a * ψ ξ) τ = a * angularInvFourier ψ τ := by
  simp only [angularInvFourier]
  simp_rw [mul_assoc a]
  rw [integral_const_mul]
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (profile vectors, every order). Profiles are additive.
Reconstruction: The paper does not state this. -/
theorem lineSob_profile_add {s : ℝ} {η : PontryaginDual C𝔽} {v w : W(s)} {ψ φ : ℝ → ℂ}
    (hψ : Integrable ψ) (hφ : Integrable φ)
    (hv : LineSobHasProfile s η v ψ) (hw : LineSobHasProfile s η w φ) :
    LineSobHasProfile s η (v + w) (fun ξ ↦ ψ ξ + φ ξ) := by
  have hac := lineTwo_ac (F := F) 0 s
  have hlin (τ : ℝ) : lineFourLogProfile F (fun ξ ↦ ψ ξ + φ ξ) τ =
      lineFourLogProfile F ψ τ + lineFourLogProfile F φ τ := by
    simp only [lineFourLogProfile, angularInvFourier_add_apply hψ hφ]
    ring
  filter_upwards [hac.ae_le (Lp.coeFn_add v w), hv, hw] with y h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, hlin]
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (profile vectors, every order). Profiles are homogeneous.
Reconstruction: The paper does not state this. -/
theorem lineSob_profile_smul {s : ℝ} {η : PontryaginDual C𝔽} {v : W(s)} {ψ : ℝ → ℂ}
    (hv : LineSobHasProfile s η v ψ) (a : ℂ) :
    LineSobHasProfile s η (a • v) (fun ξ ↦ a * ψ ξ) := by
  have hac := lineTwo_ac (F := F) 0 s
  have hlin (τ : ℝ) : lineFourLogProfile F (fun ξ ↦ a * ψ ξ) τ = a * lineFourLogProfile F ψ τ := by
    simp only [lineFourLogProfile, angularInvFourier_const_mul_apply]
    ring
  filter_upwards [hac.ae_le (Lp.coeFn_smul a v), hv] with y h1 h2
  rw [h1, Pi.smul_apply, h2, hlin, smul_eq_mul]
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (profile vectors, every order). Profiles of differences.
Reconstruction: The paper does not state this. -/
theorem lineSob_profile_sub {s : ℝ} {η : PontryaginDual C𝔽} {v w : W(s)} {ψ φ : ℝ → ℂ}
    (hψ : Integrable ψ) (hφ : Integrable φ)
    (hv : LineSobHasProfile s η v ψ) (hw : LineSobHasProfile s η w φ) :
    LineSobHasProfile s η (v - w) (fun ξ ↦ ψ ξ - φ ξ) := by
  have h := lineSob_profile_add hψ (hφ.const_mul (-1)) hv (lineSob_profile_smul hw (-1))
  have e1 : v + (-1 : ℂ) • w = v - w := by rw [neg_one_smul, ← sub_eq_add_neg]
  have e2 : (fun ξ ↦ ψ ξ + -1 * φ ξ) = fun ξ ↦ ψ ξ - φ ξ := funext fun ξ ↦ by ring
  rwa [e1, e2] at h

/-- Profiles only depend on the function. -/
private theorem lineSob_profile_congr {s : ℝ} {η : PontryaginDual C𝔽} {v : W(s)} {ψ φ : ℝ → ℂ}
    (h : ∀ ξ, ψ ξ = φ ξ) (hv : LineSobHasProfile s η v ψ) : LineSobHasProfile s η v φ := by
  have : ψ = φ := funext h
  rwa [← this]

open Classical in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the coordinates of a profile vector at width zero and
`2 < s ≤ 3`). The coordinate of a vector with admissible profile `ψ` for `χ ω` at a jet of type
`ω` is the value of `ψ` at the ordinate, and at a jet of another type it is zero: at `s ≤ 3` every
jet has order zero (`spectralStripJet_data_line`).
Reconstruction: The paper does not state this; `lineSob_functional_apply`. -/
theorem lineFrac_coord (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 2 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (l : SpectralStripJetIndex χ a 0 s) {ω : PontryaginDual C₁} {v : W(s)} {ψ : ℝ → ℂ}
    (hψ : FracAdmissible 1 (s / 2 - 1) ψ) (hv : LineSobHasProfile s (χ ω) v ψ) :
    f l ((globalThetaSobolev F a hI hs).mkQ v) = if l.val.1 = ω then ψ l.val.2.2.1 else 0 := by
  rw [lineSob_functional_apply a hα hI hs hs3 χ l (f l) (hf l) v]
  split_ifs with hω
  · rw [hω]
    exact lineFrac_profile_jet_zero hs2 (by linarith) hψ hv _
  · obtain ⟨k, hk⟩ := lineMid_exists_ne χ hχ hω
    exact lineSob_profile_jet_other hv k (Ne.symm hk) _ _

open Classical in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B1 of the backward direction of #7406, at
`2 < s ≤ 3`). At width zero and `2 < s ≤ 3`, let `j` be a jet of type `ω` at the ordinate
`γ`, and let `0 < h ≤ 1` be at most the distance from `γ` to every other ordinate of a jet of type
`ω`. Then the isometric lift `S_a x_j` has squared norm at most `C / h^{s-1}`, with `C`
independent of `j` and `h`. The vector with profile `ξ ↦ β((ξ - γ)/h)`, for a fixed bump `β`, has
the coordinates of `x_j` (every jet has order zero, `spectralStripJet_data_line`), and its
squared norm is `(2π c)⁻¹` times its energy, which is `O(h^{1-s})` (`fracEnergy_scaled_bump`).
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
bump competitor of `lineFour_lift_norm_sq_le` at `2 < s ≤ 3`. -/
theorem lineFrac_lift_norm_sq_le (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 2 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : SpectralStripJetIndex χ a 0 s) (h : ℝ), 0 < h → h ≤ 1 →
      (∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        h ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ^ 2 ≤
        C / h ^ (s - 1) := by
  obtain ⟨hβc, hβz, hβ0, -⟩ := lineFourBump_facts
  obtain ⟨D, hD, H⟩ := fracEnergy_scaled_bump (m := 1) (δ := s / 2 - 1) (by linarith)
    (by linarith) hβc hβz
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  refine ⟨(2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ * D, by positivity,
    fun j h hh hh1 hsep ↦ ?_⟩
  obtain ⟨hj0, hj0', -⟩ := spectralStripJet_data_line χ hs3 j
  obtain ⟨had, hen⟩ := H 1 h j.val.2.2.1 hh hh1
  obtain ⟨v, hv⟩ := lineFrac_exists_profile hs2 (by linarith) (χ j.val.1) had
  -- Its coordinates are those of `x j`.
  have hq : (globalThetaSobolev F a hI hs).mkQ v = x j := by
    refine lineMid_eq_of_coords x f hb.1 fun l ↦ ?_
    rw [lineFrac_coord a hα hI hs hs2 hs3 χ hχ f hb.2 l had hv]
    obtain ⟨hl0, hl0', -⟩ := spectralStripJet_data_line χ hs3 l
    by_cases hlj : l = j
    · rw [hlj, hb.1.1, ite_eq_left rfl, sub_self, zero_div, hβ0, one_mul]
    · rw [hb.1.2.1 j l (Ne.symm hlj)]
      split_ifs with hω
      · have hγl : l.val.2.2.1 ≠ j.val.2.2.1 := fun hγ ↦ hlj (Subtype.ext (Prod.ext hω
          (Prod.ext (hl0.trans hj0.symm) (Prod.ext hγ (hl0'.trans hj0'.symm)))))
        have hd := hsep l hω hγl
        have hfar : 1 / 2 < |(l.val.2.2.1 - j.val.2.2.1) / h| := by
          rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh]
          linarith
        rw [hβz _ hfar, mul_zero]
      · rfl
  have hle := lineFour_lift_norm_le _ (x j) v hq
  have hexp : (1 : ℝ) - 2 * (((1 : ℕ) : ℝ) + (s / 2 - 1)) = -(s - 1) := by
    push_cast
    ring
  calc ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
          (fracEnergy 1 (s / 2 - 1) fun ξ ↦ 1 * ((lineFourBump ((ξ - j.val.2.2.1) / h) : ℝ) : ℂ)
            ).toReal := lineFrac_profile_norm_sq hs2 hs3 had hv
    _ ≤ (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
          (‖(1 : ℂ)‖ ^ 2 * D * h ^ (1 - 2 * (((1 : ℕ) : ℝ) + (s / 2 - 1)))) := by gcongr
    _ = _ := by
        rw [hexp, Real.rpow_neg hh.le, norm_one, one_pow, one_mul, div_eq_mul_inv]
        ring

/-! ## B2: the lift is a limit of Bessel combinations -/

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B2 of #7406, approximation: the isometric lift at
width zero and `1 < s ≤ 3`). `lineSob_section_approx` with `s ≤ 3` in place of `s < 2`: its
proof uses only `s ≤ 3` (one jet of order zero per zero). The lift of the basis vector at `γ` is
the limit of the orthogonal projections onto the spans of the Riesz vectors at finite sets of
zeros of its type, each with profile `∑_t c_t k_{s/2}(· - t)` on nodes `T ∋ γ` solving the Gram
system.
Reconstruction: The paper does not state this; the proof is that of `lineSob_section_approx`,
which is stated for `s < 2` and is not changed. -/
theorem lineSob_section_approx_le_three (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 s) (hs1 : 1 < s) (hs3 : s ≤ 3) :
    ∃ v : Finset (Isolated.spectralLineZeroOrdinates (χ j.val.1) a) → W(s),
      Tendsto v atTop (𝓝 ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val) ∧
      ∀ S, ∃ T : Finset ℝ, j.val.2.2.1 ∈ T ∧ ∃ c : ℝ → ℂ,
        (∀ u ∈ T, ∑ t ∈ T, c t * ((lineTwoScalar F : ℂ) * (besselKernel (s / 2) (u - t) : ℂ)) =
          if u = j.val.2.2.1 then 1 else 0) ∧
        (v S : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star ((χ j.val.1) y : ℂ) * lineSobProfile s T c (L y) := by
  classical
  obtain ⟨hj0, hj0', hjz⟩ := spectralStripJet_data_line χ hs3 j
  let Z := Isolated.spectralLineZeroOrdinates (χ j.val.1) a
  let p : Z := ⟨j.val.2.2.1, hjz⟩
  let R : ℝ → W(s) := lineSobRiesz hs1 (χ j.val.1)
  let nodes : Finset Z → Finset ℝ := fun S ↦ (insert p S).map (Function.Embedding.subtype _)
  have hnodes (S : Finset Z) {u : ℝ} (hu : u ∈ nodes S) : ∃ q : Z, q.val = u := by
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hu
    exact ⟨q, rfl⟩
  let V : Finset Z → Submodule ℂ W(s) := fun S ↦ Submodule.span ℂ (R '' ↑(nodes S))
  have (S : Finset Z) : FiniteDimensional ℂ (V S) :=
    Module.Finite.span_of_finite ℂ ((nodes S).finite_toSet.image _)
  have (S : Finset Z) : CompleteSpace (V S) := FiniteDimensional.completeSpace ℂ (V S)
  let N := globalThetaSobolev F a hI hs
  let y := (N.quotientEquivOrthogonal (x j)).val
  have hmono : Monotone V := by
    intro S S' h
    refine Submodule.span_mono (Set.image_mono ?_)
    intro u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_map.mpr ⟨q, Finset.insert_subset_insert p h hq, rfl⟩
  have hRN (u : ℝ) (hu : ∃ q : Z, q.val = u) : R u ∈ Nᗮ := by
    obtain ⟨q, rfl⟩ := hu
    exact lineSobRiesz_mem_orthogonal a hα hI hs hs1 hs3 χ f hb.2 j.val.1 q
  refine ⟨fun S ↦ (V S).starProjection y, ?_, fun S ↦ ?_⟩
  · have ht := Submodule.starProjection_tendsto_closure_iSup V hmono y
    let K := (⨆ S, V S).topologicalClosure
    have hKN : K ≤ Nᗮ := Submodule.topologicalClosure_minimal _
      (iSup_le fun S ↦ Submodule.span_le.mpr (by
        rintro _ ⟨u, hu, rfl⟩
        exact hRN u (hnodes S hu))) (Submodule.isClosed_orthogonal N)
    have hmem (q : Z) : R q.val ∈ K := by
      refine (⨆ S, V S).le_topologicalClosure (le_iSup V {q} (Submodule.subset_span ?_))
      exact ⟨q.val, Finset.mem_map.mpr ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self q),
        rfl⟩, rfl⟩
    have horth (l : SpectralStripJetIndex χ a 0 s) (hω : l.val.1 ≠ j.val.1) (v : W(s))
        (hv : v ∈ K) : ⟪lineSobRiesz hs1 (χ l.val.1) l.val.2.2.1, v⟫_ℂ = 0 := by
      obtain ⟨k, hk⟩ := lineMid_exists_ne χ hχ hω
      have hle : K ≤ (ℂ ∙ lineSobRiesz hs1 (χ l.val.1) l.val.2.2.1)ᗮ :=
        Submodule.topologicalClosure_minimal _ (iSup_le fun S ↦ Submodule.span_le.mpr (by
          rintro _ ⟨u, -, rfl⟩
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
            (lineSobRiesz_inner_of_ne hs1 k hk _ _))) (Submodule.isClosed_orthogonal _)
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hv)
    have hfix := lineSob_starProjection_lift a hα hI hs hs1 hs3 χ x f hb j K hKN hmem horth
    rwa [hfix] at ht
  · have hγ : j.val.2.2.1 ∈ nodes S := Finset.mem_map.mpr ⟨p, Finset.mem_insert_self p S, rfl⟩
    obtain ⟨c, hc⟩ := lineSob_exists_coeffs hs1 (χ j.val.1) (nodes S)
      ((V S).starProjection_apply_mem y)
    refine ⟨nodes S, hγ, c, ?_, ?_⟩
    · refine lineSob_gram_system a hα hI hs hs1 hs3 χ x f hb j (V S) (nodes S)
        (fun u hu ↦ ?_) (fun u hu ↦ Submodule.subset_span ⟨u, hu, rfl⟩) c hc
      obtain ⟨q, rfl⟩ := hnodes S hu
      exact q.property
    · change ((V S).starProjection y : C𝔽 → ℂ) =ᵐ[μ𝔽] _
      rw [hc]
      exact lineSobRiesz_sum_ae hs1 (χ j.val.1) (nodes S) c

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the Bessel combinations at width zero and `2 < s < 4`).
A vector `conj η · (lineSobProfile s T c ∘ L)` has the admissible profile
`c_F · ∑_t c_t k_{s/2}(· - t)`, `c_F = lineTwoScalar F`.
Reconstruction: The paper does not state this; `besselKernel_fracAdmissible` and
`angularInvFourier_besselInterp`. -/
theorem lineFrac_besselInterp_hasProfile {s : ℝ} (hs2 : 2 < s) (hs4 : s < 4)
    (η : PontryaginDual C𝔽) (T : Finset ℝ) (c : ℝ → ℂ) {v : W(s)}
    (hv : (v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * lineSobProfile s T c (L y)) :
    FracAdmissible 1 (s / 2 - 1)
        (fun ξ ↦ ((lineTwoScalar F : ℝ) : ℂ) * besselInterp (s / 2) T c ξ) ∧
      LineSobHasProfile s η v
        (fun ξ ↦ ((lineTwoScalar F : ℝ) : ℂ) * besselInterp (s / 2) T c ξ) := by
  have hσ : 1 / 2 < s / 2 := by linarith
  have hk (t : ℝ) : FracAdmissible 1 (s / 2 - 1) (fun ξ ↦ (besselKernel (s / 2) (ξ - t) : ℂ)) := by
    have h := besselKernel_fracAdmissible (m := 1) (δ := s / 2 - 1) (by linarith) (by linarith)
      (by push_cast; linarith) t
    rwa [lineFrac_exponent] at h
  have hI : FracAdmissible 1 (s / 2 - 1) (besselInterp (s / 2) T c) :=
    lineFrac_admissible_finsetSum T fun t _ ↦ lineFrac_admissible_const_mul (c t) (hk t)
  refine ⟨lineFrac_admissible_const_mul _ hI, ?_⟩
  have hprof (τ : ℝ) : lineFourLogProfile F
      (fun ξ ↦ ((lineTwoScalar F : ℝ) : ℂ) * besselInterp (s / 2) T c ξ) τ =
      lineSobProfile s T c τ := by
    rw [lineFourLogProfile, angularInvFourier_const_mul_apply,
      angularInvFourier_besselInterp hσ]
    have hc : ((lineTwoScalar F : ℝ) : ℂ) ≠ 0 := by exact_mod_cast lineTwoScalar_pos.ne'
    simp only [besselInterpProfile, lineSobProfile, neg_mul]
    push_cast
    field_simp
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring_nf
  filter_upwards [hv] with y hy
  rw [hy, hprof]

/-! ## B2: localization of the lifts -/

/-- Along approximants `v_n → u = S_a x_j` with admissible profiles `ψ_n`, the vectors `w_n` with
profiles `μ ψ_n`, for a `C²` multiplier `μ` with bounded derivatives that vanishes at the
ordinate of `j`, satisfy `⟪v_n, w_n⟫ → 0`: they converge to a vector of the theta subspace, since
at `s ≤ 3` the coordinates are values and `μ ψ_n` keeps the vanishing of the coordinates of `u`. -/
private theorem lineFrac_inner_tendsto (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 2 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 s) {v : ℕ → W(s)} {ψ : ℕ → ℝ → ℂ}
    (hv : Tendsto v atTop (𝓝 ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val))
    (hψ : ∀ n, FracAdmissible 1 (s / 2 - 1) (ψ n))
    (hprof : ∀ n, LineSobHasProfile s (χ j.val.1) (v n) (ψ n))
    {μ : ℝ → ℂ} (hμC : ContDiff ℝ 2 μ) {B : ℝ} (hμB : ∀ i ≤ 2, ∀ ξ, ‖iteratedDeriv i μ ξ‖ ≤ B)
    (hμ0 : μ j.val.2.2.1 = 0) {w : ℕ → W(s)}
    (hw : ∀ n, LineSobHasProfile s (χ j.val.1) (w n) (fun ξ ↦ μ ξ * ψ n ξ)) :
    Tendsto (fun n ↦ ⟪v n, w n⟫_ℂ) atTop (𝓝 0) := by
  classical
  have hδ0 : 0 ≤ s / 2 - 1 := by linarith
  have hδ1 : s / 2 - 1 < 1 := by linarith
  set N := globalThetaSobolev F a hI hs with hN
  obtain ⟨u, hu⟩ : ∃ u, u = (N.quotientEquivOrthogonal (x j)).val := ⟨_, rfl⟩
  rw [← hu] at hv
  have huN : u ∈ Nᗮ := hu ▸ (N.quotientEquivOrthogonal (x j)).property
  have hmk : N.mkQ u = x j := by
    rw [hu, Submodule.mkQ_apply, ← N.quotientEquivOrthogonal_symm_eq_mk _
      (N.quotientEquivOrthogonal (x j)).property]
    exact N.quotientEquivOrthogonal.symm_apply_apply (x j)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hμB 0 (by norm_num) 0)
  have hadm (n : ℕ) : FracAdmissible 1 (s / 2 - 1) (fun ξ ↦ μ ξ * ψ n ξ) :=
    fracAdmissible_mul hδ0 hδ1 hμC hμB (hψ n)
  obtain ⟨C₀, hC₀, hG3⟩ := fracEnergy_mul_le (m := 1) hδ0 hδ1 0
  have hκ : 0 < (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ := by
    have := lineTwoScalar_pos (F := F)
    positivity
  have hmul {φ : ℝ → ℂ} (hφ : FracAdmissible 1 (s / 2 - 1) φ) :
      (fracEnergy 1 (s / 2 - 1) (fun ξ ↦ μ ξ * φ ξ)).toReal ≤
        C₀ * B ^ 2 * (fracEnergy 1 (s / 2 - 1) φ).toReal := by
    have h := hG3 (μ := μ) (ψ := φ) (B := B ^ 2) (γ := 0) hμC (fun i hi x ↦ by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hμB i hi x) 2) hφ
    simp only [mul_zero, pow_zero, ENNReal.ofReal_one, one_mul] at h
    rw [← fracEnergy_eq_lintegral_fracDensity hφ.1] at h
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ.2.2.2) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  have hint (n : ℕ) : Integrable (ψ n) := by simpa using (hψ n).2.1 0 (by norm_num)
  have hintμ (n : ℕ) : Integrable (fun ξ ↦ μ ξ * ψ n ξ) := by
    simpa using (hadm n).2.1 0 (by norm_num)
  set Lc := Real.sqrt (C₀ * B ^ 2) with hLc
  -- The `w n` are Cauchy.
  have hlip (n k : ℕ) : ‖w n - w k‖ ≤ Lc * ‖v n - v k‖ := by
    have hdv := lineSob_profile_sub (hint n) (hint k) (hprof n) (hprof k)
    have hdw := lineSob_profile_congr
      (fun ξ ↦ by ring : ∀ ξ, μ ξ * ψ n ξ - μ ξ * ψ k ξ = μ ξ * (ψ n ξ - ψ k ξ))
      (lineSob_profile_sub (hintμ n) (hintμ k) (hw n) (hw k))
    have hd := lineFrac_admissible_sub (hψ n) (hψ k)
    have hmd := fracAdmissible_mul hδ0 hδ1 hμC hμB hd
    have e1 := lineFrac_profile_norm_sq hs2 hs3 hd hdv
    have e2 := lineFrac_profile_norm_sq hs2 hs3 hmd hdw
    have hE := hmul hd
    have h2 : ‖w n - w k‖ ^ 2 ≤ (Lc * ‖v n - v k‖) ^ 2 := by
      rw [e2, mul_pow, hLc, Real.sq_sqrt (by positivity), e1]
      calc (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
            (fracEnergy 1 (s / 2 - 1) fun ξ ↦ μ ξ * (ψ n ξ - ψ k ξ)).toReal ≤
            (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
              (C₀ * B ^ 2 * (fracEnergy 1 (s / 2 - 1) fun ξ ↦ ψ n ξ - ψ k ξ).toReal) :=
            mul_le_mul_of_nonneg_left hE hκ.le
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hwc : CauchySeq w := by
    have hvc := hv.cauchySeq
    rw [Metric.cauchySeq_iff] at hvc ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hvc (ε / (Lc + 1)) (by positivity)
    refine ⟨N₀, fun n hn k hk ↦ ?_⟩
    have h1 := hN₀ n hn k hk
    rw [dist_eq_norm] at h1 ⊢
    calc ‖w n - w k‖ ≤ Lc * ‖v n - v k‖ := hlip n k
      _ ≤ (Lc + 1) * ‖v n - v k‖ := by nlinarith [norm_nonneg (v n - v k)]
      _ < (Lc + 1) * (ε / (Lc + 1)) := by gcongr
      _ = ε := by
          have : Lc + 1 ≠ 0 := by have := Real.sqrt_nonneg (C₀ * B ^ 2); linarith
          field_simp
  obtain ⟨wl, hwl⟩ := cauchySeq_tendsto_of_complete hwc
  -- The limit lies in the theta subspace.
  have hvl (l : SpectralStripJetIndex χ a 0 s) :
      Tendsto (fun n ↦ f l (N.mkQ (v n))) atTop (𝓝 (f l (x j))) := by
    rw [← hmk]
    exact ((((f l).comp N.mkQL).continuous.tendsto u).comp hv)
  have hzero (l : SpectralStripJetIndex χ a 0 s) :
      Tendsto (fun n ↦ f l (N.mkQ (w n))) atTop (𝓝 0) := by
    have heq (n : ℕ) : f l (N.mkQ (w n)) = μ l.val.2.2.1 * f l (N.mkQ (v n)) := by
      rw [lineFrac_coord a hα hI hs hs2 hs3 χ hχ f hb.2 l (hadm n) (hw n),
        lineFrac_coord a hα hI hs hs2 hs3 χ hχ f hb.2 l (hψ n) (hprof n)]
      split_ifs <;> simp
    simp_rw [heq]
    have h := (hvl l).const_mul (μ l.val.2.2.1)
    have h0 : μ l.val.2.2.1 * f l (x j) = 0 := by
      by_cases hlj : l = j
      · rw [hlj, hμ0, zero_mul]
      · rw [hb.1.2.1 j l (Ne.symm hlj), mul_zero]
    rwa [h0] at h
  have hcoordlim (l : SpectralStripJetIndex χ a 0 s) : f l (N.mkQ wl) = 0 :=
    tendsto_nhds_unique ((((f l).comp N.mkQL).continuous.tendsto wl).comp hwl) (hzero l)
  have hwlN : wl ∈ N := by
    have : N.mkQ wl = 0 := lineMid_eq_of_coords x f hb.1 (w := 0)
      fun l ↦ by rw [hcoordlim l, map_zero]
    exact (Submodule.Quotient.mk_eq_zero N).mp this
  have hlim := Filter.Tendsto.inner (𝕜 := ℂ) hv hwl
  rwa [Submodule.inner_left_of_mem_orthogonal hwlN huN] at hlim

/-- The cut-off defect: if `v` has profile `ψ` and `w` has profile `(1 - e) ψ`, then
`fracEnergy ψ ≤ fracEnergy (e ψ) + 2 (2π c) |⟪v, w⟫|`, since `v - w` has profile `e ψ` and
`‖v‖² = ‖v - w‖² + 2 Re ⟪v, w⟫ - ‖w‖²`. -/
private theorem lineFrac_energy_le_cutoff {s : ℝ} (hs2 : 2 < s) (hs3 : s ≤ 3)
    {η : PontryaginDual C𝔽} {v w : W(s)} {ψ e : ℝ → ℂ}
    (hψ : FracAdmissible 1 (s / 2 - 1) ψ)
    (h1 : FracAdmissible 1 (s / 2 - 1) (fun ξ ↦ (1 - e ξ) * ψ ξ))
    (h2 : FracAdmissible 1 (s / 2 - 1) (fun ξ ↦ e ξ * ψ ξ))
    (hv : LineSobHasProfile s η v ψ) (hw : LineSobHasProfile s η w (fun ξ ↦ (1 - e ξ) * ψ ξ)) :
    fracEnergy 1 (s / 2 - 1) ψ ≤ fracEnergy 1 (s / 2 - 1) (fun ξ ↦ e ξ * ψ ξ) +
      ENNReal.ofReal (2 * (2 * Real.pi * (lineTwoScalar F : ℝ)) * ‖⟪v, w⟫_ℂ‖) := by
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  have hd := lineSob_profile_congr (fun ξ ↦ by ring : ∀ ξ, ψ ξ - (1 - e ξ) * ψ ξ = e ξ * ψ ξ)
    (lineSob_profile_sub (by simpa using hψ.2.1 0 (by norm_num))
      (by simpa using h1.2.1 0 (by norm_num)) hv hw)
  have n1 := lineFrac_profile_norm_sq hs2 hs3 hψ hv
  have n3 := lineFrac_profile_norm_sq hs2 hs3 h2 hd
  have hsq : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, w⟫_ℂ + ‖w‖ ^ 2 := norm_sub_sq v w
  have hre : RCLike.re ⟪v, w⟫_ℂ ≤ ‖⟪v, w⟫_ℂ‖ := RCLike.re_le_norm _
  have hκ : 0 < 2 * Real.pi * (lineTwoScalar F : ℝ) := by positivity
  have hreal : (fracEnergy 1 (s / 2 - 1) ψ).toReal ≤
      (fracEnergy 1 (s / 2 - 1) (fun ξ ↦ e ξ * ψ ξ)).toReal +
        2 * (2 * Real.pi * (lineTwoScalar F : ℝ)) * ‖⟪v, w⟫_ℂ‖ := by
    have hv2 : ‖v‖ ^ 2 ≤ ‖v - w‖ ^ 2 + 2 * ‖⟪v, w⟫_ℂ‖ := by nlinarith [sq_nonneg ‖w‖]
    rw [n1, n3] at hv2
    have := mul_le_mul_of_nonneg_left hv2 hκ.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul, one_mul] at this
    linarith
  rw [← ENNReal.ofReal_toReal hψ.2.2.2, ← ENNReal.ofReal_toReal h2.2.2.2,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B2 of #7406, definition: the localization of the
lifts at width zero and `2 < s ≤ 3`). The vector `u` is localized at `γ` with rate `θ`
for `η`: it is approximated, to every precision `ε`, by vectors with admissible profiles whose
energy at distance `k ≤ K` from `γ` is at most `θ^k` times their energy, up to `ε`
(`LineFourLocalized` at `2 < s ≤ 3`).
Reconstruction: The paper does not use this; it is the localization hypothesis of the backward
direction of #7406 (scope note, chunk B2), with the Gagliardo form of the norm. -/
def LineFracLocalized (s : ℝ) (η : PontryaginDual C𝔽) (u : W(s)) (γ θ : ℝ) : Prop :=
  ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∃ (ψ : ℝ → ℂ) (v : W(s)), FracAdmissible 1 (s / 2 - 1) ψ ∧
    LineSobHasProfile s η v ψ ∧ ‖v - u‖ ≤ ε ∧
    ∀ k ≤ K, (fracTail 1 (s / 2 - 1) ψ γ k).toReal ≤
      θ ^ k * (fracEnergy 1 (s / 2 - 1) ψ).toReal + ε

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B2 of the backward direction of #7406,
localization, at `2 < s ≤ 3`). At width zero and `2 < s ≤ 3` there is one rate
`θ ∈ (0, 1)`, independent of the configuration of the zeros, such that the isometric lift
`S_a x_j` of every basis vector is localized at the ordinate of `j` with rate `θ`. The lift is a
limit of Bessel combinations `∑ c_t k_{s/2}(· - t)` (`lineSob_section_approx_le_three`,
`besselKernel_fracAdmissible`). Cutting them off at distance `R` keeps the coordinates (all jets
have order zero), so `fracEnergy ψ ≤ fracEnergy (η_R ψ) + d_R` with defects `d_R → 0`
(`lineFrac_inner_tendsto`), and the non-local hole-filling step `fracEnergy_cutoff_hole` with the
discrete Lyapunov argument `tail_iterate_nonlocal` gives the rate
`θ = 1 - (1 - q)/(1 + C)`, where `C`, `q` depend on `s` and the cut-offs only.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
hole-filling argument of the scope note for #7406 (chunks G4, G5, B2) with the Gagliardo form of
the norm, whose jump kernel has an exponential tail. -/
theorem lineFrac_localized (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 2 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ j : SpectralStripJetIndex χ a 0 s,
      LineFracLocalized s (χ j.val.1)
        ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val j.val.2.2.1 θ := by
  classical
  have hδ0 : 0 ≤ s / 2 - 1 := by linarith
  have hδ1 : s / 2 - 1 < 1 := by linarith
  obtain ⟨Bc, hBc, hcut⟩ := lineFrac_cutoff
  obtain ⟨C, q, hC, hq0, hq1, hhole⟩ := fracEnergy_cutoff_hole (m := 1) hδ0 hδ1 Bc
  have hr0 : 0 < (1 - q) / (1 + C) := div_pos (by linarith) (by linarith)
  have hr1 : (1 - q) / (1 + C) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨1 - (1 - q) / (1 + C), by linarith, by linarith, fun j K ε hε ↦ ?_⟩
  set γ := j.val.2.2.1 with hγ
  set u := ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val with hu
  -- Approximants from the Bessel combinations.
  obtain ⟨vS, hvS, hSprof⟩ := lineSob_section_approx_le_three a hα hI hs χ hχ x f hb j
    (by linarith) hs3
  have hseq (n : ℕ) : ∃ S, ‖vS S - u‖ ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨S, hS⟩ := (hvS.eventually
      (Metric.closedBall_mem_nhds u (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))).exists
    have h := Metric.mem_closedBall.mp hS
    exact ⟨S, by rwa [dist_eq_norm] at h⟩
  choose Sn hSn using hseq
  set v : ℕ → W(s) := fun n ↦ vS (Sn n) with hvdef
  have hvlim : Tendsto v atTop (𝓝 u) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n ↦ norm_nonneg _) hSn tendsto_one_div_add_atTop_nhds_zero_nat)
  have hrep (n : ℕ) : ∃ ψ, FracAdmissible 1 (s / 2 - 1) ψ ∧
      LineSobHasProfile s (χ j.val.1) (v n) ψ := by
    obtain ⟨T, -, c, -, hae⟩ := hSprof (Sn n)
    exact ⟨_, lineFrac_besselInterp_hasProfile hs2 (by linarith) _ T c hae⟩
  choose ψ hψ hprof using hrep
  -- The cut-offs at every integer radius.
  have hcutR (R : ℕ) := hcut γ R (Nat.cast_nonneg R)
  choose η hηC hηB h1ηB hin hout using hcutR
  have h1ηC (R : ℕ) : ContDiff ℝ 2 (fun ξ ↦ 1 - η R ξ) := contDiff_const.sub (hηC R)
  have hadm1 (R n : ℕ) : FracAdmissible 1 (s / 2 - 1) (fun ξ ↦ (1 - η R ξ) * ψ n ξ) :=
    fracAdmissible_mul hδ0 hδ1 (h1ηC R) (h1ηB R) (hψ n)
  have hadm2 (R n : ℕ) : FracAdmissible 1 (s / 2 - 1) (fun ξ ↦ η R ξ * ψ n ξ) :=
    fracAdmissible_mul hδ0 hδ1 (hηC R) (hηB R) (hψ n)
  have hwex (R n : ℕ) : ∃ w : W(s),
      LineSobHasProfile s (χ j.val.1) w (fun ξ ↦ (1 - η R ξ) * ψ n ξ) :=
    lineFrac_exists_profile hs2 (by linarith) _ (hadm1 R n)
  choose w hw using hwex
  -- The defects tend to zero.
  set d : ℕ → ℕ → ℝ := fun R n ↦
    2 * (2 * Real.pi * (lineTwoScalar F : ℝ)) * ‖⟪v n, w R n⟫_ℂ‖ with hd
  have hd0 (R n : ℕ) : 0 ≤ d R n := by
    have := lineTwoScalar_pos (F := F)
    simp only [hd]
    positivity
  have hd_tend (R : ℕ) : Tendsto (fun n ↦ d R n) atTop (𝓝 0) := by
    have hm0 : 1 - η R γ = 0 := by
      rw [hin R γ (by rw [sub_self, abs_zero]; positivity), sub_self]
    have hlim := lineFrac_inner_tendsto a hα hI hs hs2 hs3 χ hχ x f hb j hvlim hψ hprof
      (h1ηC R) (h1ηB R) hm0 (hw R)
    have h2 := hlim.norm.const_mul (2 * (2 * Real.pi * (lineTwoScalar F : ℝ)))
    simpa [hd] using h2
  have hsum : Tendsto (fun n ↦ ∑ R ∈ Finset.range K, d R n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range K) fun R _ ↦ hd_tend R
  have hdist : Tendsto (fun n ↦ ‖v n - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hvlim
  obtain ⟨n, hn1, hn2⟩ := ((hsum.eventually (Iic_mem_nhds hε)).and
    (hdist.eventually (Iic_mem_nhds hε))).exists
  refine ⟨ψ n, v n, hψ n, hprof n, hn2, fun k hk ↦ ?_⟩
  -- Hole filling for `ψ n`.
  obtain ⟨hsa, htail, hen⟩ := lineFrac_shell_toReal_facts (hψ n) γ
  have hfin (i : ℕ) : fracShell 1 (s / 2 - 1) (ψ n) γ i ≠ ⊤ :=
    ne_top_of_le_ne_top (hψ n).2.2.2 (lineFrac_shell_le_energy (hψ n).1 γ i)
  set E := (fracEnergy 1 (s / 2 - 1) (ψ n)).toReal with hE
  set dd : ℕ → ℝ := fun R ↦ if R < K then d R n else E with hdd
  have hdd0 (R : ℕ) : 0 ≤ dd R := by
    simp only [hdd]
    split_ifs
    · exact hd0 R n
    · exact ENNReal.toReal_nonneg
  have hstep (R : ℕ) : ∑' i : ℕ, (fracShell 1 (s / 2 - 1) (ψ n) γ (i + (R + 1))).toReal ≤
      C * ∑ i ∈ Finset.range (R + 1), q ^ (R - i) * (fracShell 1 (s / 2 - 1) (ψ n) γ i).toReal +
        dd R := by
    rw [htail (R + 1)]
    have hS0 : 0 ≤ C * ∑ i ∈ Finset.range (R + 1),
        q ^ (R - i) * (fracShell 1 (s / 2 - 1) (ψ n) γ i).toReal :=
      mul_nonneg hC (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hq0.le _)
        ENNReal.toReal_nonneg)
    by_cases hR : R < K
    · simp only [hdd, hR, ↓reduceIte]
      have hG := hhole γ R (hηC R) (hηB R) (hin R) (hout R) (hψ n)
      have hdef := lineFrac_energy_le_cutoff hs2 hs3 (hψ n) (hadm1 R n) (hadm2 R n) (hprof n)
        (hw R n)
      have hcomb : fracEnergy 1 (s / 2 - 1) (fun ξ ↦ η R ξ * ψ n ξ) +
          fracTail 1 (s / 2 - 1) (ψ n) γ ((R : ℝ) + 1) ≤
          fracEnergy 1 (s / 2 - 1) (fun ξ ↦ η R ξ * ψ n ξ) +
            (ENNReal.ofReal (d R n) + ENNReal.ofReal C * ∑ i ∈ Finset.range (R + 1),
              ENNReal.ofReal (q ^ (R - i)) * fracShell 1 (s / 2 - 1) (ψ n) γ i) := by
        refine hG.trans ?_
        rw [← add_assoc]
        exact add_le_add_left hdef _
      have hT := ENNReal.le_of_add_le_add_left (hadm2 R n).2.2.2 hcomb
      have hrhs : ENNReal.ofReal (d R n) + ENNReal.ofReal C * ∑ i ∈ Finset.range (R + 1),
          ENNReal.ofReal (q ^ (R - i)) * fracShell 1 (s / 2 - 1) (ψ n) γ i ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i))⟩
      have h2 := ENNReal.toReal_mono hrhs hT
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i))),
        ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ ↦
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i),
        ENNReal.toReal_ofReal (hd0 R n), ENNReal.toReal_ofReal hC] at h2
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hq0.le _)] at h2
      push_cast
      linarith
    · simp only [hdd, hR, ↓reduceIte]
      have : (fracTail 1 (s / 2 - 1) (ψ n) γ ((R + 1 : ℕ) : ℝ)).toReal ≤ E :=
        ENNReal.toReal_mono (hψ n).2.2.2 (lineFrac_tail_le_energy (hψ n).1 γ _)
      linarith
  have hit := tail_iterate_nonlocal hC hq0.le hq1 (fun i ↦ ENNReal.toReal_nonneg) hdd0 hsa
    hstep k
  rw [htail k, hen] at hit
  refine hit.trans (add_le_add le_rfl (le_trans ?_ hn1))
  calc ∑ R ∈ Finset.range k, dd R = ∑ R ∈ Finset.range k, d R n :=
        Finset.sum_congr rfl fun R hR ↦ by
          simp only [hdd, lt_of_lt_of_le (Finset.mem_range.mp hR) hk, ↓reduceIte]
    _ ≤ ∑ R ∈ Finset.range K, d R n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun R _ _ ↦ hd0 R n

end Line

/-! ## B3: the output of a profile vector and the row bound -/

section Row

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

/-- Convolution by the test of a vector `conj η · (U ∘ L)` of `W(s)`, minus a multiple of it, is
`conj η` times the output profile (`lineFour_output_ae`, private, at every order `s`). -/
private theorem lineSob_output_ae {s : ℝ} (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ s)
    (φ : BruhatCompactSupport C𝔽) (η : PontryaginDual C𝔽) (Mz : ℂ) (v : W(s)) (U : ℝ → ℂ)
    (hv : (v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * U (L y)) :
    ((hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ v - Mz • v : W(s)) :
        C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * outputProfile η φ Mz U (L y) := by
  have hac := lineTwo_ac (F := F) 0 s
  have hA := hardySobolevTestAction_apply μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ v
  have hconv (x₀ : C𝔽) :
      lcaConvolution μ𝔽 φ.val v x₀ =
        star (η x₀ : ℂ) * ∫ y, φ.val y * (η y : ℂ) * U (L x₀ - L y) ∂μ𝔽 := by
    have hq := (quasiMeasurePreserving_div_left μ𝔽 x₀).ae_eq_comp hv
    unfold lcaConvolution
    rw [← integral_const_mul]
    refine integral_congr_ae (hq.mono fun y hy ↦ ?_)
    simp only [Function.comp_apply] at hy
    dsimp only
    rw [show y⁻¹ * x₀ = x₀ / y by rw [div_eq_mul_inv, mul_comm], hy, lineTwo_star_char_div,
      lineTwo_logNorm_div]
    ring
  filter_upwards [hac.ae_le (Lp.coeFn_sub
      (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ v) (Mz • v)),
    hac.ae_le (Lp.coeFn_smul Mz v), hA, hv] with y h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, hconv, h4, smul_eq_mul]
  unfold outputProfile
  ring

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the output of a profile vector at width zero and
`2 < s < 4`). If `v` has the admissible profile `ψ` for `η`, then `A(φ) v - M_z v` has the
profile `(M - M_z) ψ`, where `M = lineMellin η φ` is the Mellin transform of the test on the line.
Reconstruction: The paper does not state this; it is `outputProfile_fourier_of_integrable` read
through Fourier inversion, as `lineFour_output_profile` at order four. -/
theorem lineFrac_output_profile {s : ℝ} (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ s) (hs2 : 2 < s)
    (hs4 : s < 4) (φ : BruhatCompactSupport C𝔽) (η : PontryaginDual C𝔽) (Mz : ℂ) {v : W(s)}
    {ψ : ℝ → ℂ} (hψ : FracAdmissible 1 (s / 2 - 1) ψ) (hv : LineSobHasProfile s η v ψ) :
    LineSobHasProfile s η
      (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ v - Mz • v)
      (fun ξ ↦ (lineMellin η φ ξ - Mz) * ψ ξ) := by
  obtain ⟨hm, hUi, hinv, -, -⟩ := lineFrac_angularInvFourier_facts hs2 hs4 hψ
  have hψi : Integrable ψ := by simpa using hψ.2.1 0 (by norm_num)
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  set P := lineFourLogProfile F ψ with hP
  have hPc : Continuous P :=
    continuous_const.mul (continuous_const.mul (continuous_integral_mul_cexp_neg hψi))
  have hPi : Integrable P := hUi.const_mul _
  have hPb (τ : ℝ) : ‖P τ‖ ≤ (lineTwoScalar F : ℝ)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ ξ, ‖ψ ξ‖) := by
    simp only [hP, lineFourLogProfile, angularInvFourier, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    gcongr
    · rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (ae_of_all _ fun ξ ↦ ?_)))
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨-, hOc, hOi, hOf⟩ := outputProfile_fourier_of_integrable η φ Mz hPc hPi hPb
  have hPf (ξ : ℝ) : ∫ τ, P τ * Complex.exp (↑(ξ * τ) * Complex.I) =
      (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * ψ ξ := by
    simp only [hP, lineFourLogProfile]
    simp_rw [mul_assoc]
    rw [integral_const_mul, hinv ξ]
  have hMb (ξ : ℝ) : ‖lineMellin η φ ξ - Mz‖ ≤ (∫ g, ‖φ.val g‖ ∂μ𝔽) + ‖Mz‖ :=
    by linarith [lineMellin_norm_le η φ ξ, norm_sub_le (lineMellin η φ ξ) Mz]
  have hMc : Continuous (lineMellin η φ) := (lineMellin_C1 η φ).1.continuous
  have hTi : Integrable (fun ξ ↦ ∫ τ, outputProfile η φ Mz P τ *
      Complex.exp (↑(ξ * τ) * Complex.I)) := by
    simp_rw [hOf, hPf]
    refine (hψi.norm.const_mul (((∫ g, ‖φ.val g‖ ∂μ𝔽) + ‖Mz‖) *
      (lineTwoScalar F : ℝ)⁻¹)).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      mul_assoc]
    exact mul_le_mul_of_nonneg_right (hMb ξ) (by positivity)
  have hO (τ : ℝ) : outputProfile η φ Mz P τ =
      lineFourLogProfile F (fun ξ ↦ (lineMellin η φ ξ - Mz) * ψ ξ) τ := by
    have h := fourierInv_angular hOi hOc hTi τ
    simp_rw [hOf, hPf] at h
    have h2π : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hcC : ((lineTwoScalar F : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    unfold lineFourLogProfile angularInvFourier
    have e : ∫ ξ, (lineMellin η φ ξ - Mz) * ((((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * ψ ξ) *
        Complex.exp (↑(-(ξ * τ)) * Complex.I) = (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ξ, (lineMellin η φ ξ - Mz) * ψ ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      ring
    rw [e] at h
    rw [show outputProfile η φ Mz P τ =
      (2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi * outputProfile η φ Mz P τ) by field_simp, ← h]
    ring
  filter_upwards [lineSob_output_ae hI hs φ η Mz v P hv] with y hy
  rw [hy, hO]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B3 of the backward direction of #7406 at
`2 < s ≤ 3`, the core estimate). There is `C₃`, depending on `s` and `N` only, with the following
property. Let `u` be localized at `γ` with rate `θ ∈ (0, 1)` for `η`, and let `T` be a continuous
map that multiplies admissible profiles of `η` by a `C²` function `μ` whose derivatives of order
`≤ 2` satisfy `|μ^(i)(ξ)|² ≤ B (1 + |ξ - γ|)^{2N}` and `|μ^(i)(ξ)|² ≤ B'`. Then
`‖T u‖² ≤ C₃ B (∑ (k + 2)^{2N} θ^k) ‖u‖²`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is
`lineFour_apply_norm_sq_le_of_localized` with the multiplier bound `fracEnergy_mul_le_min`. -/
theorem lineFrac_apply_norm_sq_le_of_localized {s : ℝ} (hs2 : 2 < s) (hs3 : s ≤ 3) (N : ℕ) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {η : PontryaginDual C𝔽} {u : W(s)} {γ θ : ℝ}, 0 < θ → θ < 1 →
      LineFracLocalized s η u γ θ → ∀ (T : W(s) → W(s)), Continuous T → ∀ {μ : ℝ → ℂ},
      ContDiff ℝ 2 μ → ∀ {B B' : ℝ},
      (∀ i ≤ 2, ∀ ξ, ‖iteratedDeriv i μ ξ‖ ^ 2 ≤ B * (1 + |ξ - γ|) ^ (2 * N)) →
      (∀ i ≤ 2, ∀ ξ, ‖iteratedDeriv i μ ξ‖ ^ 2 ≤ B') →
      (∀ ψ v, FracAdmissible 1 (s / 2 - 1) ψ → LineSobHasProfile s η v ψ →
        LineSobHasProfile s η (T v) (fun ξ ↦ μ ξ * ψ ξ)) →
      ‖T u‖ ^ 2 ≤ C₃ * B * (∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k) * ‖u‖ ^ 2 := by
  have hδ0 : 0 ≤ s / 2 - 1 := by linarith
  have hδ1 : s / 2 - 1 < 1 := by linarith
  obtain ⟨C₃, hC₃, hG⟩ := fracEnergy_mul_le_min (m := 1) hδ0 hδ1 N
  refine ⟨C₃, hC₃, fun {η u γ θ} hθ0 hθ1 hloc T hTc μ hμC B B' hμ hμ' hT ↦ ?_⟩
  have hc : 0 < (lineTwoScalar F : ℝ) := lineTwoScalar_pos
  set κc : ℝ := (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ with hκc
  have hκc0 : 0 < κc := by positivity
  have hB0 : 0 ≤ B := by
    have h := hμ 0 (by norm_num) γ
    rw [sub_self, abs_zero, add_zero, one_pow, mul_one] at h
    exact (sq_nonneg _).trans h
  have hB'0 : 0 ≤ B' := (sq_nonneg _).trans (hμ' 0 (by norm_num) 0)
  have hμb : ∀ i ≤ 2, ∀ ξ, ‖iteratedDeriv i μ ξ‖ ≤ Real.sqrt B' := fun i hi ξ ↦ by
    simpa [abs_norm] using Real.abs_le_sqrt (hμ' i hi ξ)
  set S : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k with hS
  have hSs := lineFour_summable_shell hθ0 hθ1 (2 * N)
  -- Step 1: the bound with a finite sum and a tail term, for every `K`.
  have hstep (K : ℕ) : ‖T u‖ ^ 2 ≤ C₃ * (B * ∑ k ∈ Finset.range K,
      ((k : ℝ) + 2) ^ (2 * N) * θ ^ k + B' * θ ^ K) * ‖u‖ ^ 2 := by
    choose ψs vs hψs hvs hdist htail using fun n : ℕ ↦ hloc K (1 / ((n : ℝ) + 1)) (by positivity)
    set P := ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k with hP
    set Q₀ := ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ (2 * N) with hQ₀
    set A := C₃ * (B * P + B' * θ ^ K) with hA
    set Cst := κc * C₃ * (B * Q₀ + B') with hCst
    have hbound (n : ℕ) : ‖T (vs n)‖ ^ 2 ≤ A * ‖vs n‖ ^ 2 + Cst * (1 / ((n : ℝ) + 1)) := by
      set ε := 1 / ((n : ℝ) + 1) with hε
      have hε0 : 0 ≤ ε := by positivity
      have hadm := fracAdmissible_mul hδ0 hδ1 hμC hμb (hψs n)
      have hnormT := lineFrac_profile_norm_sq hs2 hs3 hadm (hT _ _ (hψs n) (hvs n))
      have hnormv := lineFrac_profile_norm_sq hs2 hs3 (hψs n) (hvs n)
      have hE := (hG hμC hμ hμ' (hψs n)).trans (mul_le_mul' le_rfl
        (lineFrac_lintegral_min_weight_le_tails (m := 1) (δ := s / 2 - 1) (ψs n) γ B B' N K))
      have htfin (k : ℕ) : fracTail 1 (s / 2 - 1) (ψs n) γ k ≠ ⊤ :=
        ne_top_of_le_ne_top (hψs n).2.2.2 (lineFrac_tail_le_energy (hψs n).1 γ _)
      have hsumfin : ∑ k ∈ Finset.range K, ENNReal.ofReal (B * ((k : ℝ) + 2) ^ (2 * N)) *
          fracTail 1 (s / 2 - 1) (ψs n) γ k ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htfin k)
      have hrhs : ENNReal.ofReal C₃ * (∑ k ∈ Finset.range K,
          ENNReal.ofReal (B * ((k : ℝ) + 2) ^ (2 * N)) * fracTail 1 (s / 2 - 1) (ψs n) γ k +
          ENNReal.ofReal B' * fracTail 1 (s / 2 - 1) (ψs n) γ K) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
          ⟨hsumfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htfin K)⟩)
      have hE2 := ENNReal.toReal_mono hrhs hE
      rw [ENNReal.toReal_mul, ENNReal.toReal_add hsumfin
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htfin K)),
        ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htfin k),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₃, ENNReal.toReal_ofReal hB'0] at hE2
      have hofr (k : ℕ) : (ENNReal.ofReal (B * ((k : ℝ) + 2) ^ (2 * N))).toReal =
          B * ((k : ℝ) + 2) ^ (2 * N) := ENNReal.toReal_ofReal (by positivity)
      simp only [ENNReal.toReal_mul, hofr] at hE2
      set Qn := (fracEnergy 1 (s / 2 - 1) (ψs n)).toReal with hQn
      have hQn0 : 0 ≤ Qn := ENNReal.toReal_nonneg
      have hsumT : ∑ k ∈ Finset.range K, B * ((k : ℝ) + 2) ^ (2 * N) *
          (fracTail 1 (s / 2 - 1) (ψs n) γ k).toReal ≤ B * (P * Qn + Q₀ * ε) := by
        calc ∑ k ∈ Finset.range K, B * ((k : ℝ) + 2) ^ (2 * N) *
              (fracTail 1 (s / 2 - 1) (ψs n) γ k).toReal
            ≤ ∑ k ∈ Finset.range K, B * ((k : ℝ) + 2) ^ (2 * N) * (θ ^ k * Qn + ε) :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (htail n k (Finset.mem_range.mp hk).le) (by positivity)
          _ = B * (P * Qn + Q₀ * ε) := by
              rw [hP, hQ₀, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
      have htK := htail n K le_rfl
      have hμint : (fracEnergy 1 (s / 2 - 1) (fun ξ ↦ μ ξ * ψs n ξ)).toReal ≤
          C₃ * (B * (P * Qn + Q₀ * ε) + B' * (θ ^ K * Qn + ε)) :=
        hE2.trans (mul_le_mul_of_nonneg_left (add_le_add hsumT
          (mul_le_mul_of_nonneg_left htK hB'0)) hC₃)
      rw [hnormT, hnormv]
      calc κc * (fracEnergy 1 (s / 2 - 1) fun ξ ↦ μ ξ * ψs n ξ).toReal
          ≤ κc * (C₃ * (B * (P * Qn + Q₀ * ε) + B' * (θ ^ K * Qn + ε))) :=
            mul_le_mul_of_nonneg_left hμint hκc0.le
        _ = A * (κc * Qn) + Cst * ε := by rw [hA, hCst]; ring
    have hv_tend : Tendsto vs atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n ↦ norm_nonneg _) hdist tendsto_one_div_add_atTop_nhds_zero_nat
    have hL : Tendsto (fun n ↦ ‖T (vs n)‖ ^ 2) atTop (𝓝 (‖T u‖ ^ 2)) :=
      (((hTc.tendsto u).comp hv_tend).norm).pow 2
    have hR : Tendsto (fun n : ℕ ↦ A * ‖vs n‖ ^ 2 + Cst * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (A * ‖u‖ ^ 2 + Cst * 0)) :=
      ((hv_tend.norm.pow 2).const_mul A).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Cst)
    have := le_of_tendsto_of_tendsto' hL hR hbound
    rwa [mul_zero, add_zero] at this
  -- Step 2: let `K → ∞`.
  have hstep' (K : ℕ) : ‖T u‖ ^ 2 ≤ C₃ * (B * S + B' * θ ^ K) * ‖u‖ ^ 2 := by
    refine (hstep K).trans ?_
    gcongr
    exact hSs.sum_le_tsum _ fun k _ ↦ by positivity
  have hlim : Tendsto (fun K : ℕ ↦ C₃ * (B * S + B' * θ ^ K) * ‖u‖ ^ 2) atTop
      (𝓝 (C₃ * (B * S + B' * 0) * ‖u‖ ^ 2)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul B').const_add
      (B * S)).const_mul C₃ |>.mul_const _
  have := ge_of_tendsto' hlim hstep'
  rw [mul_zero, add_zero] at this
  linarith

set_option maxHeartbeats 400000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (chunk B3 of the backward direction of #7406, the row
bound, at `2 < s ≤ 3`). For a localized lift `u` of a jet at `γ` of type `ω`, and a
test whose Mellin transform of type `ω` decays like `K₀ (1 + |w| + κ)^{-N}` on `|Re w| ≤ 2`, the
row `‖f_j ∘ q‖ ‖G A(φ) u‖` is at most `C_N K₀ (1 + |γ| + κ)^{-N} ‖u‖`, with `C_N` depending on
`s`, `θ`, `N` and `F` only. As `lineFour_row_le`: the projection `G` onto the theta subspace moves
`A(φ) u` at most as far as `A(φ) u - M(γ) u`, the multiplier `M - M(γ)` is bounded by
`lineFour_mellin_multiplier`, and `lineFrac_apply_norm_sq_le_of_localized` sums the shells
against `θ^k`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472); this is the
row bound of the scope note for #7406 (chunk B3) at `2 < s ≤ 3`. -/
theorem lineFrac_row_le (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs2 : 2 < s) (hs3 : s ≤ 3) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : BruhatCompactSupport C𝔽)
      (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
      (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
      (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs)),
      (∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
        (spectralStripJet_memLp χ hα hs j).toLp
          (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) →
      ∀ (j : SpectralStripJetIndex χ a 0 s),
      LineFracLocalized s (χ j.val.1)
        ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val j.val.2.2.1 θ →
      ∀ {κ K₀ : ℝ}, 0 ≤ κ →
      (∀ w : ℂ, |w.re| ≤ 2 →
        (1 + ‖w‖ + κ) ^ N * ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ j.val.1) w g ∂μ𝔽‖ ≤
          K₀) →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖(globalThetaSobolev F a hI hs).starProjection
          (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val)‖ ≤
        C * K₀ / (1 + |j.val.2.2.1| + κ) ^ N *
          ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ := by
  obtain ⟨C₃, hC₃, hloc3⟩ := lineFrac_apply_norm_sq_le_of_localized (F := F) hs2 hs3 N
  set S : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ (2 * N) * θ ^ k with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun k ↦ by positivity
  refine ⟨Real.sqrt ((lineTwoScalar F : ℝ) * besselKernel (s / 2) 0) *
    Real.sqrt (6 * C₃ * S) * 4 ^ N, by positivity,
    fun φ χ x f hf j hloc κ K₀ hκ hK ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val :=
    ⟨_, rfl⟩
  have huN : u ∈ (globalThetaSobolev F a hI hs)ᗮ :=
    hu ▸ ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).property
  rw [← hu]
  rw [← hu] at hloc
  obtain ⟨A, hA⟩ : ∃ A,
      A = hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ := ⟨_, rfl⟩
  rw [← hA]
  obtain ⟨Mz, hMz⟩ : ∃ Mz, Mz = lineMellin (χ j.val.1) φ j.val.2.2.1 := ⟨_, rfl⟩
  obtain ⟨T, hTv⟩ : ∃ T : W(s) → W(s), ∀ v, T v = A v - Mz • v :=
    ⟨fun v ↦ A v - Mz • v, fun v ↦ rfl⟩
  have hTc : Continuous T := by
    rw [show T = fun v ↦ A v - Mz • v from funext hTv]
    exact (map_continuous A).sub (continuous_const_smul Mz)
  obtain ⟨hmC, ⟨Binf, hBinf⟩, hμ⟩ :=
    lineFour_mellin_multiplier (χ j.val.1) φ j.val.2.2.1 hκ hK
  have hK0 : 0 ≤ K₀ := (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)).trans
    (hK 0 (by simp))
  have hY : 0 < 1 + |j.val.2.2.1| + κ := by positivity
  set Bγ : ℝ := 6 * (4 ^ N * K₀) ^ 2 / (1 + |j.val.2.2.1| + κ) ^ (2 * N) with hBγ
  set m : ℝ → ℂ := fun ξ ↦ lineMellin (χ j.val.1) φ ξ - lineMellin (χ j.val.1) φ j.val.2.2.1
    with hm
  have hBi : ∀ i ≤ 2, ∀ ξ, ‖iteratedDeriv i m ξ‖ ^ 2 ≤ Bγ * (1 + |ξ - j.val.2.2.1|) ^ (2 * N) := by
    intro i hi ξ
    have h := hμ ξ
    have h0 := sq_nonneg ‖m ξ‖
    have h1 := sq_nonneg ‖deriv m ξ‖
    have h2 := sq_nonneg ‖iteratedDeriv 2 m ξ‖
    interval_cases i
    · rw [iteratedDeriv_zero]
      linarith
    · rw [iteratedDeriv_one]
      linarith
    · linarith
  have hBi' : ∀ i ≤ 2, ∀ ξ, ‖iteratedDeriv i m ξ‖ ^ 2 ≤ Binf ^ 2 := by
    intro i hi ξ
    obtain ⟨h0, h1, h2⟩ := hBinf ξ
    interval_cases i
    · rw [iteratedDeriv_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    · rw [iteratedDeriv_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hTb := hloc3 hθ0 hθ1 hloc T hTc hmC hBi hBi' (fun ψ v hψ hv ↦ by
    rw [hTv, hMz, hA]
    exact lineFrac_output_profile hI hs hs2 (by linarith) φ (χ j.val.1) _ hψ hv)
  rw [← hS] at hTb
  have hproj : ‖(globalThetaSobolev F a hI hs).starProjection (A u)‖ ≤ ‖T u‖ := by
    rw [hTv]
    exact lineFour_starProjection_le _ (A u) (Mz • u)
      ((globalThetaSobolev F a hI hs)ᗮ.smul_mem Mz huN)
  have hTu' : ‖T u‖ ≤ Real.sqrt (6 * C₃ * S) * (4 ^ N * K₀) /
      (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖ := by
    have hR : 0 ≤ Real.sqrt (6 * C₃ * S) * (4 ^ N * K₀) / (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖ := by
      positivity
    rw [← Real.sqrt_sq (norm_nonneg (T u)), ← Real.sqrt_sq hR]
    refine Real.sqrt_le_sqrt (hTb.trans (le_of_eq ?_))
    have hsq : (Real.sqrt (6 * C₃ * S) * (4 ^ N * K₀) / (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖) ^ 2 =
        6 * C₃ * S * (4 ^ N * K₀) ^ 2 / (1 + |j.val.2.2.1| + κ) ^ (2 * N) * ‖u‖ ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm N 2]
    rw [hsq, hBγ]
    ring
  have hfn : ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ ≤
      Real.sqrt ((lineTwoScalar F : ℝ) * besselKernel (s / 2) 0) := by
    simpa [abs_norm] using Real.abs_le_sqrt
      (lineSob_functional_norm_sq_le a hα hI hs (by linarith) hs3 χ j (f j) (hf j))
  calc ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖(globalThetaSobolev F a hI hs).starProjection (A u)‖ ≤
        Real.sqrt ((lineTwoScalar F : ℝ) * besselKernel (s / 2) 0) *
          (Real.sqrt (6 * C₃ * S) * (4 ^ N * K₀) / (1 + |j.val.2.2.1| + κ) ^ N * ‖u‖) :=
        mul_le_mul hfn (hproj.trans hTu') (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Row


/-! ## B4: assembly at width zero and `2 < s ≤ 3`, from localization -/

section AssemblyLocalized

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

variable (a : ℝ) (hα : (0 : ℝ) ≤ 0) {s : ℝ} (hs : 1 < s)

local notation "hs₀" => (zero_le_one.trans hs.le)
local notation "hI" => (neg_nonpos.mpr hα).trans hα
local notation "Θ₀" => globalThetaSobolev F a hI hs₀
local notation "Hₛ" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "Sₐ(" v ")" => ((Θ₀).quotientEquivOrthogonal v).val
local notation "Aφ(" φ ")" => hardySobolevTestAction (ideleClassTamagawaMeasure F)
  (continuousIdeleClassNorm F) (-0) 0 s hI hs₀ φ
local notation "Gₐ" => geometricProjection (F := F) a hα hs₀
local notation "order(" χ ", " a ", " z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
    (((a + (z).2.1 : ℝ) : ℂ) + ((z).2.2 : ℂ) * Complex.I)
local notation "zeros₀(" χ ", " a ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-0) 0 ∧ 0 < order(χ, a, z)}
local notation "jetCount₀(" χ ", " z ")" =>
  spectralStripMultiplicity 0 s (z).val.2.1 (order(χ, a, (z).val)).untop₀.toNat
local notation "jets₀(" χ ")" => SpectralStripJetIndex (F := F) χ a 0 s
local notation "jet₀(" χ ", " z ", " m ")" =>
  (⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩ : jets₀(χ))
local notation "Bases₀(" χ ", " x ", " f ")" => (IsSpectralMarkushevichBasis x f ∧ ∀ j,
  spectralSobolevDualEmbedding F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
local notation "geometricBlock₀(" φ ", " χ ", " x ", " f ", " z ")" =>
  (∑ m : Fin (jetCount₀(χ, z)),
    (⟨((f jet₀(χ, z, m)).comp (Θ₀).mkQL).smulRight (Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))),
      smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms _))

set_option maxHeartbeats 1000000 in
/-- Paper: Theorem 10.4.3.5(2), p. 472 (the backward direction of #7406 at width zero and
`2 < s ≤ 3`, from the localization of the lifts). Let `χ` be a basepoint choice trivial on the
image of a norm section `τ`, and suppose the zeros on the line `Re = a` are polynomially
separated (`LinePolySep a χ`). If the lifts `S_a x_j` of all the basis vectors are localized at
their ordinates with one rate `θ ∈ (0, 1)` (`LineFracLocalized`), then the finite sums of the
blocks of the geometric kernel are bounded in trace norm, for every test. Every zero keeps one
jet; its row is at most `O((1 + |γ| + κ)^{-N} h⁻¹)` (`lineFrac_row_le`,
`lineFrac_lift_norm_sq_le`, `‖u‖² = O(h^{1-s}) = O(h^{-2})`), the separation makes `h⁻¹`
polynomial in `1 + |γ| + κ`, and `lineFour_summable_of_decay` sums the rows.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is
`lineFour_blocks_bddAbove_of_localized` at `2 < s ≤ 3`; the localization hypothesis is proved in
`lineFrac_localized`. -/
theorem lineFrac_blocks_bddAbove_of_localized (hs2 : 2 < s) (hs3 : s ≤ 3)
    (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : Function.RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (x : jets₀(χ) → Hₛ) (f : jets₀(χ) → StrongDual ℂ Hₛ)
    (hb : Bases₀(χ, x, f)) (hsep : LinePolySep a χ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hloc : ∀ j : jets₀(χ), LineFracLocalized s (χ j.val.1) (Sₐ(x j)) j.val.2.2.1 θ) :
    BddAbove (range fun K : Finset zeros₀(χ, a) ↦
      traceNorm (∑ z ∈ K, geometricBlock₀(φ, χ, x, f, z))) := by
  classical
  refine spectralStripGeometricKernel_bddAbove_of_rankOne_rows
    (fun z : zeros₀(χ, a) ↦ jetCount₀(χ, z))
    (fun z m ↦ (f jet₀(χ, z, m)).comp (Θ₀).mkQL) (fun z m ↦ Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))) ?_
  -- The constants.
  obtain ⟨κ, hκ0, hκpar, ⟨Cc, d, hcount⟩, hκdecay⟩ := exists_spectralLevel τ hτ φ
  obtain ⟨csep, hcsep, N₁, hN₁⟩ := hsep φ
  obtain ⟨Cb, hCb0, hCb⟩ := lineFrac_lift_norm_sq_le a hα hI hs₀ hs2 hs3 χ hχ x f hb
  obtain ⟨Cr, hCr0, hCr⟩ := lineFrac_row_le (F := F) a hα hI hs₀ hs2 hs3 hθ0 hθ1 (d + 4 + N₁)
  obtain ⟨K₀, hK₀⟩ := hκdecay 2 (d + 4 + N₁)
  have hK₀0 : 0 ≤ K₀ := (mul_nonneg (pow_nonneg (by linarith [hκ0 (χ 1), norm_nonneg (0 : ℂ)]) _)
    (norm_nonneg _)).trans (hK₀ (χ 1) (hχτ 1) 0 (by simp))
  obtain ⟨Bp, hBp⟩ : ∃ Bp : ℝ, Bp = 2 * (Fintype.card (InfinitePlace F) : ℝ) + 1 := ⟨_, rfl⟩
  have hBp1 : 1 ≤ Bp := by
    rw [hBp]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (InfinitePlace F))]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = csep / Bp ^ N₁ := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := hc₀ ▸ div_pos hcsep (pow_pos (by linarith) _)
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = Cr * K₀ * Real.sqrt Cb * (1 + 1 / c₀) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hz0 (z : zeros₀(χ, a)) : z.val.2.1 = 0 := by
    have h := z.property.1
    rw [mem_Icc] at h
    linarith [h.1, h.2]
  have hcount1 (z : zeros₀(χ, a)) : jetCount₀(χ, z) ≤ 1 := by
    rw [spectralStripMultiplicity_boundary (le_refl (0 : ℝ)) (Or.inr (hz0 z)),
      spectralBoundaryMultiplicity]
    have hc : Nat.ceil ((s - 1) / 2) = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      constructor <;> norm_num <;> linarith
    rw [hc]
    exact Nat.min_le_right _ _
  -- The bound on one row.
  have hrow (z : zeros₀(χ, a)) (m : Fin (jetCount₀(χ, z))) :
      ‖(f jet₀(χ, z, m)).comp (Θ₀).mkQL‖ * ‖Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))‖ ≤
        (if ∃ w : ℂ, (∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽) ≠ 0
          then Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4) else 0) := by
    have hY : 1 ≤ 1 + κ (χ z.val.1) + |z.val.2.2| := by
      linarith [hκ0 (χ z.val.1), abs_nonneg z.val.2.2]
    have hY0 : 0 < 1 + κ (χ z.val.1) + |z.val.2.2| := by linarith
    have hY' : 1 + |z.val.2.2| + κ (χ z.val.1) = 1 + κ (χ z.val.1) + |z.val.2.2| := by ring
    have hG : Gₐ = (Θ₀).starProjection := rfl
    split_ifs with hseen
    · -- A type the test sees.
      have hr := hCr φ χ x f hb.2 jet₀(χ, z, m) (hloc jet₀(χ, z, m)) (hκ0 (χ z.val.1))
        (hK₀ (χ z.val.1) (hχτ z.val.1))
      rw [hG]
      refine hr.trans ?_
      change Cr * K₀ / (1 + |z.val.2.2| + κ (χ z.val.1)) ^ (d + 4 + N₁) *
          ‖Sₐ(x jet₀(χ, z, m))‖ ≤ _
      rw [hY']
      obtain ⟨Y, hYdef⟩ : ∃ Y, Y = 1 + κ (χ z.val.1) + |z.val.2.2| := ⟨_, rfl⟩
      rw [← hYdef]
      rw [← hYdef] at hY hY0
      -- The separation radius.
      obtain ⟨h, hh⟩ : ∃ h : ℝ, h = min 1 (c₀ / Y ^ N₁) := ⟨_, rfl⟩
      have hh0 : 0 < h := hh ▸ lt_min one_pos (div_pos hc₀0 (pow_pos hY0 _))
      have hh1 : h ≤ 1 := hh ▸ min_le_left _ _
      have hsepj : ∀ l : jets₀(χ), l.val.1 = z.val.1 → l.val.2.2.1 ≠ z.val.2.2 →
          h ≤ |l.val.2.2.1 - z.val.2.2| := by
        intro l hl hlγ
        obtain ⟨hl0, -, -⟩ := spectralStripJet_data_line χ hs3 l
        have hlz : 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ l.val.1))
            (((a + l.val.2.1 : ℝ) : ℂ) + (l.val.2.2.1 : ℂ) * Complex.I) :=
          (l.mem_strip_order_pos (le_refl (0 : ℝ))).2
        rw [hl0, add_zero] at hlz
        have hzz : 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.val.1))
            (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I) := z.property.2
        rw [hz0 z, add_zero] at hzz
        have hne : (l.val.1, l.val.2.2.1) ≠ (z.val.1, z.val.2.2) := fun h ↦ hlγ (by
          have := congrArg Prod.snd h
          exact this)
        have key := hN₁ (z.val.1, z.val.2.2) (l.val.1, l.val.2.2.1) hl hne hzz hlz hseen
        have harch := heckeArchSize_le_spectralLevel (χ z.val.1) (hκpar (χ z.val.1) (hχτ z.val.1))
        have hQ : 1 + |z.val.2.2| + heckeArchSize (χ z.val.1) ≤ Bp * Y := by
          rw [hBp, hYdef]
          nlinarith [hκ0 (χ z.val.1), abs_nonneg z.val.2.2,
            (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (InfinitePlace F))]
        have hQ0 : 0 ≤ 1 + |z.val.2.2| + heckeArchSize (χ z.val.1) := by
          have : 0 ≤ heckeArchSize (χ z.val.1) := by
            unfold heckeArchSize
            refine Finset.sum_nonneg fun w _ ↦ ?_
            split_ifs <;> positivity
          positivity
        have hpow : (1 + |z.val.2.2| + heckeArchSize (χ z.val.1)) ^ N₁ ≤ Bp ^ N₁ * Y ^ N₁ := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hQ0 hQ _
        have hdist : c₀ / Y ^ N₁ ≤ |l.val.2.2.1 - z.val.2.2| := by
          rw [hc₀, div_div, div_le_iff₀ (by positivity)]
          calc csep ≤ |l.val.2.2.1 - z.val.2.2| *
                (1 + |z.val.2.2| + heckeArchSize (χ z.val.1)) ^ N₁ := key
            _ ≤ |l.val.2.2.1 - z.val.2.2| * (Bp ^ N₁ * Y ^ N₁) :=
                mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        exact hh ▸ (min_le_right _ _).trans hdist
      -- The lift.
      have hlift := hCb jet₀(χ, z, m) h hh0 hh1 hsepj
      have hinvh : 1 / h ≤ (1 + 1 / c₀) * Y ^ N₁ := by
        have hYN : 1 ≤ Y ^ N₁ := one_le_pow₀ hY
        rcases le_total 1 (c₀ / Y ^ N₁) with hle | hle
        · rw [hh, min_eq_left hle, div_one]
          nlinarith [div_pos one_pos hc₀0]
        · rw [hh, min_eq_right hle, one_div_div, div_eq_mul_inv, mul_comm]
          calc (c₀)⁻¹ * Y ^ N₁ ≤ (1 + 1 / c₀) * Y ^ N₁ := by
                gcongr; rw [one_div]; linarith
            _ = _ := rfl
      have hnorm : ‖Sₐ(x jet₀(χ, z, m))‖ ≤ Real.sqrt Cb * ((1 + 1 / c₀) * Y ^ N₁) := by
        have h2 : h ^ (2 : ℝ) ≤ h ^ (s - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by linarith)
        have h4 : Cb / h ^ (s - 1) ≤ Cb * (1 / h) ^ 2 := by
          rw [div_eq_mul_one_div, one_div_pow]
          refine mul_le_mul_of_nonneg_left ?_ hCb0
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [← Real.rpow_natCast]
          exact_mod_cast h2
        have h5 : Cb * (1 / h) ^ 2 ≤ Cb * ((1 + 1 / c₀) * Y ^ N₁) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinvh 2) hCb0
        have h6 : ‖Sₐ(x jet₀(χ, z, m))‖ ^ 2 ≤ (Real.sqrt Cb * ((1 + 1 / c₀) * Y ^ N₁)) ^ 2 := by
          refine hlift.trans (h4.trans (h5.trans (le_of_eq ?_)))
          have e : (Real.sqrt Cb * ((1 + 1 / c₀) * Y ^ N₁)) ^ 2 =
              Cb * ((1 + 1 / c₀) * Y ^ N₁) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hCb0]
          rw [e]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h6
      have hYN : Y ^ (d + 4 + N₁) = Y ^ (d + 4) * Y ^ N₁ := by rw [pow_add]
      calc Cr * K₀ / Y ^ (d + 4 + N₁) * ‖Sₐ(x jet₀(χ, z, m))‖
          ≤ Cr * K₀ / Y ^ (d + 4 + N₁) * (Real.sqrt Cb * ((1 + 1 / c₀) * Y ^ N₁)) := by gcongr
        _ = Kc / Y ^ (d + 4) := by
            rw [hKc, hYN]
            field_simp
    · -- A type the test does not see: the Mellin transform vanishes.
      push Not at hseen
      have hr := hCr φ χ x f hb.2 jet₀(χ, z, m) (hloc jet₀(χ, z, m)) (hκ0 (χ z.val.1))
        (K₀ := 0) (fun w _ ↦ by
          change (1 + ‖w‖ + κ (χ z.val.1)) ^ (d + 4 + N₁) *
            ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖ ≤ 0
          rw [hseen w, norm_zero, mul_zero])
      rw [hG]
      refine hr.trans (le_of_eq ?_)
      simp
  -- The sum over the jets at a zero.
  refine lineFour_summable_of_decay a 0 φ χ hχ τ hτ hχτ κ hκ0 hκpar Cc d hcount _ Kc hKc0
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (fun z hz ↦ ?_) (fun z ↦ ?_)
  · refine le_antisymm (Finset.sum_nonpos fun m _ ↦ ?_)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have := hrow z m
    rwa [ite_eq_right (by push Not; exact hz)] at this
  · calc ∑ m : Fin (jetCount₀(χ, z)), ‖(f jet₀(χ, z, m)).comp (Θ₀).mkQL‖ *
          ‖Gₐ (Aφ(φ) (Sₐ(x jet₀(χ, z, m))))‖
        ≤ ∑ _m : Fin (jetCount₀(χ, z)), Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4) := by
          refine Finset.sum_le_sum fun m _ ↦ (hrow z m).trans ?_
          split_ifs
          · exact le_rfl
          · exact div_nonneg hKc0
              (pow_nonneg (by linarith [hκ0 (χ z.val.1), abs_nonneg z.val.2.2]) _)
      _ = (jetCount₀(χ, z) : ℝ) * (Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 1 * (Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcount1 z)
            (div_nonneg hKc0 (pow_nonneg (by linarith [hκ0 (χ z.val.1), abs_nonneg z.val.2.2]) _))
      _ = Kc / (1 + κ (χ z.val.1) + |z.val.2.2|) ^ (d + 4) := one_mul _

end AssemblyLocalized


/-! ## The targets -/

section Blocks

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

local notation "lorder(" χ ", " a ", " p ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (χ (p).1)) (((a : ℝ) : ℂ) + (((p).2 : ℝ) : ℂ) * Complex.I)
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
local notation "order(" χ ", " a ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the backward direction of #7406 at width zero and
`2 < s ≤ 3`, targets (a) and (b) of the scope note). Polynomial separation of the zeros on the
line (`LinePolySep`) proves the open statement for every test and every Markushevich basis
realizing the strip jets: the finite sums of the blocks of the geometric kernel are bounded in
trace norm. As
`lineFour_blocks_bddAbove_of_linePolySep`, with B1–B3 replaced by `lineFrac_lift_norm_sq_le`,
`lineFrac_localized`, `lineFrac_row_le`; the summation `lineFour_summable_of_decay` and
`spectralStripGeometricKernel_bddAbove_of_rankOne_rows` are reused unchanged (one jet per zero,
`‖u‖ ≤ C h^{-(s-1)/2} ≤ C h⁻¹`). The real-analysis layer (the Gagliardo form of the norm,
`ForMathlib/Analysis/Fourier/FracEnergy`) enters through `lineFrac_localized` and
`lineFrac_row_le`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The
hypotheses and the conclusion are those of `Isolated.spectralStripGeometricKernel_blocks_bddAbove`,
in the same notation, with `α = 0`, `2 < s ≤ 3`, a norm section `τ` on whose image `χ` is trivial,
and `LinePolySep a χ` (`Sec4b_LineSeparation`) added. -/
theorem lineFrac_blocks_bddAbove_of_linePolySep (ha : 0 < a) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1)
    (x : jets(χ) → H(a, hα, hs)) (f : jets(χ) → StrongDual ℂ H(a, hα, hs))
    (hb : Bases(χ, x, f)) (hline : α = 0) (hs2 : 2 < s) (hs3 : s ≤ 3)
    (hsep : LinePolySep a χ) :
    blocksBdd(φ, χ, x, f) := by
  -- The proof holds for every `a`; the hypothesis `0 < a` of the open statement is not used.
  have _ha : 0 < a := ha
  subst hline
  obtain ⟨θ, hθ0, hθ1, hloc⟩ := lineFrac_localized a hα ((neg_nonpos.mpr hα).trans hα)
    (zero_le_one.trans hs.le) hs2 hs3 χ hχ x f hb
  exact lineFrac_blocks_bddAbove_of_localized a hα hs hs2 hs3 φ χ hχ τ hτ hχτ x f hb hsep hθ0
    hθ1 hloc

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the row `α = 0`, `2 < s < 3` of #7406, target (a) placed
between two named statements). At width zero and `2 < s < 3`: `LinePolySep a χ` implies the
open statement for every test and every basis (`lineFrac_blocks_bddAbove_of_linePolySep`); the
open statement for every test and every basis implies `LineRelPolySep a χ` when every test sees
finitely many angular types (`lineRelPolySep_of_blocks_bddAbove_line_mid_of_finite`). At `s = 3`
see `lineThree_between`.
Reconstruction: The paper does not state either implication. -/
theorem lineMid_between (ha : 0 < a) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) (hline : α = 0) (hs2 : 2 < s) (hs3 : s < 3) :
    (LinePolySep a χ → ∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) ∧
    ((∀ φ : BruhatCompactSupport C𝔽,
        {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ, χ ω, w) ≠ 0}.Finite) →
      (∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      LineRelPolySep a χ) :=
  ⟨fun hsep φ x f hb ↦ lineFrac_blocks_bddAbove_of_linePolySep a hα hs ha φ χ hχ τ hτ hχτ x f hb
      hline hs2 hs3.le hsep,
    fun hfin ↦ lineRelPolySep_of_blocks_bddAbove_line_mid_of_finite a hα hs χ hχ hline hs2 hs3
      hfin⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the row `α = 0`, `s = 3` of #7406). At width zero and
`s = 3`: `LinePolySep a χ` implies the open statement for every test and every basis
(`lineFrac_blocks_bddAbove_of_linePolySep`); the open statement for every test and every basis
implies `LineRelPolySep a χ` when every test sees finitely many angular types
(`lineRelPolySep_of_blocks_bddAbove_line_three_of_finite`).
Reconstruction: The paper does not state either implication. -/
theorem lineThree_between (ha : 0 < a) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) (hline : α = 0) (hs3 : s = 3) :
    (LinePolySep a χ → ∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) ∧
    ((∀ φ : BruhatCompactSupport C𝔽,
        {ω : PontryaginDual C₁ | ∃ w : ℂ, mellin(φ, χ ω, w) ≠ 0}.Finite) →
      (∀ (φ : BruhatCompactSupport C𝔽) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      LineRelPolySep a χ) :=
  ⟨fun hsep φ x f hb ↦ lineFrac_blocks_bddAbove_of_linePolySep a hα hs ha φ χ hχ τ hτ hχτ x f hb
      hline (by rw [hs3]; norm_num) hs3.le hsep,
    fun hfin ↦ lineRelPolySep_of_blocks_bddAbove_line_three_of_finite a hα hs χ hχ hline hs3
      hfin⟩

end Blocks

/-! ## Over `ℚ`: the rows between the two separation conditions without `hfin` -/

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
local notation "order(" χ ", " a ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (χ (z).1))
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

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the row `α = 0`, `2 < s < 3` of #7406, over `ℚ`). At
width zero and `2 < s < 3`, over `ℚ`: `LinePolySep a χ` implies the open statement for every test
and every basis, which implies `LineRelPolySep a χ`.
Deviation: `lineMid_between` over `ℚ` without its hypothesis `hfin`, which
`rat_finite_angularTypes` proves (`lineRelPolySep_of_blocks_bddAbove_line_mid_rat`).
Reconstruction: The paper does not state either implication. -/
theorem lineMid_between_rat (ha : 0 < a) (χ : PontryaginDual C₁ℚ → PontryaginDual Cℚ)
    (hχ : IsSpectralBasepointChoice χ) (τ : ℝ≥0ˣ →ₜ* Cℚ) (hτ : RightInverse τ (ideleClassNorm ℚ))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) (hline : α = 0) (hs2 : 2 < s) (hs3 : s < 3) :
    (LinePolySep a χ → ∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) ∧
    ((∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      LineRelPolySep a χ) :=
  ⟨(lineMid_between a hα hs ha χ hχ τ hτ hχτ hline hs2 hs3).1,
    lineRelPolySep_of_blocks_bddAbove_line_mid_rat a hα hs χ hχ hline hs2 hs3⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the row `α = 0`, `s = 3` of #7406, over `ℚ`). At width
zero and `s = 3`, over `ℚ`: `LinePolySep a χ` implies the open statement for every test and every
basis, which implies `LineRelPolySep a χ`.
Deviation: `lineThree_between` over `ℚ` without its hypothesis `hfin`, which
`rat_finite_angularTypes` proves (`lineRelPolySep_of_blocks_bddAbove_line_three_rat`).
Reconstruction: The paper does not state either implication. -/
theorem lineThree_between_rat (ha : 0 < a) (χ : PontryaginDual C₁ℚ → PontryaginDual Cℚ)
    (hχ : IsSpectralBasepointChoice χ) (τ : ℝ≥0ˣ →ₜ* Cℚ) (hτ : RightInverse τ (ideleClassNorm ℚ))
    (hχτ : ∀ ω (t : ℝ≥0ˣ), χ ω (τ t) = 1) (hline : α = 0) (hs3 : s = 3) :
    (LinePolySep a χ → ∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) ∧
    ((∀ (φ : BruhatCompactSupport Cℚ) (x : jets(χ) → H(a, hα, hs))
        (f : jets(χ) → StrongDual ℂ H(a, hα, hs)), Bases(χ, x, f) → blocksBdd(φ, χ, x, f)) →
      LineRelPolySep a χ) :=
  ⟨(lineThree_between a hα hs ha χ hχ τ hτ hχτ hline hs3).1,
    lineRelPolySep_of_blocks_bddAbove_line_three_rat a hα hs χ hχ hline hs3⟩

end Rat

end RiemannMasullo
