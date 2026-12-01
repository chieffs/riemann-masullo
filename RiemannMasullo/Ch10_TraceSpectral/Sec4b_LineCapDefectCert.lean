module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefect
public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.CbTable
public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.PwFourier
import RiemannMasullo.ForMathlib.Analysis.Fourier.WeightComparison

/-! # The Hermite-defect bound B1 from one interval of the certificate

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). `Sec4b_LineCapDefect` reduces B1 at one
order `s` to `LineCapDefectBound s`. This file proves that proposition for all `s` of one interval
`[4 + 2δ_a, 4 + 2δ_b]` of the certificate `cert_K8.json` of the scope note on #7406, from the
data of the interval and from checks that the kernel decides
(`lineCapDefectBound_of_cert`).

The data are a rational `μ` and piecewise polynomials `χ`, `f`, `f₀₀` of degree `8`; the profiles
are their two-fold primitives `X`, `V`, `V₀` (`HomSob.prim2`). With `δ = s/2 - 2 ∈ [δ_a, δ_b]`:
- `2π ∫ |τ|^s |X̂|² = ∫ g |τ|^{2δ}` with `g = 2π |χ̂|²`, since `χ̂ = -τ² X̂` (the same for `V`,
  `V₀`), and `2π ∫ |τ|^{-2δ} |Ψ̂|²` is the form of `Ψ` at the order `-δ`;
- by convexity in the order these are at most their values at `δ_a`, `δ_b`
  (`integral_mul_abs_rpow_le_max`, `integral_pair_le_max`), which are the closed forms of
  Lemma C.1 (`homSobForm_pwFunC_eq`), bounded by the rational claims of the certificate
  (`closedForm_le_of_formCheck` with the table `CbTable`);
- the cross term is `-2⟨Ψ, χ⟩`, and `2π ∫ (2 + τ⁴) |X̂|² = 2 ‖X‖² + ‖χ‖²`, exact rationals.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open Filter Function MeasureTheory NumberField Set
open RiemannMasullo.HomSob

namespace RiemannMasullo

section Cert

/-- `Ψ_μ = |t - 1| - 1/2 + μ` on `(0, 2)` agrees with its piece list off `0`. -/
private theorem lcCert_psi_eq (μ : ℚ) {t : ℝ} (ht : t ≠ 0) :
    lineCapPsi μ t = pwFun (psiPieces μ) t := by
  simp only [lineCapPsi, psiPieces, pwFun_cons, pwFun_nil, Piece.toFun, rEval_cons, rEval_nil]
  push_cast
  rcases lt_or_gt_of_ne ht with h | h
  · rw [ite_eq_right (fun h' ↦ by linarith [h'.1]), ite_eq_right (fun h' ↦ by linarith [h'.1]),
      ite_eq_right (fun h' ↦ by linarith [h'.1])]
    ring
  · by_cases h1 : t < 1
    · rw [ite_eq_left ⟨h, by linarith⟩, ite_eq_left ⟨h.le, h1⟩,
        ite_eq_right (fun h' ↦ by linarith [h'.1]), abs_of_neg (by linarith)]
      ring
    · by_cases h2 : t < 2
      · rw [ite_eq_left ⟨h, h2⟩, ite_eq_right (fun h' ↦ h1 h'.2), ite_eq_left ⟨by linarith, h2⟩,
          abs_of_nonneg (by linarith)]
        ring
      · rw [ite_eq_right (fun h' ↦ h2 h'.2), ite_eq_right (fun h' ↦ by linarith [h'.2]),
          ite_eq_right (fun h' ↦ h2 h'.2)]
        ring

/-- The transform of `Ψ_μ` is that of its piece list. -/
private theorem lcCert_psiHat (μ : ℚ) (τ : ℝ) :
    lineCapHat (lineCapPsi μ) τ = angularInvFourier (pwFunC (psiPieces μ)) τ := by
  unfold lineCapHat angularInvFourier
  congr 1
  refine integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with t ht
  rw [pwFunC, lcCert_psi_eq μ ht]

/-- `Û_u = -τ² Û_X` for a profile `X` of class `C¹` with `X'' = u` (checked), both in
`[-2, 2]`. -/
private theorem lcCert_hat {X u : List Piece} (hX : smoothB X 1 = true)
    (hXin : insideB X (-2) 2 = true) (hsec : secondDerivB X u = true)
    (huin : insideB u (-2) 2 = true) (τ : ℝ) :
    angularInvFourier (pwFunC u) τ = -((τ ^ 2 : ℝ) : ℂ) * angularInvFourier (pwFunC X) τ := by
  have hX' : smoothB (derivPieces X) 0 = true := smoothB_derivPieces hX
  obtain ⟨-, h2⟩ := hasDerivAt_twice_of_check hX hsec
  have e1 := angularInvFourier_pwFunC_derivPieces (by norm_num) (smoothB_mono (by norm_num) hX)
    hXin τ
  have e2 := angularInvFourier_pwFunC_of_hasDerivAt (ps := derivPieces X) (qs := u)
    (by norm_num) hX' (insideB_derivPieces hXin) huin
    (fun t ht ↦ h2 t (by rwa [knots_derivPieces] at ht)) τ
  rw [e2, e1]
  push_cast
  linear_combination ((τ : ℂ) ^ 2 * angularInvFourier (pwFunC X) τ) * Complex.I_mul_I

/-- The weight at order `s > 0`: `2π |τ|^s |Û_X|² = 2π |Û_u|² |τ|^{2(s/2 - 2)}` when
`Û_u = -τ² Û_X`. -/
private theorem lcCert_sob {X u : List Piece}
    (hhat : ∀ τ, angularInvFourier (pwFunC u) τ =
      -((τ ^ 2 : ℝ) : ℂ) * angularInvFourier (pwFunC X) τ) {s : ℝ} (hs : 0 < s) (τ : ℝ) :
    2 * Real.pi * (|τ| ^ s * ‖angularInvFourier (pwFunC X) τ‖ ^ 2) =
      2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * |τ| ^ (2 * (s / 2 - 2)) := by
  rw [hhat, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg τ)]
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [Real.zero_rpow hs.ne']
  · have hx : 0 < |τ| := abs_pos.mpr hτ
    have h4 : |τ| ^ s = |τ| ^ (4 : ℝ) * |τ| ^ (2 * (s / 2 - 2)) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have h4' : |τ| ^ (4 : ℝ) = τ ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Even.pow_abs ⟨2, by norm_num⟩ τ
    rw [h4, h4']
    ring

/-- A closed form at an endpoint: integrability of `2π |Û_ps|² |τ|^{2x}` and its integral bounded
by the claim `c` of the certificate. -/
private theorem lcCert_form {ps : List Piece} {K : ℕ} {x c : ℚ}
    (hadm : admissible ps K x = true) (hc : closedForm ps K x ≤ c) {e : ℝ} (he : e = 2 * (x : ℝ)) :
    Integrable (fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2 * |τ| ^ e) ∧
      (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2 * |τ| ^ e) ≤ (c : ℝ) := by
  obtain ⟨hi, heq⟩ := homSobForm_pwFunC_eq ps K x hadm
  subst he
  refine ⟨(hi.const_mul (2 * Real.pi)).congr (ae_of_all _ fun τ ↦ ?_), ?_⟩
  · beta_reduce
    ring
  · have e : (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2 * |τ| ^ (2 * (x : ℝ))) =
        homSobForm (pwFunC ps) x := by
      unfold homSobForm
      rw [← integral_const_mul]
      congr 1
      funext τ
      ring
    rw [e, heq]
    exact hc

/-- The finite-gap constant on the interval: `lineCapEc s ≤ (2 + δ_b) 2^{k/16} ≤ E` when
`16 max(δ_b, 0) ≤ k`. -/
private theorem lcCert_Ec {s : ℝ} {δb Ec : ℚ} (k : ℕ) (hk : k < 16) (hs3 : 3 < s)
    (hsb : s / 2 - 2 ≤ δb) (hδk : 16 * max δb 0 ≤ k) (hEc : (2 + δb) * CertConstants.pow2Hi k ≤ Ec) :
    0 ≤ lineCapEc s ∧ lineCapEc s ≤ Ec := by
  unfold lineCapEc
  have hk' : (max (s / 2 - 2) 0 : ℝ) ≤ (k : ℝ) / 16 := by
    have : (16 * max (δb : ℝ) 0 : ℝ) ≤ k := by
      have h := (Rat.cast_le (K := ℝ)).mpr hδk
      push_cast at h
      exact h
    have h2 : max (s / 2 - 2) 0 ≤ max (δb : ℝ) 0 := max_le_max hsb le_rfl
    linarith
  have h1 : (2 : ℝ) ^ max (s / 2 - 2) 0 ≤ CertConstants.pow2Hi k :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk').trans
      (CertConstants.two_rpow_div_sixteen_encl k hk).2
  have h0 : (0 : ℝ) ≤ 2 ^ max (s / 2 - 2) 0 := by positivity
  have hEc' : ((2 + δb) * CertConstants.pow2Hi k : ℝ) ≤ Ec := by exact_mod_cast hEc
  refine ⟨mul_nonneg (by linarith) h0, ?_⟩
  calc s / 2 * 2 ^ max (s / 2 - 2) 0 ≤ (2 + δb) * CertConstants.pow2Hi k :=
        mul_le_mul (by linarith) h1 h0 (by linarith)
    _ ≤ Ec := hEc'

/-- The final arithmetic is monotone in `E = lineCapEc s`. -/
private theorem lcCert_final {E Ec η D N W₁ W₂ R : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ Ec) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (h : (D + Ec * η ^ 2 * W₁) * (N + Ec * η ^ 2 * W₂) ≤ R) :
    (D + E * η ^ 2 * W₁) * (N + E * η ^ 2 * W₂) ≤ R := by
  have hEc0 : 0 ≤ Ec := hE0.trans hE
  refine le_trans (mul_le_mul ?_ ?_
    (add_nonneg hN (mul_nonneg (mul_nonneg hE0 (sq_nonneg η)) hW₂))
    (add_nonneg hD (mul_nonneg (mul_nonneg hEc0 (sq_nonneg η)) hW₁))) h
  · exact (add_le_add_iff_left D).mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (sq_nonneg η)) hW₁)
  · exact (add_le_add_iff_left N).mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (sq_nonneg η)) hW₂)

/-- A profile of class `C¹` (and `C²` from `s = 4` on) with pieces in `[-2, 2]` is a profile at
the order `s ∈ (3, 5]`. -/
private theorem lcCert_profile {X : List Piece} (hX1 : smoothB X 1 = true) {s : ℝ}
    (hX2 : 4 ≤ s → smoothB X 2 = true) (hXin : insideB X (-2) 2 = true) (hs3 : 3 < s)
    (hs5 : s ≤ 5) : LineCapProfile s (pwFun X) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rcases lt_or_ge s 4 with h4 | h4
    · have hm : sobM s = 1 := by
        unfold sobM
        rw [Nat.floor_eq_iff (by linarith)]
        constructor <;> norm_num <;> linarith
      rw [hm]
      exact contDiff_pwFun 1 X hX1
    · have hm : sobM s = 2 := by
        unfold sobM
        rw [Nat.floor_eq_iff (by linarith)]
        constructor <;> norm_num <;> linarith
      rw [hm]
      exact contDiff_pwFun 2 X (hX2 h4)
  · refine pwFun_eq_zero_of_not_mem_Ioo (insideB_spec hXin) (smoothB_mono (by norm_num) hX1) ?_
    intro h
    have h1 : (-2 : ℝ) < t := by exact_mod_cast h.1
    have h2 : t < 2 := by exact_mod_cast h.2
    have := abs_lt.mpr ⟨h1, h2⟩
    linarith

/-- The value and the derivative at `0` of a profile, from `valQ`. -/
private theorem lcCert_val {X : List Piece} (hX : smoothB X 1 = true) {v₀ v₁ : ℚ}
    (h0 : valQ X 0 0 = v₀) (h1 : valQ X 1 0 = v₁) :
    pwFun X 0 = v₀ ∧ deriv (pwFun X) 0 = v₁ := by
  have e0 := pwFun_eq_valQ (ps := X) 0
  have e1 := deriv_pwFun_eq_valQ hX 0
  rw [Rat.cast_zero] at e0 e1
  rw [e0, e1, h0, h1]
  exact ⟨rfl, rfl⟩

/-- The `N` bounds for a profile `X` with `X'' = u` on `[δ_a, δ_b]`, from the closed forms of
`u` at the endpoints. -/
private theorem lcCert_N {X u : List Piece} (hX : smoothB X 1 = true)
    (hXin : insideB X (-2) 2 = true) (hsec : secondDerivB X u = true)
    (huin : insideB u (-2) 2 = true) {s : ℝ} (hs3 : 3 < s) {δa δb : ℚ} (hab : δa < δb)
    (hsa : (δa : ℝ) ≤ s / 2 - 2) (hsb : s / 2 - 2 ≤ (δb : ℝ)) {Na Nb Nbar : ℚ}
    (hadma : admissible u 8 δa = true) (hca : closedForm u 8 δa ≤ Na)
    (hadmb : admissible u 8 δb = true) (hcb : closedForm u 8 δb ≤ Nb) (hN : max Na Nb ≤ Nbar) :
    Integrable (fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat (pwFun X) τ‖ ^ 2) ∧
      Integrable (fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat (pwFun X) τ‖ ^ 2) ∧
      2 * Real.pi * (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat (pwFun X) τ‖ ^ 2) ≤ Nbar ∧
      2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat (pwFun X) τ‖ ^ 2) =
        2 * innerQ X X + innerQ u u := by
  have hπ := Real.pi_pos
  have hhat (τ : ℝ) := lcCert_hat hX hXin hsec huin τ
  have hU (τ : ℝ) : lineCapHat (pwFun X) τ = angularInvFourier (pwFunC X) τ := rfl
  simp_rw [hU]
  obtain ⟨hia, hle_a⟩ := lcCert_form hadma hca (e := 2 * (δa : ℝ)) rfl
  obtain ⟨hib, hle_b⟩ := lcCert_form hadmb hcb (e := 2 * (δb : ℝ)) rfl
  have hgi : Integrable fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 :=
    (integrable_norm_angularInvFourier_pwFunC_sq u).const_mul _
  obtain ⟨hmi, hmle⟩ := integral_mul_abs_rpow_le_max
    (g := fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2) (fun τ ↦ by positivity)
    hgi.aestronglyMeasurable (δa := δa) (δb := δb) (δ := s / 2 - 2) (by exact_mod_cast hab)
    hsa hsb hia hib
  have hpt := lcCert_sob hhat (by linarith : (0 : ℝ) < s)
  have e : (fun τ : ℝ ↦ (2 + τ ^ 4) * ‖angularInvFourier (pwFunC X) τ‖ ^ 2) =
      fun τ ↦ 2 * ‖angularInvFourier (pwFunC X) τ‖ ^ 2 + ‖angularInvFourier (pwFunC u) τ‖ ^ 2 := by
    funext τ
    rw [hhat, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg τ)]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hmi.const_mul (2 * Real.pi)⁻¹).congr (ae_of_all _ fun τ ↦ ?_)
    beta_reduce
    rw [← hpt τ]
    field_simp
  · rw [e]
    exact ((integrable_norm_angularInvFourier_pwFunC_sq X).const_mul 2).add
      (integrable_norm_angularInvFourier_pwFunC_sq u)
  · rw [← integral_const_mul]
    simp_rw [hpt]
    refine hmle.trans ?_
    have hN' : max (Na : ℝ) Nb ≤ Nbar := by exact_mod_cast hN
    exact (max_le_max hle_a hle_b).trans hN'
  · rw [e, integral_add ((integrable_norm_angularInvFourier_pwFunC_sq X).const_mul 2)
      (integrable_norm_angularInvFourier_pwFunC_sq u), integral_const_mul, mul_add,
      ← mul_assoc, mul_comm (2 * Real.pi) 2, mul_assoc, integral_norm_angularInvFourier_pwFunC_sq,
      integral_norm_angularInvFourier_pwFunC_sq]

/-- The `D` bound for the profile `X` with `X'' = u` on `[δ_a, δ_b]`, from the closed forms of
`Ψ_μ` (order `-δ`) and of `u` (order `δ`) at the endpoints: integrability of the `Ψ` term and
`2π (P + 2C + R) ≤ D̄` for `D̄ ≥ max_x (P_x - 2⟨Ψ, u⟩ + R_x)`. -/
private theorem lcCert_D {μ : ℚ} {X u : List Piece} (hX : smoothB X 1 = true)
    (hXin : insideB X (-2) 2 = true) (hsec : secondDerivB X u = true)
    (huin : insideB u (-2) 2 = true) {s : ℝ} (hs3 : 3 < s) {δa δb : ℚ} (hab : δa < δb)
    (hsa : (δa : ℝ) ≤ s / 2 - 2) (hsb : s / 2 - 2 ≤ (δb : ℝ)) {Pa Pb Ra Rb Db : ℚ}
    (hPadm : admissible (psiPieces μ) 1 (-δa) = true) (hPa : closedForm (psiPieces μ) 1 (-δa) ≤ Pa)
    (hPbdm : admissible (psiPieces μ) 1 (-δb) = true) (hPb : closedForm (psiPieces μ) 1 (-δb) ≤ Pb)
    (hRadm : admissible u 8 δa = true) (hRa : closedForm u 8 δa ≤ Ra)
    (hRbdm : admissible u 8 δb = true) (hRb : closedForm u 8 δb ≤ Rb)
    (hDb : max (Pa - 2 * innerQ (psiPieces μ) u + Ra) (Pb - 2 * innerQ (psiPieces μ) u + Rb) ≤ Db) :
    Integrable (fun τ : ℝ ↦ |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2) ∧
      2 * Real.pi * ((∫ τ : ℝ, |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi μ) τ‖ ^ 2) +
        2 * (∫ τ : ℝ, τ ^ 2 *
          (lineCapHat (lineCapPsi μ) τ * star (lineCapHat (pwFun X) τ)).re) +
        (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat (pwFun X) τ‖ ^ 2)) ≤ Db := by
  have hπ := Real.pi_pos
  have hhat (τ : ℝ) := lcCert_hat hX hXin hsec huin τ
  have hU (τ : ℝ) : lineCapHat (pwFun X) τ = angularInvFourier (pwFunC X) τ := rfl
  simp_rw [hU, lcCert_psiHat]
  obtain ⟨hPia, hPle_a⟩ := lcCert_form hPadm hPa (e := -2 * (δa : ℝ)) (by push_cast; ring)
  obtain ⟨hPib, hPle_b⟩ := lcCert_form hPbdm hPb (e := -2 * (δb : ℝ)) (by push_cast; ring)
  obtain ⟨hRia, hRle_a⟩ := lcCert_form hRadm hRa (e := 2 * (δa : ℝ)) rfl
  obtain ⟨hRib, hRle_b⟩ := lcCert_form hRbdm hRb (e := 2 * (δb : ℝ)) rfl
  have hgP : Integrable fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces μ)) τ‖ ^ 2 :=
    (integrable_norm_angularInvFourier_pwFunC_sq _).const_mul _
  have hgR : Integrable fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 :=
    (integrable_norm_angularInvFourier_pwFunC_sq _).const_mul _
  set B : ℝ := (innerQ (psiPieces μ) u : ℝ) with hB
  obtain ⟨hPi, hRi, hle⟩ := integral_pair_le_max
    (gP := fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces μ)) τ‖ ^ 2)
    (gR := fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2)
    (fun τ ↦ by positivity) (fun τ ↦ by positivity) hgP.aestronglyMeasurable
    hgR.aestronglyMeasurable (δa := δa) (δb := δb) (δ := s / 2 - 2) (by exact_mod_cast hab)
    hsa hsb B hPia hPib hRia hRib
  have hpt := lcCert_sob hhat (by linarith : (0 : ℝ) < s)
  -- the cross term
  have hC (τ : ℝ) : τ ^ 2 * (angularInvFourier (pwFunC (psiPieces μ)) τ *
      star (angularInvFourier (pwFunC X) τ)).re =
      -(angularInvFourier (pwFunC (psiPieces μ)) τ * star (angularInvFourier (pwFunC u) τ)).re := by
    rw [hhat, star_mul', star_neg,
      show star (((τ ^ 2 : ℝ) : ℂ)) = ((τ ^ 2 : ℝ) : ℂ) from Complex.conj_ofReal _]
    rw [show angularInvFourier (pwFunC (psiPieces μ)) τ *
        (-((τ ^ 2 : ℝ) : ℂ) * star (angularInvFourier (pwFunC X) τ)) =
        -(((τ ^ 2 : ℝ) : ℂ) * (angularInvFourier (pwFunC (psiPieces μ)) τ *
          star (angularInvFourier (pwFunC X) τ))) by ring, Complex.neg_re, Complex.re_ofReal_mul]
    ring
  have hCI : 2 * Real.pi * (∫ τ : ℝ, τ ^ 2 * (angularInvFourier (pwFunC (psiPieces μ)) τ *
      star (angularInvFourier (pwFunC X) τ)).re) = -B := by
    simp_rw [hC]
    rw [integral_neg, mul_neg, integral_re_angularInvFourier_pwFunC_mul_star]
  refine ⟨?_, ?_⟩
  · refine (hPi.const_mul (2 * Real.pi)⁻¹).congr (ae_of_all _ fun τ ↦ ?_)
    beta_reduce
    field_simp
  · have eP : 2 * Real.pi * (∫ τ : ℝ, |τ| ^ (-2 * (s / 2 - 2)) *
        ‖angularInvFourier (pwFunC (psiPieces μ)) τ‖ ^ 2) =
        ∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces μ)) τ‖ ^ 2 *
          |τ| ^ (-2 * (s / 2 - 2)) := by
      rw [← integral_const_mul]
      congr 1
      funext τ
      ring
    have eR : 2 * Real.pi * (∫ τ : ℝ, |τ| ^ s * ‖angularInvFourier (pwFunC X) τ‖ ^ 2) =
        ∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * |τ| ^ (2 * (s / 2 - 2)) := by
      rw [← integral_const_mul]
      simp_rw [hpt]
    have e : 2 * Real.pi * ((∫ τ : ℝ, |τ| ^ (-2 * (s / 2 - 2)) *
        ‖angularInvFourier (pwFunC (psiPieces μ)) τ‖ ^ 2) +
        2 * (∫ τ : ℝ, τ ^ 2 * (angularInvFourier (pwFunC (psiPieces μ)) τ *
          star (angularInvFourier (pwFunC X) τ)).re) +
        (∫ τ : ℝ, |τ| ^ s * ‖angularInvFourier (pwFunC X) τ‖ ^ 2)) =
        (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces μ)) τ‖ ^ 2 *
          |τ| ^ (-2 * (s / 2 - 2))) - 2 * B +
        ∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * |τ| ^ (2 * (s / 2 - 2)) := by
      rw [← eP, ← eR]
      linear_combination 2 * hCI
    rw [e]
    refine hle.trans ?_
    have hDb' : max ((Pa : ℝ) - 2 * B + Ra) ((Pb : ℝ) - 2 * B + Rb) ≤ Db := by
      rw [hB]
      exact_mod_cast hDb
    refine (max_le_max (add_le_add (sub_le_sub_right hPle_a _) hRle_a)
      (add_le_add (sub_le_sub_right hPle_b _) hRle_b)).trans hDb'

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). The bound
`LineCapDefectBound s` for every `s ∈ (3, 5]` of one interval `[4 + 2δ_a, 4 + 2δ_b]` of the
certificate, from its data `μ`, `χ`, `f`, `f₀₀` (piecewise polynomials of degree `8`, profiles
their two-fold primitives), the rational claims `P`, `R`, `N`, `N₀` for the closed forms of
Lemma C.1 at `δ_a`, `δ_b`, and rational checks: the regularity, support and data of the profiles,
the hypotheses of Lemma C.1, and the final arithmetic with `D̄`, `N̄`, `N̄₀`, `E`, `η₀`, `L`, `F`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). This is the
argument of the certificate of the scope note on #7406 (README §2 of its Stage 0): convexity in
the order between the endpoints, the closed forms of Lemma C.1, and the finite-gap bound. -/
theorem lineCapDefectBound_of_cert {μ : ℚ} {χ f f00 : List Piece} {δa δb : ℚ}
    (hX1 : smoothB (prim2 χ) 1 = true) (hV1 : smoothB (prim2 f) 1 = true)
    (hV₀1 : smoothB (prim2 f00) 1 = true)
    (hC2 : 0 ≤ δb → smoothB (prim2 χ) 2 = true ∧ smoothB (prim2 f) 2 = true ∧
      smoothB (prim2 f00) 2 = true)
    (hin : insideB (prim2 χ) (-2) 2 = true ∧ insideB (prim2 f) (-2) 2 = true ∧
      insideB (prim2 f00) (-2) 2 = true ∧ insideB χ (-2) 2 = true ∧ insideB f (-2) 2 = true ∧
      insideB f00 (-2) 2 = true)
    (hsec : secondDerivB (prim2 χ) χ = true ∧ secondDerivB (prim2 f) f = true ∧
      secondDerivB (prim2 f00) f00 = true)
    (hval : valQ (prim2 χ) 0 0 = 0 ∧ valQ (prim2 χ) 1 0 = 0 ∧ valQ (prim2 f) 0 0 = 1 ∧
      valQ (prim2 f) 1 0 = -1 ∧ valQ (prim2 f00) 0 0 = 1 ∧ valQ (prim2 f00) 1 0 = 0)
    {Pa Pb Ra Rb Na Nb N0a N0b : ℚ}
    (hPadm : admissible (psiPieces μ) 1 (-δa) = true) (hPa : closedForm (psiPieces μ) 1 (-δa) ≤ Pa)
    (hPbdm : admissible (psiPieces μ) 1 (-δb) = true) (hPb : closedForm (psiPieces μ) 1 (-δb) ≤ Pb)
    (hRadm : admissible χ 8 δa = true) (hRa : closedForm χ 8 δa ≤ Ra)
    (hRbdm : admissible χ 8 δb = true) (hRb : closedForm χ 8 δb ≤ Rb)
    (hNadm : admissible f 8 δa = true) (hNa : closedForm f 8 δa ≤ Na)
    (hNbdm : admissible f 8 δb = true) (hNb : closedForm f 8 δb ≤ Nb)
    (hN0adm : admissible f00 8 δa = true) (hN0a : closedForm f00 8 δa ≤ N0a)
    (hN0bdm : admissible f00 8 δb = true) (hN0b : closedForm f00 8 δb ≤ N0b)
    {D N N₀ Ec η₀ L F : ℚ} (k : ℕ) (hab : δa < δb)
    (hD : max (Pa - 2 * innerQ (psiPieces μ) χ + Ra) (Pb - 2 * innerQ (psiPieces μ) χ + Rb) ≤ D)
    (hN : max Na Nb ≤ N) (hN₀ : max N0a N0b ≤ N₀) (hk : k < 16) (hδk : 16 * max δb 0 ≤ k)
    (hEc : (2 + δb) * CertConstants.pow2Hi k ≤ Ec)
    (hpos : 0 ≤ D ∧ 0 ≤ N ∧ 0 ≤ N₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < L ∧ 0 ≤ F ∧ 0 ≤ 1 / 2 - μ - 2 * L)
    (hW : 0 ≤ 2 * innerQ (prim2 χ) (prim2 χ) + innerQ χ χ ∧
      0 ≤ 2 * innerQ (prim2 f) (prim2 f) + innerQ f f ∧
      0 ≤ 2 * innerQ (prim2 f00) (prim2 f00) + innerQ f00 f00)
    (hL : (D + Ec * η₀ ^ 2 * (2 * innerQ (prim2 χ) (prim2 χ) + innerQ χ χ)) *
      (N + Ec * η₀ ^ 2 * (2 * innerQ (prim2 f) (prim2 f) + innerQ f f)) ≤ (1 / 2 - μ - 2 * L) ^ 2)
    (hF : (D + Ec * η₀ ^ 2 * (2 * innerQ (prim2 χ) (prim2 χ) + innerQ χ χ)) *
      (N₀ + Ec * η₀ ^ 2 * (2 * innerQ (prim2 f00) (prim2 f00) + innerQ f00 f00)) ≤ (2 * F) ^ 2) :
    ∀ s : ℝ, 4 + 2 * (δa : ℝ) ≤ s → s ≤ 4 + 2 * (δb : ℝ) → 3 < s → s ≤ 5 →
      LineCapDefectBound s := by
  intro s hsa hsb hs3 hs5
  obtain ⟨hXin, hVin, hV₀in, hχin, hfin, hf00in⟩ := hin
  obtain ⟨hXs, hVs, hV₀s⟩ := hsec
  obtain ⟨hD0, hN0, hN₀0, hη0, hη1, hL0, hF0, hLμ⟩ := hpos
  obtain ⟨hWx, hWV, hWV₀⟩ := hW
  have hsa' : (δa : ℝ) ≤ s / 2 - 2 := by linarith
  have hsb' : s / 2 - 2 ≤ (δb : ℝ) := by linarith
  have hC2' : 4 ≤ s → smoothB (prim2 χ) 2 = true ∧ smoothB (prim2 f) 2 = true ∧
      smoothB (prim2 f00) 2 = true := fun h4 ↦ hC2 (by
        have : (0 : ℝ) ≤ δb := by linarith
        exact_mod_cast this)
  obtain ⟨hXi1, hXi2, -, hXW⟩ := lcCert_N hX1 hXin hXs hχin hs3 hab hsa' hsb' hRadm hRa hRbdm hRb
    (le_refl (max Ra Rb))
  obtain ⟨hVi1, hVi2, hVN, hVW⟩ := lcCert_N hV1 hVin hVs hfin hs3 hab hsa' hsb' hNadm hNa hNbdm hNb
    hN
  obtain ⟨hV₀i1, hV₀i2, hV₀N, hV₀W⟩ := lcCert_N hV₀1 hV₀in hV₀s hf00in hs3 hab hsa' hsb' hN0adm
    hN0a hN0bdm hN0b hN₀
  obtain ⟨hPi, hDle⟩ := lcCert_D (μ := μ) hX1 hXin hXs hχin hs3 hab hsa' hsb' hPadm hPa hPbdm hPb
    hRadm hRa hRbdm hRb hD
  obtain ⟨hE0, hE⟩ := lcCert_Ec k hk hs3 hsb' hδk hEc
  obtain ⟨hx0, hxd⟩ := lcCert_val hX1 hval.1 hval.2.1
  obtain ⟨hv0, hvd⟩ := lcCert_val hV1 hval.2.2.1 hval.2.2.2.1
  obtain ⟨hw0, hwd⟩ := lcCert_val hV₀1 hval.2.2.2.2.1 hval.2.2.2.2.2
  refine ⟨μ, pwFun (prim2 χ), pwFun (prim2 f), pwFun (prim2 f00), D, N, N₀,
    ((2 * innerQ (prim2 χ) (prim2 χ) + innerQ χ χ : ℚ) : ℝ),
    ((2 * innerQ (prim2 f) (prim2 f) + innerQ f f : ℚ) : ℝ),
    ((2 * innerQ (prim2 f00) (prim2 f00) + innerQ f00 f00 : ℚ) : ℝ), η₀, L, F,
    lcCert_profile hX1 (fun h ↦ (hC2' h).1) hXin hs3 hs5,
    lcCert_profile hV1 (fun h ↦ (hC2' h).2.1) hVin hs3 hs5,
    lcCert_profile hV₀1 (fun h ↦ (hC2' h).2.2) hV₀in hs3 hs5,
    by exact_mod_cast hx0, by exact_mod_cast hxd, by exact_mod_cast hv0, by exact_mod_cast hvd,
    by exact_mod_cast hw0, by exact_mod_cast hwd, hPi, ?_, hDle, hVN, hV₀N, ?_, ?_, ?_,
    by exact_mod_cast hη0, by exact_mod_cast hη1, by exact_mod_cast hL0, by exact_mod_cast hF0,
    by have h := (Rat.cast_le (K := ℝ)).mpr hLμ; push_cast at h ⊢; linarith, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨hXi1, hXi2⟩
    · exact ⟨hVi1, hVi2⟩
    · exact ⟨hV₀i1, hV₀i2⟩
  · exact hXW.le.trans (le_of_eq (by norm_num))
  · exact hVW.le.trans (le_of_eq (by norm_num))
  · exact hV₀W.le.trans (le_of_eq (by norm_num))
  · refine lcCert_final hE0 hE (by exact_mod_cast hD0) (by exact_mod_cast hN0)
      (by exact_mod_cast hWx) (by exact_mod_cast hWV) ?_
    have h := (Rat.cast_le (K := ℝ)).mpr hL
    push_cast at h ⊢
    exact h
  · refine lcCert_final hE0 hE (by exact_mod_cast hD0) (by exact_mod_cast hN₀0)
      (by exact_mod_cast hWx) (by exact_mod_cast hWV₀) ?_
    have h := (Rat.cast_le (K := ℝ)).mpr hF
    push_cast at h ⊢
    exact h

end Cert

end RiemannMasullo
