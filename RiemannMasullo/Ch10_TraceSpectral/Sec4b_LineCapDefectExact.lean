module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineCapDefect
import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.PwFourier
import RiemannMasullo.ForMathlib.Analysis.Fourier.WeightComparison

/-! # The Hermite-defect bound B1 on `4 ≤ s ≤ 135/32`, in exact arithmetic

Theorem 10.4.3.5(2), p. 472, at width `α = 0` (#7406). `Sec4b_LineCapDefect` reduces B1
(`LineCapHermiteDefect`) at one order `s` to the proposition `LineCapDefectBound s` about
explicit functions on the line. This file proves that proposition for `4 ≤ s ≤ 135/32`
(`lineCapDefectBound_of_mem_Icc`), from the exact certificate `cert_exact_K8.json` of the scope
note on #7406, so B1 holds there with no hypothesis (`lineCapHermiteDefect_of_mem_Icc`).

The data are piecewise polynomials with dyadic coefficients on `[-2, 0)`, `[0, 1)`, `[1, 2)`, of
degree `8`: the test function `χ` and the walls functions `f`, `f₀₀`. The profiles are their
two-fold primitives `X`, `V`, `V₀` (`HomSob.prim2`), and `μ = 0`. With `δ = s/2 - 2 ∈ [0, 7/64]`:
- `2π ∫ |τ|^s |X̂|² = ∫ g |τ|^{2δ}` with `g = 2π |χ̂|²`, since `χ̂ = -τ² X̂`; the same for `V`
  and `V₀`;
- `t ↦ ∫ g |τ|^t` is convex, so on `[0, 7/64]` it is at most its larger endpoint value
  (`integral_mul_abs_rpow_le_max`, `integral_pair_le_max`, the latter for `D` with the term
  `-2⟨Ψ, χ⟩` and the order `-2δ` for `Ψ`);
- at `δ = 0` the values are exact `L²` norms (`innerQ`); at `δ = 7/64` Hölder gives
  `∫ g |τ|^{7/32} ≤ ‖χ‖^{2·57/64} ‖χ'‖^{2·7/64}`, bounded by a rational `r` with
  `r⁶⁴ ≥ ‖χ‖^{2·57} ‖χ'‖^{2·7}`, an integer power check; for `Ψ` the order is `-7/32`, with the
  primitive `Ψ₁` in place of `Ψ'`;
- `2π ∫ (2 + τ⁴) |X̂|² = 2 ‖X‖² + ‖χ‖²` exactly.
Every rational identity and inequality is checked by `decide +kernel` or `norm_num`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open Filter Function MeasureTheory NumberField Set
open scoped NumberField
open RiemannMasullo.HomSob

set_option quotPrecheck false

namespace RiemannMasullo

/-! ## The data of the certificate -/

section Data

/-- The test function `χ` of `cert_exact_K8.json` (`δ ∈ [0, 7/64]`), continuous, with vanishing
moments of orders `0` and `1` on `[-2, 0]` and on `[0, 2]`. -/
private def lcChi : List Piece :=
  [⟨-2, 0, [42119/262144, 1260963/524288, 26019789/2097152, 34011675/1048576, 100598225/2097152,
      10918593/262144, 352268301/16777216, 23821941/4194304, 85476105/134217728]⟩,
   ⟨0, 1, [42119/262144, 6490459/2097152, -108058641/4194304, 11483005/131072, -21539315/131072,
      1466215821/8388608, -1749795663/16777216, 546223821/16777216, -69504435/16777216]⟩,
   ⟨1, 2, [24505/524288, 6729391/2097152, -108058641/4194304, 11483005/131072, -21539315/131072,
      1466215821/8388608, -1749795663/16777216, 546223821/16777216, -69504435/16777216]⟩]

/-- The walls function `f` of `cert_exact_K8.json`, whose two-fold primitive has data
`(1, -1)` at `0`. -/
private def lcF : List Piece :=
  [⟨-2, 0, [-794193/524288, 11992479/524288, 113033787/1048576, 471350365/2097152,
      2155171655/8388608, 1330563339/8388608, 385597443/8388608, 40148823/16777216,
      -67213575/67108864]⟩,
   ⟨0, 1, [-794193/524288, 50638067/2097152, -454099875/4194304, 275960035/1048576,
      -3165275575/8388608, 683167023/2097152, -2782369821/16777216, 384096999/8388608,
      -709233525/134217728]⟩,
   ⟨1, 2, [-153929/131072, 49924159/2097152, -454099875/4194304, 275960035/1048576,
      -3165275575/8388608, 683167023/2097152, -2782369821/16777216, 384096999/8388608,
      -709233525/134217728]⟩]

/-- The walls function `f₀₀` of `cert_exact_K8.json`, whose two-fold primitive has data `(1, 0)`
at `0`. -/
private def lcF00 : List Piece :=
  [⟨-2, 0, [-795971/524288, -78681/262144, 3347085/1048576, -3361635/1048576,
      -192841705/8388608, -316235745/8388608, -245774991/8388608, -46996521/4194304,
      -57033405/33554432]⟩,
   ⟨0, 1, [-795971/524288, 662359/2097152, 12292233/4194304, 2401905/524288,
      -220013395/8388608, 174327489/4194304, -133025277/4194304, 200733819/16777216,
      -240881355/134217728]⟩,
   ⟨1, 2, [-187785/131072, 483035/2097152, 12292233/4194304, 2401905/524288,
      -220013395/8388608, 174327489/4194304, -133025277/4194304, 200733819/16777216,
      -240881355/134217728]⟩]

/-- The profile `X`, the two-fold primitive of `χ`. -/
private def lcX : List Piece := prim2 lcChi

/-- The walls competitor `V`, the two-fold primitive of `f`. -/
private def lcV : List Piece := prim2 lcF

/-- The walls competitor `V₀`, the two-fold primitive of `f₀₀`. -/
private def lcV₀ : List Piece := prim2 lcF00

/-- The primitive `Ψ₁` of `Ψ = |t - 1| - 1/2` on `(0, 2)` (which has mean zero). -/
private def lcPsi1 : List Piece := prim (psiPieces 0)

end Data

/-! ## Kernel checks -/

section Checks

private theorem lcX_smooth : smoothB lcX 2 = true := by decide +kernel
private theorem lcV_smooth : smoothB lcV 2 = true := by decide +kernel
private theorem lcV₀_smooth : smoothB lcV₀ 2 = true := by decide +kernel
private theorem lcX_inside : insideB lcX (-2) 2 = true := by decide +kernel
private theorem lcV_inside : insideB lcV (-2) 2 = true := by decide +kernel
private theorem lcV₀_inside : insideB lcV₀ (-2) 2 = true := by decide +kernel
private theorem lcX_second : secondDerivB lcX lcChi = true := by decide +kernel
private theorem lcV_second : secondDerivB lcV lcF = true := by decide +kernel
private theorem lcV₀_second : secondDerivB lcV₀ lcF00 = true := by decide +kernel
private theorem lcChi_smooth : smoothB lcChi 0 = true := by decide +kernel
private theorem lcF_smooth : smoothB lcF 0 = true := by decide +kernel
private theorem lcF00_smooth : smoothB lcF00 0 = true := by decide +kernel
private theorem lcChi_inside : insideB lcChi (-2) 2 = true := by decide +kernel
private theorem lcF_inside : insideB lcF (-2) 2 = true := by decide +kernel
private theorem lcF00_inside : insideB lcF00 (-2) 2 = true := by decide +kernel

private theorem lcX_val : valQ lcX 0 0 = 0 ∧ valQ lcX 1 0 = 0 := by decide +kernel
private theorem lcV_val : valQ lcV 0 0 = 1 ∧ valQ lcV 1 0 = -1 := by decide +kernel
private theorem lcV₀_val : valQ lcV₀ 0 0 = 1 ∧ valQ lcV₀ 1 0 = 0 := by decide +kernel

private theorem lcPsi1_smooth : smoothB lcPsi1 0 = true := by decide +kernel
private theorem lcPsi1_inside : insideB lcPsi1 0 2 = true := by decide +kernel
private theorem lcPsi_inside : insideB (psiPieces 0) 0 2 = true := by decide +kernel
private theorem lcPsi1_deriv : normPw (derivPieces lcPsi1) = normPw (psiPieces 0) := by
  decide +kernel

private theorem lcPsi_l2 : innerQ (psiPieces 0) (psiPieces 0) = 1 / 6 := by decide +kernel
private theorem lcPsi1_l2 : innerQ lcPsi1 lcPsi1 = 1 / 60 := by decide +kernel
private theorem lcB : innerQ (psiPieces 0) lcChi = 359993 / 3145728 := by decide +kernel
private theorem lcChi_l2 :
    innerQ lcChi lcChi = 70981456241980247 / 841967521643888640 ∧
      innerQ (derivPieces lcChi) (derivPieces lcChi) = 10408433417913 / 4398046511104 := by
  decide +kernel
private theorem lcF_l2 :
    innerQ lcF lcF = 413469339326300367779 / 53885921385208872960 ∧
      innerQ (derivPieces lcF) (derivPieces lcF) = 3890823009518711 / 35184372088832 := by
  decide +kernel
private theorem lcF00_l2 :
    innerQ lcF00 lcF00 = 175242807218291129939 / 53885921385208872960 ∧
      innerQ (derivPieces lcF00) (derivPieces lcF00) = 1064328939776723 / 35184372088832 := by
  decide +kernel
private theorem lcX_l2 : innerQ lcX lcX = 7238829388420969289 / 3071497518956905758720 := by
  decide +kernel
private theorem lcV_l2 :
    innerQ lcV lcV = 39636619484973160542869 / 24571980151655246069760 := by
  decide +kernel
private theorem lcV₀_l2 :
    innerQ lcV₀ lcV₀ = 178734556968911206135 / 126010154623873056768 := by
  decide +kernel

/-- The Hölder endpoint bounds at `δ = 7/64`: `r⁶⁴ ≥ a⁵⁷ b⁷`. -/
private theorem lcHolder_P :
    (1 / 6 : ℚ) ^ 57 * (1 / 60) ^ 7 ≤ (64780419187 / 500000000000) ^ 64 := by
  decide +kernel
private theorem lcHolder_R :
    (70981456241980247 / 841967521643888640 : ℚ) ^ 57 * (10408433417913 / 4398046511104) ^ 7 ≤
      (121410081779 / 1000000000000) ^ 64 := by
  decide +kernel
private theorem lcHolder_N :
    (413469339326300367779 / 53885921385208872960 : ℚ) ^ 57 *
        (3890823009518711 / 35184372088832) ^ 7 ≤ (5136572272553 / 500000000000) ^ 64 := by
  decide +kernel
private theorem lcHolder_N0 :
    (175242807218291129939 / 53885921385208872960 : ℚ) ^ 57 *
        (1064328939776723 / 35184372088832) ^ 7 ≤ (4150508113659 / 1000000000000) ^ 64 := by
  decide +kernel

end Checks

/-! ## Transforms of the profiles -/

section Analysis

/-- The real Hölder step: `a^{57/64} b^{7/64} ≤ r` when `a⁵⁷ b⁷ ≤ r⁶⁴`. -/
private theorem lcExact_rpow_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : a ^ 57 * b ^ 7 ≤ r ^ 64) : a ^ (1 - 7 / 64 : ℝ) * b ^ (7 / 64 : ℝ) ≤ r := by
  have hx : 0 ≤ a ^ (1 - 7 / 64 : ℝ) * b ^ (7 / 64 : ℝ) := by positivity
  refine (pow_le_pow_iff_left₀ hx hr (by norm_num : (64 : ℕ) ≠ 0)).mp ?_
  have e1 : (a ^ (1 - 7 / 64 : ℝ)) ^ (64 : ℕ) = a ^ (57 : ℕ) := by
    rw [← Real.rpow_mul_natCast ha, show (1 - 7 / 64 : ℝ) * ((64 : ℕ) : ℝ) = ((57 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  have e2 : (b ^ (7 / 64 : ℝ)) ^ (64 : ℕ) = b ^ (7 : ℕ) := by
    rw [← Real.rpow_mul_natCast hb, show (7 / 64 : ℝ) * ((64 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  rw [mul_pow, e1, e2]
  exact h

/-- The transforms of a profile `X` with `X'' = u` (checked) and of `u`: `Û_u = -τ² Û_X` and
`Û_{u'} = iτ Û_u`. -/
private theorem lcExact_hat {X u : List Piece} (hX : smoothB X 2 = true)
    (hXin : insideB X (-2) 2 = true) (hsec : secondDerivB X u = true) (hu : smoothB u 0 = true)
    (huin : insideB u (-2) 2 = true) (τ : ℝ) :
    angularInvFourier (pwFunC u) τ = -((τ ^ 2 : ℝ) : ℂ) * angularInvFourier (pwFunC X) τ ∧
      angularInvFourier (pwFunC (derivPieces u)) τ =
        ((τ : ℂ) * Complex.I) * angularInvFourier (pwFunC u) τ := by
  have hX1 : smoothB X 1 = true := smoothB_mono (by norm_num) hX
  have hX' : smoothB (derivPieces X) 0 = true := smoothB_derivPieces hX1
  obtain ⟨-, h2⟩ := hasDerivAt_twice_of_check hX1 hsec
  have e1 := angularInvFourier_pwFunC_derivPieces (by norm_num) (smoothB_mono (by norm_num) hX)
    hXin τ
  have e2 := angularInvFourier_pwFunC_of_hasDerivAt (ps := derivPieces X) (qs := u)
    (by norm_num) hX' (insideB_derivPieces hXin) huin
    (fun t ht ↦ h2 t (by rwa [knots_derivPieces] at ht)) τ
  refine ⟨?_, angularInvFourier_pwFunC_derivPieces (by norm_num) hu huin τ⟩
  rw [e2, e1]
  push_cast
  linear_combination ((τ : ℂ) ^ 2 * angularInvFourier (pwFunC X) τ) * Complex.I_mul_I

/-- The weight at order `s`: `2π |τ|^s |Û_X|² = 2π |Û_u|² |τ|^{2(s/2 - 2)}` when `Û_u = -τ² Û_X`. -/
private theorem lcExact_sob {X u : List Piece}
    (hhat : ∀ τ, angularInvFourier (pwFunC u) τ =
      -((τ ^ 2 : ℝ) : ℂ) * angularInvFourier (pwFunC X) τ) {s : ℝ} (hs4 : 4 ≤ s) (τ : ℝ) :
    2 * Real.pi * (|τ| ^ s * ‖angularInvFourier (pwFunC X) τ‖ ^ 2) =
      2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * |τ| ^ (2 * (s / 2 - 2)) := by
  rw [hhat, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg τ)]
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [Real.zero_rpow (by linarith : s ≠ 0)]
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

/-- The scale-free data of `u` at the orders `0` and `7/32`, for `g = 2π |Û_u|²`: `∫ g = ‖u‖²`,
and `∫ g |τ|^{7/32} ≤ ‖u‖^{2·57/64} ‖u'‖^{2·7/64}` (Hölder). -/
private theorem lcExact_g {u : List Piece} (hu : smoothB u 0 = true)
    (huin : insideB u (-2) 2 = true) :
    Integrable (fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2) ∧
      (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2) = (innerQ u u : ℝ) ∧
      0 ≤ (innerQ u u : ℝ) ∧ 0 ≤ (innerQ (derivPieces u) (derivPieces u) : ℝ) ∧
      Integrable (fun τ ↦
        2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * |τ| ^ (2 * (7 / 64 : ℝ))) ∧
      (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * |τ| ^ (2 * (7 / 64 : ℝ))) ≤
        (innerQ u u : ℝ) ^ (1 - 7 / 64 : ℝ) *
          (innerQ (derivPieces u) (derivPieces u) : ℝ) ^ (7 / 64 : ℝ) := by
  have hπ := Real.pi_pos
  have hgi : Integrable fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 :=
    (integrable_norm_angularInvFourier_pwFunC_sq u).const_mul _
  have hgI : (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2) = (innerQ u u : ℝ) := by
    rw [integral_const_mul]
    exact integral_norm_angularInvFourier_pwFunC_sq u
  have hd (τ : ℝ) : 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * τ ^ 2 =
      2 * Real.pi * ‖angularInvFourier (pwFunC (derivPieces u)) τ‖ ^ 2 := by
    rw [angularInvFourier_pwFunC_derivPieces (by norm_num) hu huin τ, norm_mul, norm_mul,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
    ring
  have hg2i : Integrable fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * τ ^ 2 := by
    simp_rw [hd]
    exact (integrable_norm_angularInvFourier_pwFunC_sq _).const_mul _
  have hg2I : (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * τ ^ 2) =
      (innerQ (derivPieces u) (derivPieces u) : ℝ) := by
    simp_rw [hd]
    rw [integral_const_mul]
    exact integral_norm_angularInvFourier_pwFunC_sq _
  have ha0 : 0 ≤ (innerQ u u : ℝ) := by
    rw [← hgI]
    exact integral_nonneg fun τ ↦ by positivity
  have hb0 : 0 ≤ (innerQ (derivPieces u) (derivPieces u) : ℝ) := by
    rw [← hg2I]
    exact integral_nonneg fun τ ↦ by positivity
  obtain ⟨hi, hle⟩ := integral_mul_abs_rpow_two_mul_le_holder
    (g := fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2) (fun τ ↦ by positivity)
    hgi.aestronglyMeasurable (θ := 7 / 64) (by norm_num) (by norm_num) hgi hg2i
  rw [hgI, hg2I] at hle
  exact ⟨hgi, hgI, ha0, hb0, hi, hle⟩

/-- The `N`-type bounds for a profile `X` with `X'' = u`: integrability, `2π ∫ |τ|^s |X̂|² ≤ N̄`
for `N̄ ≥ max(‖u‖², r)`, and `2π ∫ (2 + τ⁴) |X̂|² = 2 ‖X‖² + ‖u‖²`. -/
private theorem lcExact_N {X u : List Piece} (hX : smoothB X 2 = true)
    (hXin : insideB X (-2) 2 = true) (hsec : secondDerivB X u = true) (hu : smoothB u 0 = true)
    (huin : insideB u (-2) 2 = true) {s : ℝ} (hs4 : 4 ≤ s) (hs' : s ≤ 135 / 32) {r Nb : ℚ}
    (hr0 : 0 ≤ r)
    (hr : (innerQ u u : ℝ) ^ 57 * (innerQ (derivPieces u) (derivPieces u) : ℝ) ^ 7 ≤
      (r : ℝ) ^ 64)
    (hN : max (innerQ u u : ℝ) r ≤ Nb) :
    Integrable (fun τ : ℝ ↦ |τ| ^ s * ‖lineCapHat (pwFun X) τ‖ ^ 2) ∧
      Integrable (fun τ : ℝ ↦ (2 + τ ^ 4) * ‖lineCapHat (pwFun X) τ‖ ^ 2) ∧
      2 * Real.pi * (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat (pwFun X) τ‖ ^ 2) ≤ Nb ∧
      2 * Real.pi * (∫ τ : ℝ, (2 + τ ^ 4) * ‖lineCapHat (pwFun X) τ‖ ^ 2) =
        2 * innerQ X X + innerQ u u := by
  have hπ := Real.pi_pos
  have hhat (τ : ℝ) := (lcExact_hat hX hXin hsec hu huin τ).1
  have hU (τ : ℝ) : lineCapHat (pwFun X) τ = angularInvFourier (pwFunC X) τ := rfl
  simp_rw [hU]
  obtain ⟨hgi, hgI, ha0, hb0, hgi', hgle⟩ := lcExact_g hu huin
  obtain ⟨hmi, hmle⟩ := integral_mul_abs_rpow_le_max
    (g := fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2) (fun τ ↦ by positivity)
    hgi.aestronglyMeasurable (δa := 0) (δb := 7 / 64) (δ := s / 2 - 2) (by norm_num)
    (by linarith) (by linarith) (by simpa using hgi) hgi'
  have hpt := lcExact_sob hhat hs4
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
    have e0 : (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * |τ| ^ (2 * (0 : ℝ))) =
        (innerQ u u : ℝ) := by
      simp only [mul_zero, Real.rpow_zero, mul_one]
      exact hgI
    rw [e0]
    refine (max_le_max le_rfl (hgle.trans (lcExact_rpow_le ha0 hb0 (by exact_mod_cast hr0)
      hr))).trans ?_
    exact_mod_cast hN
  · rw [e, integral_add ((integrable_norm_angularInvFourier_pwFunC_sq X).const_mul 2)
      (integrable_norm_angularInvFourier_pwFunC_sq u), integral_const_mul, mul_add,
      ← mul_assoc, mul_comm (2 * Real.pi) 2, mul_assoc, integral_norm_angularInvFourier_pwFunC_sq,
      integral_norm_angularInvFourier_pwFunC_sq]

/-- `Ψ = |t - 1| - 1/2` on `(0, 2)` agrees with its piece list off `0`. -/
private theorem lcExact_psi_eq {t : ℝ} (ht : t ≠ 0) : lineCapPsi 0 t = pwFun (psiPieces 0) t := by
  simp only [lineCapPsi, psiPieces, pwFun_cons, pwFun_nil, Piece.toFun, rEval_cons, rEval_nil]
  push_cast
  rcases lt_or_gt_of_ne ht with h | h
  · rw [ite_eq_right (fun h' ↦ by linarith [h'.1]), ite_eq_right (fun h' ↦ by linarith [h'.1]),
      ite_eq_right (fun h' ↦ by linarith [h'.1])]
    ring
  · by_cases h1 : t < 1
    · rw [ite_eq_left ⟨h, by linarith⟩, ite_eq_left ⟨h.le, h1⟩, ite_eq_right (fun h' ↦ by linarith [h'.1]),
        abs_of_neg (by linarith)]
      ring
    · by_cases h2 : t < 2
      · rw [ite_eq_left ⟨h, h2⟩, ite_eq_right (fun h' ↦ h1 h'.2), ite_eq_left ⟨by linarith, h2⟩,
          abs_of_nonneg (by linarith)]
        ring
      · rw [ite_eq_right (fun h' ↦ h2 h'.2), ite_eq_right (fun h' ↦ by linarith [h'.2]),
          ite_eq_right (fun h' ↦ h2 h'.2)]
        ring

/-- The transform of `Ψ` is that of its piece list. -/
private theorem lcExact_psiHat (τ : ℝ) :
    lineCapHat (lineCapPsi 0) τ = angularInvFourier (pwFunC (psiPieces 0)) τ := by
  unfold lineCapHat angularInvFourier
  congr 1
  refine integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with t ht
  rw [pwFunC, lcExact_psi_eq ht]

/-- The scale-free data of `Ψ` at the orders `0` and `-7/32`, for `g = 2π |Ψ̂|²`: `∫ g = ‖Ψ‖²`,
`∫ g |τ|^{-2} = ‖Ψ₁‖²`, and Hölder at `-7/32`. -/
private theorem lcExact_gP :
    Integrable (fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2) ∧
      (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2) = 1 / 6 ∧
      Integrable (fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2 *
        |τ| ^ (-2 * (7 / 64 : ℝ))) ∧
      (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2 *
        |τ| ^ (-2 * (7 / 64 : ℝ))) ≤
        (1 / 6 : ℝ) ^ (1 - 7 / 64 : ℝ) * (1 / 60 : ℝ) ^ (7 / 64 : ℝ) := by
  have hπ := Real.pi_pos
  have hd : ∀ t ∉ (knots lcPsi1).toFinset,
      HasDerivAt (pwFun lcPsi1) (pwFun (psiPieces 0) t) t := fun t ht ↦ by
    have h := hasDerivAt_pwFun_of_not_mem_knots ht
    rwa [← pwFun_normPw (derivPieces lcPsi1), lcPsi1_deriv, pwFun_normPw] at h
  have hhat (τ : ℝ) := angularInvFourier_pwFunC_of_hasDerivAt (A := 0) (B := 2) (by norm_num)
    lcPsi1_smooth lcPsi1_inside lcPsi_inside hd τ
  have hgi : Integrable fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2 :=
    (integrable_norm_angularInvFourier_pwFunC_sq _).const_mul _
  have hgI : (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2) = 1 / 6 := by
    rw [integral_const_mul, integral_norm_angularInvFourier_pwFunC_sq, lcPsi_l2]
    push_cast
    ring
  have hne : ∀ᵐ τ : ℝ, τ ≠ 0 := by
    rw [ae_iff]; simp
  have hd2 : (fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2 *
      |τ| ^ (-2 : ℝ)) =ᵐ[volume]
      fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC lcPsi1) τ‖ ^ 2 := by
    filter_upwards [hne] with τ hτ
    have hx : 0 < |τ| := abs_pos.mpr hτ
    have hx' : |τ| ≠ 0 := hx.ne'
    rw [hhat, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one,
      Real.rpow_neg hx.le, Real.rpow_two, mul_pow]
    field_simp
  have hg2i : Integrable fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2 *
      |τ| ^ (-2 : ℝ) :=
    ((integrable_norm_angularInvFourier_pwFunC_sq _).const_mul _).congr hd2.symm
  have hg2I : (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2 *
      |τ| ^ (-2 : ℝ)) = 1 / 60 := by
    rw [integral_congr_ae hd2, integral_const_mul, integral_norm_angularInvFourier_pwFunC_sq,
      lcPsi1_l2]
    push_cast
    ring
  obtain ⟨hi, hle⟩ := integral_mul_abs_rpow_neg_two_mul_le_holder
    (g := fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2)
    (fun τ ↦ by positivity) hgi.aestronglyMeasurable (θ := 7 / 64) (by norm_num) (by norm_num)
    hgi hg2i
  rw [hgI, hg2I] at hle
  exact ⟨hgi, hgI, hi, hle⟩

/-- The `D` bound for the profile `X` with `X'' = u`: integrability of the `Ψ` term and
`2π (P + 2C + R) ≤ D̄` for `D̄ ≥ max(‖Ψ‖² - 2⟨Ψ, u⟩ + ‖u‖², r_P - 2⟨Ψ, u⟩ + r_R)`. -/
private theorem lcExact_D {X u : List Piece} (hX : smoothB X 2 = true)
    (hXin : insideB X (-2) 2 = true) (hsec : secondDerivB X u = true) (hu : smoothB u 0 = true)
    (huin : insideB u (-2) 2 = true) {s : ℝ} (hs4 : 4 ≤ s) (hs' : s ≤ 135 / 32) {rP rR Db : ℚ}
    (hrP0 : 0 ≤ rP) (hrR0 : 0 ≤ rR) (hrP : (1 / 6 : ℝ) ^ 57 * (1 / 60 : ℝ) ^ 7 ≤ (rP : ℝ) ^ 64)
    (hrR : (innerQ u u : ℝ) ^ 57 * (innerQ (derivPieces u) (derivPieces u) : ℝ) ^ 7 ≤
      (rR : ℝ) ^ 64)
    (hDb : max (1 / 6 - 2 * (innerQ (psiPieces 0) u : ℝ) + innerQ u u)
      ((rP : ℝ) - 2 * (innerQ (psiPieces 0) u : ℝ) + rR) ≤ Db) :
    Integrable (fun τ : ℝ ↦ |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi 0) τ‖ ^ 2) ∧
      2 * Real.pi * ((∫ τ : ℝ, |τ| ^ (-2 * (s / 2 - 2)) * ‖lineCapHat (lineCapPsi 0) τ‖ ^ 2) +
        2 * (∫ τ : ℝ, τ ^ 2 *
          (lineCapHat (lineCapPsi 0) τ * star (lineCapHat (pwFun X) τ)).re) +
        (∫ τ : ℝ, |τ| ^ s * ‖lineCapHat (pwFun X) τ‖ ^ 2)) ≤ Db := by
  have hπ := Real.pi_pos
  have hhat (τ : ℝ) := (lcExact_hat hX hXin hsec hu huin τ).1
  have hU (τ : ℝ) : lineCapHat (pwFun X) τ = angularInvFourier (pwFunC X) τ := rfl
  simp_rw [hU, lcExact_psiHat]
  obtain ⟨hPi0, hPI0, hPi1, hPle⟩ := lcExact_gP
  obtain ⟨hRi0, hRI0, ha0, hb0, hRi1, hRle⟩ := lcExact_g hu huin
  set B : ℝ := (innerQ (psiPieces 0) u : ℝ) with hB
  obtain ⟨hPi, hRi, hle⟩ := integral_pair_le_max
    (gP := fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2)
    (gR := fun τ ↦ 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2)
    (fun τ ↦ by positivity) (fun τ ↦ by positivity) hPi0.aestronglyMeasurable
    hRi0.aestronglyMeasurable (δa := 0) (δb := 7 / 64) (δ := s / 2 - 2) (by norm_num)
    (by linarith) (by linarith) B (by simpa using hPi0) hPi1 (by simpa using hRi0) hRi1
  have hpt := lcExact_sob hhat hs4
  -- the cross term
  have hC (τ : ℝ) : τ ^ 2 * (angularInvFourier (pwFunC (psiPieces 0)) τ *
      star (angularInvFourier (pwFunC X) τ)).re =
      -(angularInvFourier (pwFunC (psiPieces 0)) τ * star (angularInvFourier (pwFunC u) τ)).re := by
    rw [hhat, star_mul', star_neg,
      show star (((τ ^ 2 : ℝ) : ℂ)) = ((τ ^ 2 : ℝ) : ℂ) from Complex.conj_ofReal _]
    rw [show angularInvFourier (pwFunC (psiPieces 0)) τ *
        (-((τ ^ 2 : ℝ) : ℂ) * star (angularInvFourier (pwFunC X) τ)) =
        -(((τ ^ 2 : ℝ) : ℂ) * (angularInvFourier (pwFunC (psiPieces 0)) τ *
          star (angularInvFourier (pwFunC X) τ))) by ring, Complex.neg_re, Complex.re_ofReal_mul]
    ring
  have hCI : 2 * Real.pi * (∫ τ : ℝ, τ ^ 2 * (angularInvFourier (pwFunC (psiPieces 0)) τ *
      star (angularInvFourier (pwFunC X) τ)).re) = -B := by
    simp_rw [hC]
    rw [integral_neg, mul_neg, integral_re_angularInvFourier_pwFunC_mul_star]
  refine ⟨?_, ?_⟩
  · refine (hPi.const_mul (2 * Real.pi)⁻¹).congr (ae_of_all _ fun τ ↦ ?_)
    beta_reduce
    field_simp
  · have eP : 2 * Real.pi * (∫ τ : ℝ, |τ| ^ (-2 * (s / 2 - 2)) *
        ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2) =
        ∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2 *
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
        ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2) +
        2 * (∫ τ : ℝ, τ ^ 2 * (angularInvFourier (pwFunC (psiPieces 0)) τ *
          star (angularInvFourier (pwFunC X) τ)).re) +
        (∫ τ : ℝ, |τ| ^ s * ‖angularInvFourier (pwFunC X) τ‖ ^ 2)) =
        (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2 *
          |τ| ^ (-2 * (s / 2 - 2))) - 2 * B +
        ∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * |τ| ^ (2 * (s / 2 - 2)) := by
      rw [← eP, ← eR]
      linear_combination 2 * hCI
    rw [e]
    refine hle.trans ?_
    have e0 : (∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC (psiPieces 0)) τ‖ ^ 2 *
        |τ| ^ (-2 * (0 : ℝ))) - 2 * B +
        ∫ τ, 2 * Real.pi * ‖angularInvFourier (pwFunC u) τ‖ ^ 2 * |τ| ^ (2 * (0 : ℝ)) =
        1 / 6 - 2 * B + innerQ u u := by
      simp only [mul_zero, Real.rpow_zero, mul_one]
      rw [hPI0, hRI0]
    rw [e0]
    have hP1 := hPle.trans (lcExact_rpow_le (by norm_num) (by norm_num)
      (by exact_mod_cast hrP0) hrP)
    have hR1 := hRle.trans (lcExact_rpow_le ha0 hb0 (by exact_mod_cast hrR0) hrR)
    refine (max_le_max le_rfl (add_le_add (sub_le_sub_right hP1 _) hR1)).trans ?_
    exact_mod_cast hDb

/-- `lineCapEc s ≤ 2.30029` for `4 ≤ s ≤ 135/32`, from `2^{7/64} ≤ 1.0788`. -/
private theorem lcExact_Ec {s : ℝ} (hs4 : 4 ≤ s) (hs' : s ≤ 135 / 32) :
    0 ≤ lineCapEc s ∧ lineCapEc s ≤ 230029 / 100000 := by
  unfold lineCapEc
  have hm : max (s / 2 - 2) 0 = s / 2 - 2 := max_eq_left (by linarith)
  rw [hm]
  have h1 : (2 : ℝ) ^ (s / 2 - 2) ≤ 2 ^ (7 / 64 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (7 / 64 : ℝ) ≤ 10788 / 10000 := by
    have hx : (0 : ℝ) ≤ 2 ^ (7 / 64 : ℝ) := by positivity
    refine (pow_le_pow_iff_left₀ hx (by norm_num) (by norm_num : (64 : ℕ) ≠ 0)).mp ?_
    rw [← Real.rpow_mul_natCast (by norm_num), show (7 / 64 : ℝ) * ((64 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
    norm_num
  have h3 : (0 : ℝ) ≤ 2 ^ (s / 2 - 2) := by positivity
  refine ⟨by positivity, ?_⟩
  calc s / 2 * 2 ^ (s / 2 - 2) ≤ 135 / 64 * (10788 / 10000) :=
        mul_le_mul (by linarith) (h1.trans h2) h3 (by norm_num)
    _ ≤ 230029 / 100000 := by norm_num

end Analysis

/-! ## The bound -/

section Bound

/-- The final arithmetic is monotone in `E = lineCapEc s`. -/
private theorem lcExact_final {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 230029 / 100000) {D N W₁ W₂ R : ℝ}
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (h : (D + 230029 / 100000 * (67 / 1024) ^ 2 * W₁) *
      (N + 230029 / 100000 * (67 / 1024) ^ 2 * W₂) ≤ R) :
    (D + E * (67 / 1024) ^ 2 * W₁) * (N + E * (67 / 1024) ^ 2 * W₂) ≤ R := by
  refine le_trans (mul_le_mul ?_ ?_ (by positivity) (by positivity)) h
  · gcongr
  · gcongr

/-- `⌊s/2⌋ = 2` on `[4, 135/32]`. -/
private theorem lcExact_sobM {s : ℝ} (hs4 : 4 ≤ s) (hs' : s ≤ 135 / 32) : sobM s = 2 := by
  unfold sobM
  rw [Nat.floor_eq_iff (by linarith)]
  constructor <;> norm_num <;> linarith

/-- A profile of class `C²` with pieces in `[-2, 2]` is a profile at order `s ∈ [4, 135/32]`. -/
private theorem lcExact_profile {X : List Piece} (hX : smoothB X 2 = true)
    (hXin : insideB X (-2) 2 = true) {s : ℝ} (hs4 : 4 ≤ s) (hs' : s ≤ 135 / 32) :
    LineCapProfile s (pwFun X) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [lcExact_sobM hs4 hs']
    exact contDiff_pwFun 2 X hX
  · refine pwFun_eq_zero_of_not_mem_Ioo (insideB_spec hXin) (smoothB_mono (by norm_num) hX) ?_
    intro h
    have h1 : (-2 : ℝ) < t := by exact_mod_cast h.1
    have h2 : t < 2 := by exact_mod_cast h.2
    have := abs_lt.mpr ⟨h1, h2⟩
    linarith

/-- The value and the derivative at `0` of a profile, from `valQ`. -/
private theorem lcExact_val {X : List Piece} (hX : smoothB X 2 = true) {v₀ v₁ : ℚ}
    (h : valQ X 0 0 = v₀ ∧ valQ X 1 0 = v₁) :
    pwFun X 0 = v₀ ∧ deriv (pwFun X) 0 = v₁ := by
  have e0 := pwFun_eq_valQ (ps := X) 0
  have e1 := deriv_pwFun_eq_valQ (smoothB_mono (by norm_num) hX) 0
  rw [Rat.cast_zero] at e0 e1
  rw [e0, e1, h.1, h.2]
  exact ⟨rfl, rfl⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). For
`4 ≤ s ≤ 135/32` the one-dimensional bound `LineCapDefectBound s` holds, with `μ = 0`, the
profiles of `cert_exact_K8.json` of the scope note on #7406, `η₀ = 67/1024`, `L = 29/5000` and
`F = 311/2000`.
Reconstruction: The paper gives no estimate for the geometric component (p. 472). The data and
the method (convexity in the order, Hölder between the orders `0` and `±2`, exact `L²` norms) are
those of the exact certificate of the scope note on #7406; every number is checked here by the
kernel. -/
theorem lineCapDefectBound_of_mem_Icc {s : ℝ} (hs4 : 4 ≤ s) (hs' : s ≤ 135 / 32) :
    LineCapDefectBound s := by
  have hπ := Real.pi_pos
  -- the `N` data of `X`, `V`, `V₀`
  obtain ⟨hXi1, hXi2, -, hXW⟩ := lcExact_N lcX_smooth lcX_inside lcX_second lcChi_smooth
    lcChi_inside hs4 hs' (r := 121410081779 / 1000000000000)
    (Nb := 121410081779 / 1000000000000) (by norm_num)
    (by rw [lcChi_l2.1, lcChi_l2.2]; exact_mod_cast lcHolder_R)
    (by rw [lcChi_l2.1]; norm_num)
  obtain ⟨hVi1, hVi2, hVN, hVW⟩ := lcExact_N lcV_smooth lcV_inside lcV_second lcF_smooth
    lcF_inside hs4 hs' (r := 5136572272553 / 500000000000) (Nb := 5136572272553 / 500000000000)
    (by norm_num) (by rw [lcF_l2.1, lcF_l2.2]; exact_mod_cast lcHolder_N)
    (by rw [lcF_l2.1]; norm_num)
  obtain ⟨hV₀i1, hV₀i2, hV₀N, hV₀W⟩ := lcExact_N lcV₀_smooth lcV₀_inside lcV₀_second
    lcF00_smooth lcF00_inside hs4 hs' (r := 4150508113659 / 1000000000000)
    (Nb := 4150508113659 / 1000000000000) (by norm_num)
    (by rw [lcF00_l2.1, lcF00_l2.2]; exact_mod_cast lcHolder_N0)
    (by rw [lcF00_l2.1]; norm_num)
  -- the `D` data
  obtain ⟨hPi, hD⟩ := lcExact_D lcX_smooth lcX_inside lcX_second lcChi_smooth lcChi_inside
    hs4 hs' (rP := 64780419187 / 500000000000) (rR := 121410081779 / 1000000000000)
    (Db := 18602051522098007 / 841967521643888640) (by norm_num) (by norm_num)
    (by
      have h := (Rat.cast_le (K := ℝ)).mpr lcHolder_P
      push_cast at h ⊢
      exact h) (by rw [lcChi_l2.1, lcChi_l2.2]; exact_mod_cast lcHolder_R)
    (by rw [lcB, lcChi_l2.1]; norm_num)
  obtain ⟨hE0, hE⟩ := lcExact_Ec hs4 hs'
  have hXv := lcExact_val lcX_smooth lcX_val
  have hVv := lcExact_val lcV_smooth lcV_val
  have hV₀v := lcExact_val lcV₀_smooth lcV₀_val
  rw [lcX_l2, lcChi_l2.1] at hXW
  rw [lcV_l2, lcF_l2.1] at hVW
  rw [lcV₀_l2, lcF00_l2.1] at hV₀W
  refine ⟨0, pwFun lcX, pwFun lcV, pwFun lcV₀, (18602051522098007 / 841967521643888640 : ℚ),
    (5136572272553 / 500000000000 : ℚ), (4150508113659 / 1000000000000 : ℚ),
    2 * ((7238829388420969289 / 3071497518956905758720 : ℚ) : ℝ) +
      ((70981456241980247 / 841967521643888640 : ℚ) : ℝ),
    2 * ((39636619484973160542869 / 24571980151655246069760 : ℚ) : ℝ) +
      ((413469339326300367779 / 53885921385208872960 : ℚ) : ℝ),
    2 * ((178734556968911206135 / 126010154623873056768 : ℚ) : ℝ) +
      ((175242807218291129939 / 53885921385208872960 : ℚ) : ℝ),
    67 / 1024, 29 / 5000, 311 / 2000,
    lcExact_profile lcX_smooth lcX_inside hs4 hs', lcExact_profile lcV_smooth lcV_inside hs4 hs',
    lcExact_profile lcV₀_smooth lcV₀_inside hs4 hs', by exact_mod_cast hXv.1,
    by exact_mod_cast hXv.2, by exact_mod_cast hVv.1, by exact_mod_cast hVv.2,
    by exact_mod_cast hV₀v.1, by exact_mod_cast hV₀v.2, hPi, ?_, hD, hVN, hV₀N, hXW.le, hVW.le,
    hV₀W.le, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨hXi1, hXi2⟩
    · exact ⟨hVi1, hVi2⟩
    · exact ⟨hV₀i1, hV₀i2⟩
  · exact lcExact_final hE0 hE (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact lcExact_final hE0 hE (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

end Bound

/-! ## B1 on `[4, 135/32]` -/

section Main

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker

variable (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)

local notation "H(" a ", " hα ", " hs ")" =>
  spectralSobolevQuotient F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans (le_of_lt hs))
local notation "jets(" χ ")" => SpectralStripJetIndex (F := F) χ a α s
local notation "Bases(" χ ", " x ", " f ")" => (IsSpectralMarkushevichBasis x f ∧ ∀ j,
  spectralSobolevDualEmbedding F a ((neg_nonpos.mpr hα).trans hα) (zero_le_one.trans hs.le) (f j) =
    (spectralStripJet_memLp χ hα (zero_le_one.trans hs.le) j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the forward direction at width zero, #7406). B1
(`LineCapHermiteDefect`) holds at width zero for `4 ≤ s ≤ 135/32`, for every Markushevich basis
realizing the strip jets, with no hypothesis.
Reconstruction: The paper gives no estimate for the geometric component (p. 472).
`lineCapHermiteDefect_of_defectBound` with `lineCapDefectBound_of_mem_Icc`. -/
theorem lineCapHermiteDefect_of_mem_Icc (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (x : jets(χ) → H(a, hα, hs))
    (f : jets(χ) → StrongDual ℂ H(a, hα, hs)) (hb : Bases(χ, x, f)) (hline : α = 0)
    (hs4 : 4 ≤ s) (hs' : s ≤ 135 / 32) :
    LineCapHermiteDefect a hα hs χ x :=
  lineCapHermiteDefect_of_defectBound a hα hs χ hχ x f hb hline (by linarith) (by linarith)
    (lineCapDefectBound_of_mem_Icc hs4 hs')

end Main

end RiemannMasullo
