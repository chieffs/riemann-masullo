module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.ClosedForm
public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.CertConstants

/-!
# Rational upper bounds for the closed forms of Lemma C.1

`closedForm ps K s = c(b) Σ_d R_d d^q`, `b = 2K + 2 - 2s`, `q = b - 1`, with the brackets
`R_d = bracketAt ps K s d` exact rationals. For `d ∈ {1, 2, 3, 4}` and `q = m + k/16`
(`m k : ℕ`, `k < 16`), `d^q` is enclosed by `powLo d m k ≤ d^q ≤ powHi d m k` (`pow_encl`), from
the tables of `2^{k/16}` and `3^{k/16}`. Given an enclosure of `c(b)`,
`closedForm_le_of_formCheck` turns one computable check `formCheck … = true` (decided by the
kernel) into `closedForm ps K s ≤ c`; the arithmetic is the interval arithmetic of the
certificate: `S = Σ_d R_d [d^q]`, then `[c(b)] · S`.

The enclosures of `c(b)` (`cb_encl_of_pos`, `cb_encl_of_neg`) come from `Γ(b) = Γ(b₀) P`,
`P = ∏_{i<n} (b₀ + i)`, and `cos (πb/2) = ± T` for a table constant `T`; this file proves the
enclosures of `Γ(b₀)` for `b₀ ∈ {1/16, 1/8, 1/4, 1/2, 3/4, 7/8, 15/16, 1}`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open Real

namespace RiemannMasullo
namespace HomSob

open CertConstants

/-! ## Powers `d^q` -/

/-- Lower end of the enclosure of `d^(m + k/16)` for `d ∈ {1, 2, 3, 4}`. -/
def powLo (d : ℚ) (m k : ℕ) : ℚ :=
  if d = 1 then 1
  else if d = 2 then 2 ^ m * pow2Lo k
  else if d = 3 then 3 ^ m * pow3Lo k
  else if d = 4 then (if 2 * k < 16 then 2 ^ (2 * m) * pow2Lo (2 * k)
    else 2 ^ (2 * m + 1) * pow2Lo (2 * k - 16))
  else 0

/-- Upper end of the enclosure of `d^(m + k/16)` for `d ∈ {1, 2, 3, 4}`. -/
def powHi (d : ℚ) (m k : ℕ) : ℚ :=
  if d = 1 then 1
  else if d = 2 then 2 ^ m * pow2Hi k
  else if d = 3 then 3 ^ m * pow3Hi k
  else if d = 4 then (if 2 * k < 16 then 2 ^ (2 * m) * pow2Hi (2 * k)
    else 2 ^ (2 * m + 1) * pow2Hi (2 * k - 16))
  else 0

/-- `a^(m + k/16) = a^m a^(k/16)` for `a > 0`. -/
private theorem rpow_nat_add_div_sixteen {a : ℝ} (ha : 0 < a) (m k : ℕ) :
    a ^ ((m : ℝ) + (k : ℝ) / 16) = a ^ m * a ^ ((k : ℝ) / 16) := by
  rw [rpow_add ha, rpow_natCast]

/-- The enclosure of `d^q`, `q = m + k/16`, `d ∈ {1, 2, 3, 4}`. -/
theorem pow_encl {d : ℚ} (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) (m k : ℕ) (hk : k < 16) {q : ℝ}
    (hq : q = m + (k : ℝ) / 16) : Encl ((d : ℝ) ^ q) (powLo d m k) (powHi d m k) := by
  subst hq
  rcases hd with rfl | rfl | rfl | rfl
  · simp only [powLo, powHi, ↓reduceIte]
    push_cast
    rw [one_rpow]
    exact Encl.of_eq' (by norm_num)
  · simp only [powLo, powHi, show (2 : ℚ) ≠ 1 by norm_num, ↓reduceIte]
    push_cast
    rw [rpow_nat_add_div_sixteen (by norm_num)]
    have h := Encl.mul_rat_nonneg (q := 2 ^ m) (by positivity) (two_rpow_div_sixteen_encl k hk)
    push_cast at h
    exact h
  · simp only [powLo, powHi, show (3 : ℚ) ≠ 1 by norm_num, show (3 : ℚ) ≠ 2 by norm_num,
      ↓reduceIte]
    push_cast
    rw [rpow_nat_add_div_sixteen (by norm_num)]
    have h := Encl.mul_rat_nonneg (q := 3 ^ m) (by positivity) (three_rpow_div_sixteen_encl k hk)
    push_cast at h
    exact h
  · simp only [powLo, powHi, show (4 : ℚ) ≠ 1 by norm_num, show (4 : ℚ) ≠ 2 by norm_num,
      show (4 : ℚ) ≠ 3 by norm_num, ↓reduceIte]
    have h4 : ((4 : ℚ) : ℝ) ^ ((m : ℝ) + (k : ℝ) / 16) =
        (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) + ((2 * k : ℕ) : ℝ) / 16) := by
      rw [show ((4 : ℚ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [rpow_two]; norm_num,
        ← rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [h4]
    split_ifs with hk2
    · rw [rpow_nat_add_div_sixteen (by norm_num)]
      have h := Encl.mul_rat_nonneg (q := 2 ^ (2 * m)) (by positivity)
        (two_rpow_div_sixteen_encl (2 * k) hk2)
      push_cast at h ⊢
      exact h
    · have hk' : 2 * k - 16 < 16 := by omega
      have e : (((2 * m : ℕ) : ℝ) + ((2 * k : ℕ) : ℝ) / 16) =
          ((2 * m + 1 : ℕ) : ℝ) + ((2 * k - 16 : ℕ) : ℝ) / 16 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [e, rpow_nat_add_div_sixteen (by norm_num)]
      have h := Encl.mul_rat_nonneg (q := 2 ^ (2 * m + 1)) (by positivity)
        (two_rpow_div_sixteen_encl (2 * k - 16) hk')
      push_cast at h ⊢
      exact h

/-! ## The closed form -/

/-- The upper end of the interval enclosure of `closedForm ps K s`, from an enclosure
`[cbLo, cbHi]` of `c(b)` and `q = m + k/16`. -/
def formHi (ps : List Piece) (K : ℕ) (s : ℚ) (m k : ℕ) (cbLo cbHi : ℚ) : ℚ :=
  let Slo := ((diffs ps).map fun d ↦
    min (bracketAt ps K s d * powLo d m k) (bracketAt ps K s d * powHi d m k)).sum
  let Shi := ((diffs ps).map fun d ↦
    max (bracketAt ps K s d * powLo d m k) (bracketAt ps K s d * powHi d m k)).sum
  max (max (cbLo * Slo) (cbLo * Shi)) (max (cbHi * Slo) (cbHi * Shi))

/-- The check behind `closedForm_le_of_formCheck`: `b = 2K + 2 - 2s`, `2K + 1 - 2s = m + k/16`
with `k < 16`, every distance in `{1, 2, 3, 4}`, and `formHi ≤ c`. -/
def formCheck (ps : List Piece) (K : ℕ) (s : ℚ) (m k : ℕ) (b cbLo cbHi c : ℚ) : Bool :=
  decide (2 * (K : ℚ) + 2 - 2 * s = b) && decide (2 * (K : ℚ) + 1 - 2 * s = m + (k : ℚ) / 16) &&
    decide (k < 16) && (diffs ps).all (fun d ↦ decide (d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4)) &&
    decide (formHi ps K s m k cbLo cbHi ≤ c)

/-- A rational upper bound for the closed form of Lemma C.1 from an enclosure of `c(b)` and a
kernel check. -/
theorem closedForm_le_of_formCheck (ps : List Piece) (K : ℕ) (s : ℚ) (m k : ℕ)
    {b cbLo cbHi c : ℚ} (hcb : Encl (cb (b : ℝ)) cbLo cbHi)
    (h : formCheck ps K s m k b cbLo cbHi c = true) : closedForm ps K s ≤ c := by
  simp only [formCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hq⟩, hk⟩, hd⟩, hc⟩ := h
  have hb' : (2 * (K : ℝ) + 2 - 2 * (s : ℝ)) = (b : ℝ) := by
    have := congrArg (fun x : ℚ ↦ (x : ℝ)) hb
    push_cast at this
    exact this
  have hq' : (((2 * K + 1 - 2 * s : ℚ)) : ℝ) = (m : ℝ) + (k : ℝ) / 16 := by
    have := congrArg (fun x : ℚ ↦ (x : ℝ)) hq
    push_cast at this ⊢
    exact this
  have hS := Encl.sum (diffs ps)
    (fun d ↦ (bracketAt ps K s d : ℝ) * (d : ℝ) ^ (((2 * K + 1 - 2 * s : ℚ)) : ℝ))
    (fun d ↦ min (bracketAt ps K s d * powLo d m k) (bracketAt ps K s d * powHi d m k))
    (fun d ↦ max (bracketAt ps K s d * powLo d m k) (bracketAt ps K s d * powHi d m k))
    (fun d hdm ↦ Encl.mul_rat (bracketAt ps K s d) (pow_encl (hd d hdm) m k hk hq'))
  have hres := Encl.mul hcb hS
  unfold closedForm
  rw [hb']
  refine hres.2.trans ?_
  have hc' : ((formHi ps K s m k cbLo cbHi : ℚ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  exact hc'

/-! ## Enclosures of `c(b)` -/

/-- `c(b)` for `cos (πb/2) > 0`: from `Γ(b) = Γ(b₀) P` and enclosures of `Γ(b₀)` and of the
cosine, `c(b) ∈ [(2 gH P cH)⁻¹, (2 gL P cL)⁻¹]`. -/
theorem cb_encl_of_pos {b b₀ : ℝ} {P gL gH cL cH : ℚ} (hG : Real.Gamma b = Real.Gamma b₀ * P)
    (hGe : Encl (Real.Gamma b₀) gL gH) (hgL : 0 < gL) (hP : 0 < P)
    (hCe : Encl (Real.cos (Real.pi * b / 2)) cL cH) (hcL : 0 < cL) :
    Encl (cb b) (2 * (gH * P) * cH)⁻¹ (2 * (gL * P) * cL)⁻¹ := by
  have hGb : Encl (Real.Gamma b) (gL * P) (gH * P) := by
    have h := Encl.mul_rat_nonneg hP.le hGe
    rw [hG, mul_comm]
    exact h.mono (le_of_eq (mul_comm _ _)) (le_of_eq (mul_comm _ _))
  have h2 := Encl.mul_nonneg (Encl.mul_nonneg (Encl.of_eq 2) hGb (by norm_num) (by positivity))
    hCe (by positivity) hcL.le
  have hi := Encl.inv_pos h2 (by positivity)
  refine hi.congr ?_
  unfold cb
  push_cast
  rw [one_div]

/-- `c(b)` for `cos (πb/2) < 0`: `c(b) ∈ [(2 gL P cH)⁻¹, (2 gH P cL)⁻¹]`. -/
theorem cb_encl_of_neg {b b₀ : ℝ} {P gL gH cL cH : ℚ} (hG : Real.Gamma b = Real.Gamma b₀ * P)
    (hGe : Encl (Real.Gamma b₀) gL gH) (hgL : 0 < gL) (hP : 0 < P)
    (hCe : Encl (Real.cos (Real.pi * b / 2)) cL cH) (hcH : cH < 0) :
    Encl (cb b) (2 * (gL * P) * cH)⁻¹ (2 * (gH * P) * cL)⁻¹ := by
  have hGb : Encl (Real.Gamma b) (gL * P) (gH * P) := by
    have h := Encl.mul_rat_nonneg hP.le hGe
    rw [hG, mul_comm]
    exact h.mono (le_of_eq (mul_comm _ _)) (le_of_eq (mul_comm _ _))
  have h2 := Encl.mul_nonneg (Encl.mul_nonneg (Encl.of_eq 2) hGb (by norm_num) (by positivity))
    hCe.neg (by positivity) (by linarith)
  have hi := (Encl.inv_pos h2 (mul_pos (mul_pos (by norm_num) (mul_pos hgL hP)) (by linarith))).neg
  refine (hi.congr ?_).mono (le_of_eq ?_) (le_of_eq ?_)
  · unfold cb
    push_cast
    rw [mul_neg, inv_neg, neg_neg, one_div]
  · rw [mul_neg, inv_neg, neg_neg]
  · rw [mul_neg, inv_neg, neg_neg]

/-! ## Enclosures of `Γ(b₀)` -/

/-- `Γ(1/2) = √π`. -/
theorem gamma_one_half_encl :
    Encl (Real.Gamma (1 / 2)) 1.7724536665312298 1.7724539486260285 := by
  rw [Real.Gamma_one_half_eq]
  exact sqrt_pi_encl

/-- `Γ(1) = 1`. -/
theorem gamma_one_encl : Encl (Real.Gamma 1) 1 1 := Encl.of_eq' (by simp)

/-- `Γ(7/8) = π / (sin (π/8) Γ(1/8))`. -/
theorem gamma_seven_div_eight_encl :
    Encl (Real.Gamma (7 / 8)) (3.141592 / (0.3826834323650898 * 7.5355457101))
      (3.141593 / (0.38268343236508975 * 7.5318743068)) := by
  have hG : Real.Gamma (7 / 8) = Real.pi / (Real.sin (Real.pi / 8) * Real.Gamma (1 / 8)) := by
    have hs : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hg : 0 < Real.Gamma (1 / 8) := Real.Gamma_pos_of_pos (by norm_num)
    rw [eq_div_iff (by positivity)]
    calc Real.Gamma (7 / 8) * (Real.sin (Real.pi / 8) * Real.Gamma (1 / 8))
        = Real.Gamma (7 / 8) * Real.Gamma (1 / 8) * Real.sin (Real.pi / 8) := by ring
      _ = Real.pi := by rw [gamma_seven_div_eight_mul, div_mul_cancel₀ _ hs.ne']
  rw [hG]
  exact Encl.div_pos pi_encl (Encl.mul_nonneg sin_pi_div_eight_encl gamma_one_div_eight_encl
    (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

/-- `Γ(15/16) = π / (sin (π/16) Γ(1/16))`. -/
theorem gamma_fifteen_div_sixteen_encl :
    Encl (Real.Gamma (15 / 16)) (3.141592 / (0.19509032201612835 * 15.4830469818))
      (3.141593 / (0.1950903220161282 * 15.4792747642)) := by
  have hG : Real.Gamma (15 / 16) =
      Real.pi / (Real.sin (Real.pi / 16) * Real.Gamma (1 / 16)) := by
    have hs : 0 < Real.sin (Real.pi / 16) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hg : 0 < Real.Gamma (1 / 16) := Real.Gamma_pos_of_pos (by norm_num)
    rw [eq_div_iff (by positivity)]
    calc Real.Gamma (15 / 16) * (Real.sin (Real.pi / 16) * Real.Gamma (1 / 16))
        = Real.Gamma (15 / 16) * Real.Gamma (1 / 16) * Real.sin (Real.pi / 16) := by ring
      _ = Real.pi := by rw [gamma_fifteen_div_sixteen_mul, div_mul_cancel₀ _ hs.ne']
  rw [hG]
  exact Encl.div_pos pi_encl (Encl.mul_nonneg sin_pi_div_sixteen_encl gamma_one_div_sixteen_encl
    (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

end HomSob
end RiemannMasullo
