module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.Continuation

/-!
# Closed forms of homogeneous Sobolev forms of piecewise polynomials (Lemma C.1)

`homSobForm_pwFunC_eq` (Lemma C.1 of the B1 certificate): for a piecewise polynomial with
rational data `ps`, of degree `≤ K` on each piece, and a rational order `s` with
`admissible ps K s = true` (nondegenerate pieces, the high-frequency condition (H), the
low-frequency condition (L), and `2s` not an odd integer), the integral
`∫ |τ|^{2s} |U τ|²` converges absolutely and `homSobForm (pwFunC ps) s = closedForm ps K s`.

The proof combines the analytic continuation `homSobForm_strip` with two algebraic steps:
dividing by `2 (-1)^{K+1} cos(πs) = 2 cos(πb/2)` and writing `Γ(b-n)⁻¹ = [b-1]_n / Γ(b)`
(`homSobForm_eq_epSumR`), and grouping the double sum over endpoints by the distance
`d = |x - x'|` (`epSumR_eq_closedForm`).
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set

namespace RiemannMasullo
namespace HomSob

variable {K : ℕ} {ps : List Piece}

/-! ## Falling factorials and `Γ` -/

/-- The real falling factorial `q (q - 1) ⋯ (q - n + 1)`. -/
def fallingR (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallingR q n * (q - n)

/-- The cast of `fallingQ` is `fallingR`. -/
theorem cast_fallingQ (q : ℚ) (n : ℕ) : ((fallingQ q n : ℚ) : ℝ) = fallingR (q : ℝ) n := by
  induction n with
  | zero => simp [fallingQ, fallingR]
  | succ n ih => simp [fallingQ, fallingR, ih]

/-- `x Γ(x+1)⁻¹ = Γ(x)⁻¹` for every real `x` (both sides vanish at the poles). -/
theorem mul_inv_Gamma_add_one (x : ℝ) : x * (Real.Gamma (x + 1))⁻¹ = (Real.Gamma x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hx, mul_inv, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

/-- `[b-1]_n Γ(b)⁻¹ = Γ(b-n)⁻¹` for every real `b`. -/
theorem fallingR_mul_inv_Gamma (b : ℝ) (n : ℕ) :
    fallingR (b - 1) n * (Real.Gamma b)⁻¹ = (Real.Gamma (b - n))⁻¹ := by
  induction n with
  | zero => simp [fallingR]
  | succ n ih =>
    rw [fallingR, mul_comm (fallingR (b - 1) n), mul_assoc, ih, Nat.cast_succ,
      ← mul_inv_Gamma_add_one (b - (n + 1)), show b - (n + 1) + 1 = b - n by ring,
      show b - 1 - n = b - (n + 1) by ring]

/-- `cos(π(2K + 2 - 2s)/2) = (-1)^{K+1} cos(πs)`. -/
theorem cos_pi_b_div_two (K : ℕ) (s : ℝ) :
    Real.cos (Real.pi * (2 * K + 2 - 2 * s) / 2) = (-1 : ℝ) ^ (K + 1) * Real.cos (Real.pi * s) := by
  rw [show Real.pi * (2 * K + 2 - 2 * s) / 2 = ((K + 1 : ℕ) : ℝ) * Real.pi - Real.pi * s by
    push_cast; ring, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  ring

/-- The kernel of the closed form: `c(b) [b-1]_n |d|^{b-1-n} sgn(d)^n`, zero at `d = 0`. -/
def kF (K : ℕ) (s : ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  if d = 0 then 0 else
    cb (2 * K + 2 - 2 * s) * fallingR (2 * K + 1 - 2 * s) n * |d| ^ (2 * K + 1 - 2 * s - n) *
      sgnR d ^ n

/-- Dividing the identity of `homSobForm_strip` by `2 (-1)^{K+1} cos(πs)`. -/
theorem kF_eq {s : ℝ} (hcos : Real.cos (Real.pi * s) ≠ 0) (n : ℕ) (d : ℝ) :
    (2 * (-1 : ℝ) ^ (K + 1) * Real.cos (Real.pi * s))⁻¹ * tR K s n d = kF K s n d := by
  unfold tR kF
  split_ifs with hd
  · simp
  · have h := fallingR_mul_inv_Gamma (2 * K + 2 - 2 * s) n
    rw [show (2 * K + 2 - 2 * s - 1 : ℝ) = 2 * K + 1 - 2 * s by ring] at h
    rw [cb, ← h, cos_pi_b_div_two]
    have h1 : ((-1 : ℝ) ^ (K + 1)) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; norm_num
    have hne : (-1 : ℝ) ^ (K + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show (2 * K + 1 - 2 * s - n : ℝ) = 2 * K + 1 - 2 * s - n from rfl]
    field_simp

/-- **The closed form as a double sum over endpoints**, at any order `s` in the strip of
`homSobForm_strip` with `cos(πs) ≠ 0`. -/
theorem homSobForm_eq_epSumR (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) (ν r : ℕ)
    (hν : ∀ x : ℚ, ∀ j, jumpAt ps x j ≠ 0 → ν ≤ j) (hmom : ∀ k < r, momentQ ps k = 0) {s : ℝ}
    (hs0 : -(2 * r + 1) / 2 < s) (hs1 : s < ν + 1 / 2) (hcos : Real.cos (Real.pi * s) ≠ 0) :
    Integrable (fun τ : ℝ ↦ |τ| ^ (2 * s) * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2) ∧
      homSobForm (pwFunC ps) s =
        epSumR ps K fun j j' d ↦ (-1 : ℝ) ^ (K - j) * kF K s (2 * K - j - j') d := by
  obtain ⟨hint, heq⟩ := homSobForm_strip hps ν r hν hmom hs0 hs1
  refine ⟨hint, ?_⟩
  have hc : 2 * (-1 : ℝ) ^ (K + 1) * Real.cos (Real.pi * s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))) hcos
  rw [← inv_mul_cancel_left₀ hc (homSobForm (pwFunC ps) s), heq, mul_epSumR]
  refine epSumR_congr fun j _ j' _ d ↦ ?_
  rw [← kF_eq hcos]
  ring

/-! ## Grouping by distance -/

/-- Two list sums commute. -/
theorem list_sum_comm {α β M : Type*} [AddCommMonoid M] (l₁ : List α) (l₂ : List β)
    (F : α → β → M) :
    (l₁.map fun a ↦ (l₂.map fun b ↦ F a b).sum).sum =
      (l₂.map fun b ↦ (l₁.map fun a ↦ F a b).sum).sum := by
  induction l₂ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l₁ with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, add_zero]
  | cons b l₂ ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction l₁ with
    | nil => simp
    | cons a l₁ ih₁ =>
      simp only [List.map_cons, List.sum_cons, ih₁]
      abel

/-- A list sum and a `Finset` sum commute. -/
theorem list_finset_sum_comm {α β M : Type*} [AddCommMonoid M] (l : List α) (t : Finset β)
    (F : α → β → M) :
    (l.map fun a ↦ ∑ b ∈ t, F a b).sum = ∑ b ∈ t, (l.map fun a ↦ F a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- Over a list without duplicates, `Σ_δ [f = δ] X = [f ∈ D] X`. -/
theorem list_sum_ite_eq {α M : Type*} [DecidableEq α] [AddCommMonoid M] (D : List α)
    (hD : D.Nodup) (f : α) (X : M) :
    (D.map fun δ ↦ if f = δ then X else 0).sum = if f ∈ D then X else 0 := by
  induction D with
  | nil => simp
  | cons δ D ih =>
    rw [List.nodup_cons] at hD
    simp only [List.map_cons, List.sum_cons, ih hD.2, List.mem_cons]
    by_cases h : f = δ
    · subst h
      simp [hD.1]
    · simp [h]

/-- The rational sign factor of `bracketAt` is `sgn(x)^n` for `x ≠ 0`. -/
theorem cast_ite_sgn (x : ℚ) (hx : x ≠ 0) (n : ℕ) :
    (((if x > 0 ∨ n % 2 = 0 then 1 else -1 : ℚ)) : ℝ) = sgnR (x : ℝ) ^ n := by
  unfold sgnR
  rcases lt_or_gt_of_ne hx with h | h
  · have h' : ¬ (0 : ℝ) < x := by exact_mod_cast not_lt.mpr h.le
    rw [ite_eq_right h']
    rcases Nat.even_or_odd n with he | ho
    · rw [ite_eq_left (Or.inr (Nat.even_iff.mp he)), he.neg_one_pow]; simp
    · rw [ite_eq_right (by rw [not_or]; exact ⟨not_lt.mpr h.le, by have := Nat.odd_iff.mp ho; omega⟩),
        ho.neg_one_pow]; simp
  · have h' : (0 : ℝ) < x := by exact_mod_cast h
    rw [ite_eq_left (Or.inl h), ite_eq_left h']
    simp

/-- The rational parity factor of `bracketAt` is `(-1)^m`. -/
theorem cast_ite_neg_one (m : ℕ) :
    (((if m % 2 = 0 then 1 else -1 : ℚ)) : ℝ) = (-1 : ℝ) ^ m := by
  rcases Nat.even_or_odd m with he | ho
  · rw [ite_eq_left (Nat.even_iff.mp he), he.neg_one_pow]; simp
  · rw [ite_eq_right (by have := Nat.odd_iff.mp ho; omega), ho.neg_one_pow]; simp

/-- The cast of a rational list sum, multiplied by real numbers on both sides. -/
theorem cast_list_sum_mul {α : Type*} (l : List α) (g : α → ℚ) (c d : ℝ) :
    c * (((l.map g).sum : ℚ) : ℝ) * d = (l.map fun a ↦ c * (g a : ℝ) * d).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, Rat.cast_add, List.map_cons, List.sum_cons, ← ih]
    ring

/-- The cast of a rational list sum over `List.range n` is a `Finset` sum. -/
theorem cast_list_sum_range (n : ℕ) (g : ℕ → ℚ) :
    ((((List.range n).map g).sum : ℚ) : ℝ) = ∑ j ∈ Finset.range n, (g j : ℝ) := by
  rw [list_sum_map_range]; push_cast; rfl

/-- One bracket times its power of the distance, as a sum over the pairs of endpoints at that
distance. -/
theorem cb_mul_bracketAt (s : ℚ) {δ : ℚ} (hδ : 0 < δ) :
    cb (2 * K + 2 - 2 * (s : ℝ)) * ((bracketAt ps K s δ : ℝ) *
        (δ : ℝ) ^ ((2 * K + 1 - 2 * s : ℚ) : ℝ)) =
      ((endpoints ps).map fun e ↦ ((endpoints ps).map fun e' ↦
        if |e.1 - e'.1| = δ then
          ∑ j ∈ Finset.range (K + 1), ∑ j' ∈ Finset.range (K + 1),
            (epW e j : ℝ) * (epW e' j' : ℝ) *
              ((-1 : ℝ) ^ (K - j) * kF K s (2 * K - j - j') ((e.1 : ℝ) - e'.1))
        else 0).sum).sum := by
  simp only [bracketAt]
  rw [← mul_assoc, cast_list_sum_mul]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  rw [cast_list_sum_mul]
  congr 1
  refine List.map_congr_left fun e' _ ↦ ?_
  split_ifs with hd
  · have hΔ : e.1 - e'.1 ≠ 0 := by
      intro h; rw [h, abs_zero] at hd; linarith
    have hΔr : ((e.1 : ℝ) - e'.1) ≠ 0 := by exact_mod_cast hΔ
    have habs : |((e.1 : ℝ) - e'.1)| = (δ : ℝ) := by
      rw [← hd]; push_cast; rfl
    have hδ0 : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
    rw [cast_list_sum_range, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cast_list_sum_range, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    simp only [kF, ite_eq_right hΔr, habs, epW]
    push_cast
    rw [cast_ite_sgn _ hΔ, cast_ite_neg_one, cast_fallingQ]
    push_cast
    rw [Real.rpow_sub_natCast hδ0]
    field_simp
  · simp

/-- Grouping the double sum over endpoints by distance gives the closed form. -/
theorem epSumR_eq_closedForm (s : ℚ) :
    (epSumR ps K fun j j' d ↦ (-1 : ℝ) ^ (K - j) * kF K s (2 * K - j - j') d) =
      closedForm ps K s := by
  rw [closedForm, ← List.sum_map_mul_left]
  have hpos : ∀ δ ∈ diffs ps, 0 < δ := by
    intro δ hδ
    simp only [diffs, List.mem_dedup, List.mem_filter] at hδ
    exact of_decide_eq_true hδ.2
  rw [List.map_congr_left fun δ hδ ↦ cb_mul_bracketAt (ps := ps) (K := K) s (hpos δ hδ),
    list_sum_comm]
  unfold epSumR
  congr 1
  refine List.map_congr_left fun e he ↦ ?_
  rw [list_sum_comm, ← list_finset_sum_comm]
  congr 1
  refine List.map_congr_left fun e' he' ↦ ?_
  rw [list_sum_ite_eq (diffs ps) (List.nodup_dedup _)]
  split_ifs with hmem
  · rfl
  · -- the distance is zero, and so is every term
    have h0 : e.1 - e'.1 = 0 := by
      by_contra hne
      apply hmem
      simp only [diffs, List.mem_dedup, List.mem_filter, List.mem_flatMap, List.mem_map]
      exact ⟨⟨e, he, e', he', rfl⟩, decide_eq_true (abs_pos.mpr hne)⟩
    have h0r : (e.1 : ℝ) - e'.1 = 0 := by exact_mod_cast h0
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
    simp [kF, h0r]

/-! ## Unpacking `admissible` -/

/-- The content of `admissible ps K s = true`. -/
theorem admissible_spec {s : ℚ} (h : admissible ps K s = true) :
    (∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) ∧
      (∀ e ∈ endpoints ps, ∀ j < K + 1, ∀ j' < K + 1, jumpAt ps e.1 j = 0 ∨
        jumpAt ps e.1 j' = 0 ∨ 2 * s < ((j + j' + 1 : ℕ) : ℚ)) ∧
      (∀ k < momentsNeeded s, momentQ ps k = 0) ∧
      ¬ ((2 * s).den = 1 ∧ (2 * s).num % 2 = 1) := by
  simp only [admissible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rintro ⟨ha, hb⟩
  rcases h4 with h4 | h4 <;> exact h4 (by assumption)

/-- The coefficient list of an endpoint is that of a piece. -/
theorem mem_endpoints_coeffs {e : ℚ × ℚ × List ℚ} (he : e ∈ endpoints ps) :
    ∃ P ∈ ps, e.2.2 = P.c := by
  simp only [endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨P, hP, h | h⟩ := he <;> exact ⟨P, hP, by rw [h]⟩

/-- A nonzero jump sits at an endpoint and has order `≤ K`. -/
theorem jumpAt_ne_zero (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) {x : ℚ} {j : ℕ}
    (h : jumpAt ps x j ≠ 0) : (∃ e ∈ endpoints ps, e.1 = x) ∧ j ≤ K := by
  by_contra hc
  apply h
  unfold jumpAt
  refine List.sum_eq_zero fun y hy ↦ ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  split_ifs with hex
  · obtain ⟨P, hP, hc'⟩ := mem_endpoints_coeffs he
    have hjK : K < j := by
      by_contra hjK
      exact hc ⟨⟨e, he, hex⟩, not_lt.mp hjK⟩
    have hlen : (qDerivN j e.2.2).length = 0 := by
      rw [length_qDerivN, hc']; have := (hps P hP).2; omega
    rw [List.eq_nil_of_length_eq_zero hlen]
    simp [qEval]
  · rfl

/-- `cos(πs) ≠ 0` when `2s` is not an odd integer. -/
theorem cos_ne_zero_of_not_odd {s : ℚ} (h : ¬ ((2 * s).den = 1 ∧ (2 * s).num % 2 = 1)) :
    Real.cos (Real.pi * s) ≠ 0 := by
  intro hc
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
  have hs : ((2 * s : ℚ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
    push_cast
    have := Real.pi_pos
    field_simp at hk
    linarith
  have hs' : 2 * s = ((2 * k + 1 : ℤ) : ℚ) := by exact_mod_cast hs
  apply h
  rw [hs', Rat.den_intCast, Rat.num_intCast]
  exact ⟨rfl, by omega⟩

/-- The strip condition at the low end: `-(2r+1)/2 < s` for `r = momentsNeeded s`. -/
theorem lt_of_momentsNeeded (s : ℚ) : -(2 * (momentsNeeded s : ℝ) + 1) / 2 < (s : ℝ) := by
  have h : -(2 * (momentsNeeded s : ℚ) + 1) / 2 < s := by
    unfold momentsNeeded
    split_ifs with h1
    · push_cast; linarith
    · have h2 := Int.lt_floor_add_one ((-1 - 2 * s) / 2)
      have h3 := Int.self_le_toNat (⌊(-1 - 2 * s) / 2⌋ + 1)
      have h4 : ((⌊(-1 - 2 * s) / 2⌋ + 1 : ℤ) : ℚ) ≤
          (((⌊(-1 - 2 * s) / 2⌋ + 1).toNat : ℤ) : ℚ) := by exact_mod_cast h3
      push_cast at h4 ⊢
      linarith
  exact_mod_cast h

/-- The strip condition at the high end. -/
theorem exists_nu (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) {s : ℚ}
    (hH : ∀ e ∈ endpoints ps, ∀ j < K + 1, ∀ j' < K + 1, jumpAt ps e.1 j = 0 ∨
      jumpAt ps e.1 j' = 0 ∨ 2 * s < ((j + j' + 1 : ℕ) : ℚ)) :
    ∃ ν : ℕ, (∀ x : ℚ, ∀ j, jumpAt ps x j ≠ 0 → ν ≤ j) ∧ (s : ℝ) < ν + 1 / 2 := by
  classical
  by_cases hex : ∃ j, ∃ x : ℚ, jumpAt ps x j ≠ 0
  · refine ⟨Nat.find hex, fun x j hj ↦ Nat.find_min' hex ⟨x, hj⟩, ?_⟩
    obtain ⟨x, hx⟩ := Nat.find_spec hex
    obtain ⟨⟨e, he, rfl⟩, hK⟩ := jumpAt_ne_zero hps hx
    rcases hH e he (Nat.find hex) (by omega) (Nat.find hex) (by omega) with h | h | h
    · exact absurd h hx
    · exact absurd h hx
    · have : (s : ℝ) * 2 < (Nat.find hex : ℝ) * 2 + 1 := by
        have h' : ((2 * s : ℚ) : ℝ) < (((Nat.find hex + Nat.find hex + 1 : ℕ) : ℚ) : ℝ) := by
          exact_mod_cast h
        push_cast at h'
        linarith
      linarith
  · simp only [not_exists, not_not] at hex
    refine ⟨⌈(s : ℝ)⌉₊ + 1, fun x j hj ↦ absurd (hex j x) hj, ?_⟩
    have := Nat.le_ceil (s : ℝ)
    push_cast
    linarith

/-! ## Lemma C.1 -/

/-- Lemma C.1 of the B1 certificate: the homogeneous Sobolev form of a piecewise polynomial with
rational data, at a rational order satisfying (H), (L) and `2s ∉ 2ℤ + 1`, is the closed form
`c(b) Σ_d R_d d^{b-1}`, `b = 2K + 2 - 2s`, and the integral converges absolutely.

Paper: Theorem 10.4.3.5(2), p. 472 (the input `LineCapHermiteDefect` for `3 < s ≤ 5`).
Reconstruction: Lemma C.1 of the B1 certificate (`b1/stage0_README.md` §2.8, README §3.5). The
proof proves the Riesz identity `(2π)⁻¹ ∫ |τ|^{-a} |û|² = c(a) ∫∫ u u |x-y|^{a-1}` for
`0 < a < 1`, evaluates the double integral by repeated integration by parts, and continues
analytically in the order through the Mellin transform of `|û|²` on the strip given by (H)
and (L). -/
theorem homSobForm_pwFunC_eq (ps : List Piece) (K : ℕ) (s : ℚ) (h : admissible ps K s = true) :
    MeasureTheory.Integrable
        (fun τ : ℝ ↦ |τ| ^ (2 * (s : ℝ)) * ‖angularInvFourier (pwFunC ps) τ‖ ^ 2) ∧
      homSobForm (pwFunC ps) s = closedForm ps K s := by
  obtain ⟨hps, hH, hL, hodd⟩ := admissible_spec h
  obtain ⟨ν, hν, hs1⟩ := exists_nu hps hH
  obtain ⟨hint, heq⟩ := homSobForm_eq_epSumR hps ν (momentsNeeded s) hν hL
    (lt_of_momentsNeeded s) hs1 (cos_ne_zero_of_not_odd hodd)
  exact ⟨hint, heq.trans (epSumR_eq_closedForm s)⟩

end HomSob
end RiemannMasullo
