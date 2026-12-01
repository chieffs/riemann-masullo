module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.Defs
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Piecewise polynomials with rational data: calculus

Basic calculus for the definitions of `HomSob.Defs`.

* `hasDerivAt_rEval`: `rEval (qDeriv c)` is the derivative of `rEval c`, and
  `rEval_qDerivN_eq_zero`: the `j`-th derivative vanishes once `j ≥ c.length`.
* `integral_rEval_smul_eq`: repeated integration by parts of a polynomial against the
  `(K+1)`-th derivative of a function, on one interval.
* `integral_pwFun_smul_eq`: the same for a piecewise polynomial on the whole line; the result is
  a sum over the `endpoints` with the weights `epW`.
* `integral_pwFun_mul_pow`: the moments of a piecewise polynomial are `momentQ`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set

namespace RiemannMasullo
namespace HomSob

/-! ## Polynomial evaluation and derivatives -/

/-- `rEval` on the empty list. -/
@[simp] theorem rEval_nil (x : ℝ) : rEval [] x = 0 := rfl

/-- `rEval` on a cons (Horner step). -/
@[simp] theorem rEval_cons (c : ℚ) (cs : List ℚ) (x : ℝ) :
    rEval (c :: cs) x = (c : ℝ) + x * rEval cs x := rfl

/-- `qEval` and `rEval` agree on rational points. -/
theorem cast_qEval (c : List ℚ) (x : ℚ) : ((qEval c x : ℚ) : ℝ) = rEval c (x : ℝ) := by
  induction c with
  | nil => simp [qEval]
  | cons c cs ih => simp [qEval, ih]

/-- Shifting the index of `qDerivAux` adds the polynomial itself. -/
theorem rEval_qDerivAux_succ (m : ℕ) (c : List ℚ) (x : ℝ) :
    rEval (qDerivAux (m + 1) c) x = rEval (qDerivAux m c) x + rEval c x := by
  induction c generalizing m with
  | nil => simp [qDerivAux]
  | cons c cs ih =>
    simp only [qDerivAux, rEval_cons, ih (m + 1)]
    push_cast
    ring

/-- `qDerivAux 1` of a tail, in terms of the derivative. -/
theorem rEval_qDerivAux_one (cs : List ℚ) (x : ℝ) :
    rEval (qDerivAux 1 cs) x = rEval cs x + x * rEval (qDeriv cs) x := by
  cases cs with
  | nil => simp [qDerivAux, qDeriv]
  | cons c cs =>
    have h := rEval_qDerivAux_succ 1 cs x
    simp only [qDerivAux, qDeriv, List.tail_cons, rEval_cons] at h ⊢
    rw [h]
    push_cast
    ring

/-- The derivative of `rEval c` is `rEval (qDeriv c)`. -/
theorem hasDerivAt_rEval (c : List ℚ) (x : ℝ) :
    HasDerivAt (rEval c) (rEval (qDeriv c) x) x := by
  induction c generalizing x with
  | nil =>
    have hf : rEval [] = fun _ ↦ (0 : ℝ) := rfl
    have he : rEval (qDeriv []) x = 0 := rfl
    rw [hf, he]
    exact hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
    have hf : rEval (c :: cs) = fun y ↦ (c : ℝ) + y * rEval cs y := rfl
    have h := ((hasDerivAt_id x).mul (ih x)).const_add (c : ℝ)
    have he : rEval (qDeriv (c :: cs)) x = 1 * rEval cs x + id x * rEval (qDeriv cs) x := by
      show rEval (qDerivAux 1 cs) x = _
      rw [rEval_qDerivAux_one]
      simp
    rw [hf, he]
    exact h

/-- `rEval c` is differentiable. -/
theorem differentiable_rEval (c : List ℚ) : Differentiable ℝ (rEval c) :=
  fun x ↦ (hasDerivAt_rEval c x).differentiableAt

/-- `rEval c` is continuous. -/
theorem continuous_rEval (c : List ℚ) : Continuous (rEval c) :=
  (differentiable_rEval c).continuous

/-- The `(j+1)`-th derivative is the derivative of the `j`-th. -/
theorem qDerivN_succ' (j : ℕ) (c : List ℚ) : qDerivN (j + 1) c = qDeriv (qDerivN j c) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => exact ih (qDeriv c)

/-- `qDerivAux` preserves the length. -/
theorem length_qDerivAux (n : ℕ) (c : List ℚ) : (qDerivAux n c).length = c.length := by
  induction c generalizing n with
  | nil => rfl
  | cons c cs ih => simp [qDerivAux, ih]

/-- `qDeriv` shortens the list by one. -/
theorem length_qDeriv (c : List ℚ) : (qDeriv c).length = c.length - 1 := by
  simp [qDeriv, length_qDerivAux]

/-- `qDerivN j` shortens the list by `j`. -/
theorem length_qDerivN (j : ℕ) (c : List ℚ) : (qDerivN j c).length = c.length - j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [qDerivN_succ', length_qDeriv, ih]; omega

/-- The `j`-th derivative vanishes once `j ≥ c.length`. -/
theorem rEval_qDerivN_eq_zero {j : ℕ} {c : List ℚ} (h : c.length ≤ j) (x : ℝ) :
    rEval (qDerivN j c) x = 0 := by
  have : qDerivN j c = [] := List.eq_nil_of_length_eq_zero (by rw [length_qDerivN]; omega)
  rw [this, rEval_nil]

/-- The derivative of the `j`-th derivative. -/
theorem hasDerivAt_rEval_qDerivN (j : ℕ) (c : List ℚ) (x : ℝ) :
    HasDerivAt (rEval (qDerivN j c)) (rEval (qDerivN (j + 1) c) x) x := by
  rw [qDerivN_succ']
  exact hasDerivAt_rEval _ x

/-! ## Integration by parts on one interval -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Repeated integration by parts of a polynomial of degree `≤ K` against the `(K+1)`-th
derivative of a function: if `φ m` is continuous for `m ≤ K` and has derivative `φ (m+1)` off a
countable set, then
`∫_α^β P φ_{K+1} = Σ_{j ≤ K} (-1)^j (P^{(j)}(β) φ_{K-j}(β) - P^{(j)}(α) φ_{K-j}(α))`. -/
theorem integral_rEval_smul_eq (K : ℕ) (c : List ℚ) (hc : c.length ≤ K + 1) {α β : ℝ}
    (hαβ : α ≤ β) (φ : ℕ → ℝ → E) (S : Set ℝ) (hS : S.Countable)
    (hcont : ∀ m ≤ K, Continuous (φ m))
    (hder : ∀ m ≤ K, ∀ x ∉ S, HasDerivAt (φ m) (φ (m + 1) x) x)
    (hint : IntervalIntegrable (φ (K + 1)) volume α β) :
    ∫ x in α..β, rEval c x • φ (K + 1) x =
      ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j •
        (rEval (qDerivN j c) β • φ (K - j) β - rEval (qDerivN j c) α • φ (K - j) α) := by
  set F : ℝ → E := fun x ↦ ∑ j ∈ Finset.range (K + 1),
    (-1 : ℝ) ^ j • (rEval (qDerivN j c) x • φ (K - j) x) with hF
  -- the telescoping terms
  set A : ℕ → ℝ → E := fun j x ↦ rEval (qDerivN j c) x • φ (K + 1 - j) x with hA
  have hderF : ∀ x ∉ S, HasDerivAt F (rEval c x • φ (K + 1) x) x := by
    intro x hx
    have hterm : ∀ j ∈ Finset.range (K + 1), HasDerivAt
        (fun y ↦ (-1 : ℝ) ^ j • (rEval (qDerivN j c) y • φ (K - j) y))
        ((-1 : ℝ) ^ j • (A (j + 1) x + A j x)) x := by
      intro j hj
      have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 := hasDerivAt_rEval_qDerivN j c x
      have h2 := hder (K - j) (Nat.sub_le K j) x hx
      have h3 := (h1.smul h2).const_smul ((-1 : ℝ) ^ j)
      convert h3 using 2
      simp only [hA]
      rw [show K + 1 - (j + 1) = K - j by omega, show K + 1 - j = K - j + 1 by omega]
      abel
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    · symm
      have htel : ∀ j, (-1 : ℝ) ^ j • (A (j + 1) x + A j x) =
          (-(-1 : ℝ) ^ (j + 1) • A (j + 1) x) - (-(-1 : ℝ) ^ j • A j x) := by
        intro j
        rw [pow_succ]
        simp only [neg_smul, smul_add, mul_neg, mul_one, neg_neg, sub_neg_eq_add]
      simp_rw [htel]
      rw [Finset.sum_range_sub (fun j ↦ -(-1 : ℝ) ^ j • A j x)]
      simp only [hA, pow_zero, neg_smul, one_smul, Nat.sub_zero, Nat.sub_self]
      rw [rEval_qDerivN_eq_zero (j := K + 1) (by omega) x]
      simp only [zero_smul, smul_zero, neg_zero, zero_sub, neg_neg]
      rfl
  have hcontF : Continuous F := by
    refine continuous_finsetSum _ fun j hj ↦ ?_
    have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ((continuous_rEval _).smul (hcont (K - j) (Nat.sub_le K j))).const_smul _
  have hint' : IntervalIntegrable (fun x ↦ rEval c x • φ (K + 1) x) volume α β :=
    hint.continuousOn_smul (continuous_rEval c).continuousOn
  rw [integral_eq_of_hasDerivAt_off_countable_of_le F _ hαβ hS hcontF.continuousOn
    (fun x hx ↦ hderF x hx.2) hint']
  simp only [hF, ← Finset.sum_sub_distrib, ← smul_sub]

/-! ## Piecewise polynomials -/

/-- The weight of an endpoint `e = (x, ±1, c)` at order `j`: `±P^{(j)}(x)`. -/
def epW (e : ℚ × ℚ × List ℚ) (j : ℕ) : ℚ := e.2.1 * qEval (qDerivN j e.2.2) e.1

/-- The empty piecewise polynomial is zero. -/
@[simp] theorem pwFun_nil (t : ℝ) : pwFun [] t = 0 := by simp [pwFun]

/-- `pwFun` of a cons is a sum. -/
theorem pwFun_cons (P : Piece) (ps : List Piece) (t : ℝ) :
    pwFun (P :: ps) t = P.toFun t + pwFun ps t := by simp [pwFun]

/-- `endpoints` of a cons. -/
theorem endpoints_cons (P : Piece) (ps : List Piece) :
    endpoints (P :: ps) = (P.a, 1, P.c) :: (P.b, -1, P.c) :: endpoints ps := by
  simp [endpoints]

/-- The function of a piece times `f` is an indicator. -/
theorem toFun_smul_eq_indicator (P : Piece) (f : ℝ → E) (t : ℝ) :
    P.toFun t • f t = (Ico (P.a : ℝ) P.b).indicator (fun t ↦ rEval P.c t • f t) t := by
  by_cases h : (P.a : ℝ) ≤ t ∧ t < (P.b : ℝ)
  · simp [Piece.toFun, h]
  · rw [indicator_of_notMem (show t ∉ Ico (P.a : ℝ) P.b from h)]
    simp [Piece.toFun, h]

/-- A piece times a function integrable on its interval is integrable. -/
theorem integrable_toFun_smul (P : Piece) (hP : P.a ≤ P.b) {f : ℝ → E}
    (hf : IntervalIntegrable f volume P.a P.b) : Integrable fun t ↦ P.toFun t • f t := by
  simp_rw [toFun_smul_eq_indicator]
  have hP' : (P.a : ℝ) ≤ P.b := by exact_mod_cast hP
  have h1 : IntervalIntegrable (fun t ↦ rEval P.c t • f t) volume P.a P.b :=
    hf.continuousOn_smul (continuous_rEval _).continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hP'] at h1
  rw [integrable_indicator_iff measurableSet_Ico]
  exact ((integrableOn_Icc_iff_integrableOn_Ioc).mpr h1).mono_set Ico_subset_Icc_self

/-- The integral of a piece times `f` is an interval integral. -/
theorem integral_toFun_smul (P : Piece) (hP : P.a ≤ P.b) (f : ℝ → E) :
    ∫ t, P.toFun t • f t = ∫ t in (P.a : ℝ)..P.b, rEval P.c t • f t := by
  have hP' : (P.a : ℝ) ≤ P.b := by exact_mod_cast hP
  simp_rw [toFun_smul_eq_indicator]
  rw [integral_indicator measurableSet_Ico, intervalIntegral.integral_of_le hP',
    integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

/-- A piecewise polynomial times a function integrable on each piece is integrable. -/
theorem integrable_pwFun_smul (ps : List Piece) (hps : ∀ P ∈ ps, P.a ≤ P.b) {f : ℝ → E}
    (hf : ∀ P ∈ ps, IntervalIntegrable f volume P.a P.b) :
    Integrable fun t ↦ pwFun ps t • f t := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    simp_rw [pwFun_cons, add_smul]
    exact (integrable_toFun_smul P (hps P (by simp)) (hf P (by simp))).add
      (ih (fun Q hQ ↦ hps Q (by simp [hQ])) (fun Q hQ ↦ hf Q (by simp [hQ])))

/-- The integral of a piecewise polynomial times a function, piece by piece. -/
theorem integral_pwFun_smul (ps : List Piece) (hps : ∀ P ∈ ps, P.a ≤ P.b) {f : ℝ → E}
    (hf : ∀ P ∈ ps, IntervalIntegrable f volume P.a P.b) :
    ∫ t, pwFun ps t • f t = (ps.map fun P ↦ ∫ t in (P.a : ℝ)..P.b, rEval P.c t • f t).sum := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    simp_rw [pwFun_cons, add_smul]
    rw [integral_add (integrable_toFun_smul P (hps P (by simp)) (hf P (by simp)))
      (integrable_pwFun_smul ps (fun Q hQ ↦ hps Q (by simp [hQ])) (fun Q hQ ↦ hf Q (by simp [hQ]))),
      integral_toFun_smul P (hps P (by simp)), ih (fun Q hQ ↦ hps Q (by simp [hQ]))
        (fun Q hQ ↦ hf Q (by simp [hQ]))]
    simp

/-- Repeated integration by parts for a piecewise polynomial of degree `≤ K`:
`∫ u φ_{K+1} = - Σ_{endpoints e} Σ_{j ≤ K} (-1)^j w_e^j φ_{K-j}(x_e)`, where `w_e^j = epW e j`. -/
theorem integral_pwFun_smul_eq (K : ℕ) (ps : List Piece)
    (hps : ∀ P ∈ ps, P.a < P.b ∧ P.c.length ≤ K + 1) (φ : ℕ → ℝ → E) (S : Set ℝ)
    (hS : S.Countable) (hcont : ∀ m ≤ K, Continuous (φ m))
    (hder : ∀ m ≤ K, ∀ x ∉ S, HasDerivAt (φ m) (φ (m + 1) x) x)
    (hint : ∀ α β : ℝ, IntervalIntegrable (φ (K + 1)) volume α β) :
    ∫ x, pwFun ps x • φ (K + 1) x = -((endpoints ps).map fun e ↦
      ∑ j ∈ Finset.range (K + 1), ((-1 : ℝ) ^ j * (epW e j : ℝ)) • φ (K - j) (e.1 : ℝ)).sum := by
  rw [integral_pwFun_smul ps (fun P hP ↦ (hps P hP).1.le) (fun P _ ↦ hint _ _)]
  induction ps with
  | nil => simp [endpoints]
  | cons P ps ih =>
    rw [List.map_cons, List.sum_cons, ih (fun Q hQ ↦ hps Q (by simp [hQ])), endpoints_cons]
    have hP := hps P (by simp)
    rw [integral_rEval_smul_eq K P.c hP.2 (by exact_mod_cast hP.1.le) φ S hS hcont hder (hint _ _)]
    simp only [List.map_cons, List.sum_cons]
    have key : ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j • (rEval (qDerivN j P.c) P.b •
        φ (K - j) P.b - rEval (qDerivN j P.c) P.a • φ (K - j) P.a) =
        -(∑ j ∈ Finset.range (K + 1), ((-1 : ℝ) ^ j * (epW (P.a, 1, P.c) j : ℝ)) •
          φ (K - j) ((P.a, (1 : ℚ), P.c).1 : ℝ)) -
        ∑ j ∈ Finset.range (K + 1), ((-1 : ℝ) ^ j * (epW (P.b, -1, P.c) j : ℝ)) •
          φ (K - j) ((P.b, (-1 : ℚ), P.c).1 : ℝ) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [epW, cast_qEval, Rat.cast_neg, one_mul, neg_one_mul,
        mul_neg, neg_smul, smul_sub, smul_smul]
      abel
    rw [key]
    abel

/-! ## Moments -/

/-- A list sum over `List.range` is a `Finset` sum over `Finset.range`. -/
theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- `rEval c t = Σ_i c_i tⁱ`. -/
theorem rEval_eq_sum (c : List ℚ) (t : ℝ) :
    rEval c t = ∑ i ∈ Finset.range c.length, (c.getD i 0 : ℝ) * t ^ i := by
  induction c with
  | nil => simp
  | cons c cs ih =>
    rw [rEval_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- The moments of a piecewise polynomial: `∫ u(t) tᵏ dt = momentQ ps k`. -/
theorem integral_pwFun_mul_pow (ps : List Piece) (hps : ∀ P ∈ ps, P.a ≤ P.b) (k : ℕ) :
    ∫ t, pwFun ps t * t ^ k = (momentQ ps k : ℝ) := by
  have h := integral_pwFun_smul ps hps (f := fun t : ℝ ↦ t ^ k)
    (fun P _ ↦ (continuous_pow k).intervalIntegrable _ _)
  simp only [smul_eq_mul] at h
  rw [h, momentQ, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun P _ ↦ ?_
  simp only [Function.comp_apply, Rat.cast_list_sum, List.map_map]
  simp_rw [rEval_eq_sum, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun i (t : ℝ) ↦ (P.c.getD i 0 : ℝ) * t ^ i * t ^ k)
    (fun i _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ (P.c.getD i 0 : ℝ) * t ^ i * t ^ k)
      |>.intervalIntegrable _ _), list_sum_map_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, mul_assoc, ← pow_add, intervalIntegral.integral_const_mul,
    integral_pow]
  push_cast
  ring

end HomSob
end RiemannMasullo
