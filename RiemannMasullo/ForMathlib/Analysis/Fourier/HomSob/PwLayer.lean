module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.ClosedForm

/-!
# Piecewise polynomials with rational data: smoothness, values, derivatives, integrals

A computable layer on top of `HomSob.Defs` for piecewise polynomials `pwFun ps`.

* `smoothB ps k`: a `Bool` check (nondegenerate pieces, and every jump of order `≤ k` vanishes at
  every endpoint); `contDiff_pwFun`: `smoothB ps k = true → ContDiff ℝ k (pwFun ps)`.
* `derivPieces ps`: the pieces of the derivative. `hasDerivAt_pwFun_of_not_mem`: off the
  endpoints `pwFun (derivPieces ps)` is the derivative of `pwFun ps`;
  `hasDerivAt_pwFun`: everywhere when `smoothB ps 1 = true`.
* `valQ ps j x`: a rational value; `iteratedDeriv_pwFun`: the `j`-th derivative at a rational
  point is `valQ ps j x` when `smoothB ps k = true` and `j ≤ k`.
* `innerQ ps qs`: the exact integral `∫ pwFun ps * pwFun qs` (`integral_pwFun_mul_pwFun`).
* `prim ps`, `prim2 ps = prim (prim ps)`: primitives as piece lists (`pwFun_prim`,
  `contDiff_pwFun_prim2`, `hasDerivAt_deriv_pwFun_prim2`).
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter
open scoped Topology

namespace RiemannMasullo
namespace HomSob

/-! ## Definitions -/

/-- The pieces of the derivative: the same intervals with `qDeriv` coefficients. -/
def derivPieces (ps : List Piece) : List Piece := ps.map fun P ↦ ⟨P.a, P.b, qDeriv P.c⟩

/-- The pieces of the `j`-th derivative. -/
def derivPiecesN : ℕ → List Piece → List Piece
  | 0, ps => ps
  | j + 1, ps => derivPiecesN j (derivPieces ps)

/-- The smoothness check: every piece is nondegenerate, and every jump of order `≤ k` vanishes at
every endpoint (at the outer endpoints this compares the values with `0`). -/
def smoothB (ps : List Piece) (k : ℕ) : Bool :=
  ps.all (fun P ↦ decide (P.a < P.b)) &&
    (endpoints ps).all fun e ↦ (List.range (k + 1)).all fun j ↦ decide (jumpAt ps e.1 j = 0)

/-- The value of the `j`-th derivative of `pwFun ps` at a rational point (the right limit). -/
def valQ (ps : List Piece) (j : ℕ) (x : ℚ) : ℚ :=
  (ps.map fun P ↦ if P.a ≤ x ∧ x < P.b then qEval (qDerivN j P.c) x else 0).sum

/-- The left-continuous version of a piece: `rEval P.c` on `(a, b]`. -/
def Piece.toFunL (P : Piece) (t : ℝ) : ℝ :=
  if (P.a : ℝ) < t ∧ t ≤ (P.b : ℝ) then rEval P.c t else 0

/-- The left-continuous version of `pwFun`. -/
def pwFunL (ps : List Piece) (t : ℝ) : ℝ := (ps.map fun P ↦ P.toFunL t).sum

/-! ## One-sided derivatives of a piece -/

/-- The derivative piece. -/
def Piece.deriv (P : Piece) : Piece := ⟨P.a, P.b, qDeriv P.c⟩

/-- `derivPieces` maps `Piece.deriv`. -/
theorem derivPieces_eq (ps : List Piece) : derivPieces ps = ps.map Piece.deriv := rfl

/-- The right derivative of a piece at any point. -/
theorem hasDerivWithinAt_toFun_Ici (P : Piece) (x : ℝ) :
    HasDerivWithinAt P.toFun (P.deriv.toFun x) (Ici x) x := by
  rcases lt_or_ge x (P.a : ℝ) with h | h
  · have hev : P.toFun =ᶠ[𝓝[Ici x] x] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with t ht
      simp only [Piece.toFun, ite_eq_right_iff, and_imp]
      intro h1; exact absurd h1 (not_le.mpr ht)
    have h0 : P.deriv.toFun x = 0 := by simp [Piece.toFun, Piece.deriv, not_le.mpr h]
    rw [h0]
    exact (hasDerivWithinAt_const x _ (0 : ℝ)).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (by simp))
  · rcases lt_or_ge x (P.b : ℝ) with h' | h'
    · have hev : P.toFun =ᶠ[𝓝[Ici x] x] rEval P.c := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h')] with t ht1 ht2
        simp only [Piece.toFun, ite_eq_left_iff]
        intro hn; exact absurd ⟨h.trans ht1, ht2⟩ hn
      have hv : P.deriv.toFun x = rEval (qDeriv P.c) x := by
        simp [Piece.toFun, Piece.deriv, h, h']
      rw [hv]
      exact (hasDerivAt_rEval P.c x).hasDerivWithinAt.congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin (by simp))
    · have hev : P.toFun =ᶠ[𝓝[Ici x] x] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Piece.toFun, ite_eq_right_iff, and_imp]
        intro _ h2; exact absurd (h'.trans ht) (not_le.mpr h2)
      have h0 : P.deriv.toFun x = 0 := by simp [Piece.toFun, Piece.deriv, not_lt.mpr h']
      rw [h0]
      exact (hasDerivWithinAt_const x _ (0 : ℝ)).congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin (by simp))

/-- The left derivative of the left-continuous version of a piece at any point. -/
theorem hasDerivWithinAt_toFunL_Iic (P : Piece) (x : ℝ) :
    HasDerivWithinAt P.toFunL (P.deriv.toFunL x) (Iic x) x := by
  rcases le_or_gt x (P.a : ℝ) with h | h
  · have hev : P.toFunL =ᶠ[𝓝[Iic x] x] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Piece.toFunL, ite_eq_right_iff, and_imp]
      intro h1; exact absurd (ht.trans h) (not_le.mpr h1)
    have h0 : P.deriv.toFunL x = 0 := by simp [Piece.toFunL, Piece.deriv, not_lt.mpr h]
    rw [h0]
    exact (hasDerivWithinAt_const x _ (0 : ℝ)).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin (by simp))
  · rcases le_or_gt x (P.b : ℝ) with h' | h'
    · have hev : P.toFunL =ᶠ[𝓝[Iic x] x] rEval P.c := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h)] with t ht1 ht2
        simp only [Piece.toFunL, ite_eq_left_iff]
        intro hn; exact absurd ⟨ht2, (mem_Iic.mp ht1).trans h'⟩ hn
      have hv : P.deriv.toFunL x = rEval (qDeriv P.c) x := by
        simp [Piece.toFunL, Piece.deriv, h, h']
      rw [hv]
      exact (hasDerivAt_rEval P.c x).hasDerivWithinAt.congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin (by simp))
    · have hev : P.toFunL =ᶠ[𝓝[Iic x] x] fun _ ↦ 0 := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h')] with t ht
        simp only [Piece.toFunL, ite_eq_right_iff, and_imp]
        intro _ h2; exact absurd ht (not_lt.mpr h2)
      have h0 : P.deriv.toFunL x = 0 := by simp [Piece.toFunL, Piece.deriv, not_le.mpr h']
      rw [h0]
      exact (hasDerivWithinAt_const x _ (0 : ℝ)).congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin (by simp))

/-- Eventually on the left of `x`, a point differs from a given `c`. -/
theorem eventually_ne_nhdsLT (x c : ℝ) : ∀ᶠ t in 𝓝[<] x, t ≠ c := by
  rcases lt_or_ge c x with h | h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with t ht using ne_of_gt ht
  · filter_upwards [self_mem_nhdsWithin] with t ht using ne_of_lt (lt_of_lt_of_le ht h)

/-- On the left of `x`, a piece agrees with its left-continuous version. -/
theorem toFun_eventuallyEq_toFunL (P : Piece) (x : ℝ) : P.toFun =ᶠ[𝓝[<] x] P.toFunL := by
  filter_upwards [eventually_ne_nhdsLT x P.a, eventually_ne_nhdsLT x P.b] with t ha hb
  simp only [Piece.toFun, Piece.toFunL]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm ha), h2.le⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.le, lt_of_le_of_ne h2 hb⟩

/-! ## Sums of pieces -/

variable {ps : List Piece}

/-- `pwFunL` of a cons is a sum. -/
theorem pwFunL_cons (P : Piece) (ps : List Piece) (t : ℝ) :
    pwFunL (P :: ps) t = P.toFunL t + pwFunL ps t := by simp [pwFunL]

/-- On the left of `x`, `pwFun` agrees with its left-continuous version. -/
theorem pwFun_eventuallyEq_pwFunL (ps : List Piece) (x : ℝ) : pwFun ps =ᶠ[𝓝[<] x] pwFunL ps := by
  induction ps with
  | nil => exact Eventually.of_forall fun t ↦ by simp [pwFun, pwFunL]
  | cons P ps ih =>
    filter_upwards [toFun_eventuallyEq_toFunL P x, ih] with t h1 h2
    rw [pwFun_cons, pwFunL_cons, h1, h2]

/-- The right derivative of `pwFun ps` is `pwFun (derivPieces ps)`, at every point. -/
theorem hasDerivWithinAt_pwFun_Ici (ps : List Piece) (x : ℝ) :
    HasDerivWithinAt (pwFun ps) (pwFun (derivPieces ps) x) (Ici x) x := by
  induction ps with
  | nil =>
    have : pwFun [] = fun _ ↦ 0 := funext pwFun_nil
    rw [this]; simpa [derivPieces] using hasDerivWithinAt_const x (Ici x) (0 : ℝ)
  | cons P ps ih =>
    have hf : pwFun (P :: ps) = fun t ↦ P.toFun t + pwFun ps t := funext (pwFun_cons P ps)
    rw [hf, derivPieces_eq, List.map_cons, pwFun_cons, ← derivPieces_eq]
    exact (hasDerivWithinAt_toFun_Ici P x).add ih

/-- The left derivative of `pwFunL ps` is `pwFunL (derivPieces ps)`, at every point. -/
theorem hasDerivWithinAt_pwFunL_Iic (ps : List Piece) (x : ℝ) :
    HasDerivWithinAt (pwFunL ps) (pwFunL (derivPieces ps) x) (Iic x) x := by
  induction ps with
  | nil =>
    have : pwFunL [] = fun _ ↦ 0 := funext fun t ↦ by simp [pwFunL]
    rw [this]; simpa [derivPieces, pwFunL] using hasDerivWithinAt_const x (Iic x) (0 : ℝ)
  | cons P ps ih =>
    have hf : pwFunL (P :: ps) = fun t ↦ P.toFunL t + pwFunL ps t := funext (pwFunL_cons P ps)
    rw [hf, derivPieces_eq, List.map_cons, pwFunL_cons, ← derivPieces_eq]
    exact (hasDerivWithinAt_toFunL_Iic P x).add ih

/-- If the left-continuous versions of `u` and `u'` agree with `u` and `u'` at `x`, then
`u' = pwFun (derivPieces ps)` is the derivative of `u = pwFun ps` at `x`. -/
theorem hasDerivAt_pwFun_of_eq (x : ℝ) (h0 : pwFunL ps x = pwFun ps x)
    (h1 : pwFunL (derivPieces ps) x = pwFun (derivPieces ps) x) :
    HasDerivAt (pwFun ps) (pwFun (derivPieces ps) x) x := by
  have hL : HasDerivWithinAt (pwFun ps) (pwFun (derivPieces ps) x) (Iic x) x := by
    rw [← hasDerivWithinAt_Iio_iff_Iic, ← h1]
    exact ((hasDerivWithinAt_pwFunL_Iic ps x).mono Iio_subset_Iic_self).congr_of_eventuallyEq
      (pwFun_eventuallyEq_pwFunL ps x) h0.symm
  have h := hL.union (hasDerivWithinAt_pwFun_Ici ps x)
  rw [Iic_union_Ici] at h
  exact h.hasDerivAt univ_mem

/-! ## Jumps -/

/-- The difference of the right- and left-continuous versions at `x` is the sum of the signed
endpoint values at `x`. -/
theorem pwFun_sub_pwFunL (hps : ∀ P ∈ ps, P.a < P.b) (x : ℝ) :
    pwFun ps x - pwFunL ps x = ((endpoints ps).map fun e ↦
      if (e.1 : ℝ) = x then (e.2.1 : ℝ) * rEval e.2.2 x else 0).sum := by
  induction ps with
  | nil => simp [pwFun, pwFunL, endpoints]
  | cons P ps ih =>
    rw [pwFun_cons, pwFunL_cons, endpoints_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, ← ih fun Q hQ ↦ hps Q (by simp [hQ])]
    have hab' : P.a < P.b := hps P (by simp)
    have hab : (P.a : ℝ) < P.b := by exact_mod_cast hab'
    have key : P.toFun x - P.toFunL x = (if (P.a : ℝ) = x then rEval P.c x else 0) -
        (if (P.b : ℝ) = x then rEval P.c x else 0) := by
      simp only [Piece.toFun, Piece.toFunL]
      rcases lt_trichotomy x P.a with h | h | h
      · simp [not_le.mpr h, not_lt.mpr h.le, h.ne', (h.trans hab).ne']
      · subst h; simp [hab, hab'.ne']
      · rcases lt_trichotomy x P.b with h' | h' | h'
        · simp [h.le, h', h, h'.le, h.ne, h'.ne']
        · subst h'; simp [hab.le, hab, hab'.ne]
        · simp [not_lt.mpr h'.le, not_le.mpr h', h.ne, h'.ne]
    simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul]
    split_ifs at key ⊢ <;> linarith

/-- The endpoints of the derivative pieces. -/
theorem endpoints_derivPieces (ps : List Piece) :
    endpoints (derivPieces ps) = (endpoints ps).map fun e ↦ (e.1, e.2.1, qDeriv e.2.2) := by
  induction ps with
  | nil => rfl
  | cons P ps ih =>
    rw [derivPieces_eq, List.map_cons, endpoints_cons, ← derivPieces_eq, ih, endpoints_cons]
    rfl

/-- The jumps of the derivative pieces are the jumps of the next order. -/
theorem jumpAt_derivPieces (ps : List Piece) (x : ℚ) (j : ℕ) :
    jumpAt (derivPieces ps) x j = jumpAt ps x (j + 1) := by
  unfold jumpAt
  rw [endpoints_derivPieces, List.map_map]
  rfl

/-- If the value jump vanishes at every endpoint located at `x`, then the left- and
right-continuous versions agree at `x`. -/
theorem pwFunL_eq_pwFun (hps : ∀ P ∈ ps, P.a < P.b) (x : ℝ)
    (hj : ∀ e ∈ endpoints ps, (e.1 : ℝ) = x → jumpAt ps e.1 0 = 0) :
    pwFunL ps x = pwFun ps x := by
  have h := pwFun_sub_pwFunL hps x
  suffices hs : ((endpoints ps).map fun e ↦
      if (e.1 : ℝ) = x then (e.2.1 : ℝ) * rEval e.2.2 x else 0).sum = 0 by linarith
  by_cases hex : ∃ e ∈ endpoints ps, (e.1 : ℝ) = x
  · obtain ⟨e₀, he₀, hx⟩ := hex
    have hJ := hj e₀ he₀ hx
    have hc : ((jumpAt ps e₀.1 0 : ℚ) : ℝ) = ((endpoints ps).map fun e ↦
        if (e.1 : ℝ) = x then (e.2.1 : ℝ) * rEval e.2.2 x else 0).sum := by
      unfold jumpAt
      rw [Rat.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun e _ ↦ ?_
      simp only [Function.comp_apply, ← hx, Rat.cast_inj]
      split_ifs with h1 <;> simp [cast_qEval, qDerivN]
    rw [← hc, hJ, Rat.cast_zero]
  · simp only [not_exists, not_and] at hex
    refine List.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    rw [ite_eq_right (hex e he)]

/-! ## Smoothness -/

/-- The content of `smoothB ps k = true`. -/
theorem smoothB_spec {k : ℕ} (h : smoothB ps k = true) :
    (∀ P ∈ ps, P.a < P.b) ∧ ∀ e ∈ endpoints ps, ∀ j ≤ k, jumpAt ps e.1 j = 0 := by
  simp only [smoothB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
    at h
  exact ⟨h.1, fun e he j hj ↦ h.2 e he j (by omega)⟩

/-- Converse of `smoothB_spec`. -/
theorem smoothB_of_spec {k : ℕ} (h1 : ∀ P ∈ ps, P.a < P.b)
    (h2 : ∀ e ∈ endpoints ps, ∀ j ≤ k, jumpAt ps e.1 j = 0) : smoothB ps k = true := by
  simp only [smoothB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  exact ⟨h1, fun e he j hj ↦ h2 e he j (by omega)⟩

/-- The derivative pieces of a `C^{k+1}` list are `C^k`. -/
theorem smoothB_derivPieces {k : ℕ} (h : smoothB ps (k + 1) = true) :
    smoothB (derivPieces ps) k = true := by
  obtain ⟨h1, h2⟩ := smoothB_spec h
  refine smoothB_of_spec (fun P hP ↦ ?_) fun e he j hj ↦ ?_
  · rw [derivPieces_eq] at hP
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
    exact h1 Q hQ
  · rw [endpoints_derivPieces] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [jumpAt_derivPieces]
    exact h2 e' he' (j + 1) (by omega)

/-- `smoothB` is antitone in the order. -/
theorem smoothB_mono {k l : ℕ} (hkl : l ≤ k) (h : smoothB ps k = true) : smoothB ps l = true := by
  obtain ⟨h1, h2⟩ := smoothB_spec h
  exact smoothB_of_spec h1 fun e he j hj ↦ h2 e he j (hj.trans hkl)

/-- **Derivative everywhere.** If `smoothB ps 1 = true`, then
`HasDerivAt (pwFun ps) (pwFun (derivPieces ps) x) x` for every `x`. -/
theorem hasDerivAt_pwFun (h : smoothB ps 1 = true) (x : ℝ) :
    HasDerivAt (pwFun ps) (pwFun (derivPieces ps) x) x := by
  obtain ⟨h1, h2⟩ := smoothB_spec h
  obtain ⟨h1', h2'⟩ := smoothB_spec (smoothB_derivPieces (k := 0) h)
  exact hasDerivAt_pwFun_of_eq x (pwFunL_eq_pwFun h1 x fun e he _ ↦ h2 e he 0 (by omega))
    (pwFunL_eq_pwFun h1' x fun e he _ ↦ h2' e he 0 le_rfl)

/-- **Derivative off the endpoints.** For nondegenerate pieces and `x` not an endpoint,
`HasDerivAt (pwFun ps) (pwFun (derivPieces ps) x) x`. -/
theorem hasDerivAt_pwFun_of_not_mem (hps : ∀ P ∈ ps, P.a < P.b) {x : ℝ}
    (hx : ∀ e ∈ endpoints ps, (e.1 : ℝ) ≠ x) :
    HasDerivAt (pwFun ps) (pwFun (derivPieces ps) x) x := by
  have hps' : ∀ P ∈ derivPieces ps, P.a < P.b := by
    intro P hP
    rw [derivPieces_eq] at hP
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
    exact hps Q hQ
  refine hasDerivAt_pwFun_of_eq x (pwFunL_eq_pwFun hps x fun e he h ↦ absurd h (hx e he))
    (pwFunL_eq_pwFun hps' x fun e he h ↦ ?_)
  rw [endpoints_derivPieces] at he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact absurd h (hx e' he')

/-- The endpoints form a finite, hence countable, set. -/
theorem countable_endpoints (ps : List Piece) :
    {x : ℝ | ∃ e ∈ endpoints ps, (e.1 : ℝ) = x}.Countable := by
  have : {x : ℝ | ∃ e ∈ endpoints ps, (e.1 : ℝ) = x} =
      ((endpoints ps).map fun e ↦ (e.1 : ℝ)).toFinset := by
    ext x; simp
  rw [this]
  exact Finset.countable_toSet _

/-- **Derivative off a countable set**, in the form used by `angularInvFourier_deriv`-type
lemmas: for nondegenerate pieces, `pwFun (derivPieces ps)` is the derivative of `pwFun ps`
off the finite set of endpoints. -/
theorem hasDerivAt_pwFun_off_countable (hps : ∀ P ∈ ps, P.a < P.b) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ x ∉ S, HasDerivAt (pwFun ps) (pwFun (derivPieces ps) x) x :=
  ⟨_, countable_endpoints ps, fun _ hx ↦ hasDerivAt_pwFun_of_not_mem hps fun e he h ↦
    hx ⟨e, he, h⟩⟩

/-- Continuity when the value jumps vanish (`smoothB ps 0 = true`). -/
theorem continuous_pwFun (h : smoothB ps 0 = true) : Continuous (pwFun ps) := by
  obtain ⟨h1, h2⟩ := smoothB_spec h
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have hL := ((hasDerivWithinAt_pwFunL_Iic ps x).continuousWithinAt).mono Iio_subset_Iic_self
    exact hL.congr_of_eventuallyEq (pwFun_eventuallyEq_pwFunL ps x)
      (pwFunL_eq_pwFun h1 x fun e he _ ↦ h2 e he 0 le_rfl).symm
  · exact ((hasDerivWithinAt_pwFun_Ici ps x).continuousWithinAt).mono Ioi_subset_Ici_self

/-- **Smoothness.** If `smoothB ps k = true`, then `pwFun ps` is `C^k`. -/
theorem contDiff_pwFun : ∀ (k : ℕ) (ps : List Piece), smoothB ps k = true →
    ContDiff ℝ k (pwFun ps)
  | 0, ps, h => contDiff_zero.mpr (continuous_pwFun h)
  | k + 1, ps, h => by
    have hd : deriv (pwFun ps) = pwFun (derivPieces ps) :=
      funext fun x ↦ (hasDerivAt_pwFun (smoothB_mono (by omega) h) x).deriv
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_pwFun (smoothB_mono (by omega) h) x).differentiableAt,
      by simp, ?_⟩
    rw [hd]
    exact contDiff_pwFun k (derivPieces ps) (smoothB_derivPieces h)

/-! ## Forms used downstream: knots, complex versions, support, integrability -/

/-- The knots (endpoint positions) of a piece list, as real numbers. -/
def knots (ps : List Piece) : List ℝ := (endpoints ps).map fun e ↦ (e.1 : ℝ)

/-- The ends of a piece are knots. -/
theorem mem_knots_of_mem {P : Piece} (hP : P ∈ ps) :
    (P.a : ℝ) ∈ knots ps ∧ (P.b : ℝ) ∈ knots ps := by
  constructor
  · exact List.mem_map.mpr ⟨(P.a, 1, P.c), List.mem_flatMap.mpr ⟨P, hP, by simp⟩, rfl⟩
  · exact List.mem_map.mpr ⟨(P.b, -1, P.c), List.mem_flatMap.mpr ⟨P, hP, by simp⟩, rfl⟩

/-- Off its endpoints a piece agrees with its left-continuous version. -/
theorem toFunL_eq_toFun_of_ne (P : Piece) {t : ℝ} (ha : (P.a : ℝ) ≠ t) (hb : (P.b : ℝ) ≠ t) :
    P.toFunL t = P.toFun t := by
  simp only [Piece.toFun, Piece.toFunL]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.le, lt_of_le_of_ne h2 (Ne.symm hb)⟩
  · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h1 ha, h2.le⟩

/-- Off the knots, `pwFunL` and `pwFun` agree. -/
theorem pwFunL_eq_pwFun_of_not_mem {t : ℝ} (ht : t ∉ knots ps) : pwFunL ps t = pwFun ps t := by
  unfold pwFunL pwFun
  congr 1
  refine List.map_congr_left fun P hP ↦ ?_
  have h := mem_knots_of_mem hP
  exact toFunL_eq_toFun_of_ne P (fun h' ↦ ht (h' ▸ h.1)) (fun h' ↦ ht (h' ▸ h.2))

/-- The derivative pieces have the same knots. -/
theorem knots_derivPieces (ps : List Piece) : knots (derivPieces ps) = knots ps := by
  rw [knots, endpoints_derivPieces, List.map_map]; rfl

/-- **(3b)** Off the knots, `pwFun (derivPieces ps)` is the derivative of `pwFun ps`
(no hypothesis on the pieces). -/
theorem hasDerivAt_pwFun_of_not_mem_knots {t : ℝ} (ht : t ∉ (knots ps).toFinset) :
    HasDerivAt (pwFun ps) (pwFun (derivPieces ps) t) t := by
  have ht' : t ∉ knots ps := by simpa using ht
  refine hasDerivAt_pwFun_of_eq t (pwFunL_eq_pwFun_of_not_mem ht') ?_
  exact pwFunL_eq_pwFun_of_not_mem (by rw [knots_derivPieces]; exact ht')

/-- **(3b)**, complex form. -/
theorem hasDerivAt_pwFunC_of_not_mem_knots {t : ℝ} (ht : t ∉ (knots ps).toFinset) :
    HasDerivAt (pwFunC ps) (pwFunC (derivPieces ps) t) t :=
  (hasDerivAt_pwFun_of_not_mem_knots ht).ofReal_comp

/-- Complex form of `hasDerivAt_pwFun`. -/
theorem hasDerivAt_pwFunC (h : smoothB ps 1 = true) (t : ℝ) :
    HasDerivAt (pwFunC ps) (pwFunC (derivPieces ps) t) t :=
  (hasDerivAt_pwFun h t).ofReal_comp

/-- **(3a)**, complex form. -/
theorem continuous_pwFunC (h : smoothB ps 0 = true) : Continuous (pwFunC ps) :=
  Complex.continuous_ofReal.comp (continuous_pwFun h)

/-- **(3c)** A piece list inside `[A, B]` vanishes outside `[A, B]`. -/
theorem pwFun_eq_zero_of_not_mem_Icc {A B : ℚ} (h : ∀ P ∈ ps, A ≤ P.a ∧ P.b ≤ B) {t : ℝ}
    (ht : t ∉ Icc (A : ℝ) B) : pwFun ps t = 0 := by
  unfold pwFun
  refine List.sum_eq_zero fun y hy ↦ ?_
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hy
  have hA : (A : ℝ) ≤ P.a := by exact_mod_cast (h P hP).1
  have hB : (P.b : ℝ) ≤ B := by exact_mod_cast (h P hP).2
  simp only [Piece.toFun, ite_eq_right_iff, and_imp]
  intro h1 h2
  exact absurd ⟨hA.trans h1, (h2.trans_le hB).le⟩ ht

/-- **(3c)** With continuity (`smoothB ps 0`), the list also vanishes at `A` and `B`. -/
theorem pwFun_eq_zero_of_not_mem_Ioo {A B : ℚ} (h : ∀ P ∈ ps, A ≤ P.a ∧ P.b ≤ B)
    (hs : smoothB ps 0 = true) {t : ℝ} (ht : t ∉ Ioo (A : ℝ) B) : pwFun ps t = 0 := by
  by_cases hI : t ∈ Icc (A : ℝ) B
  · have hAB : t = A ∨ t = B := by
      rcases eq_or_lt_of_le hI.1 with h1 | h1
      · exact Or.inl h1.symm
      rcases eq_or_lt_of_le hI.2 with h2 | h2
      · exact Or.inr h2
      exact absurd ⟨h1, h2⟩ ht
    rcases hAB with rfl | rfl
    · -- at `A`, by continuity from the left
      have hc := (continuous_pwFun hs).continuousWithinAt (s := Iio (A : ℝ)) (x := A)
      have h0 : ∀ᶠ t in 𝓝[<] (A : ℝ), pwFun ps t = 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht'
        exact pwFun_eq_zero_of_not_mem_Icc h fun hm ↦ absurd hm.1 (not_le.mpr ht')
      exact tendsto_nhds_unique hc.tendsto (tendsto_const_nhds.congr' (h0.mono fun _ h ↦ h.symm))
    · unfold pwFun
      refine List.sum_eq_zero fun y hy ↦ ?_
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hy
      have hB : (P.b : ℝ) ≤ B := by exact_mod_cast (h P hP).2
      simp only [Piece.toFun, ite_eq_right_iff, and_imp]
      intro _ h2
      exact absurd (h2.trans_le hB) (lt_irrefl _)
  · exact pwFun_eq_zero_of_not_mem_Icc h hI

/-- **(3c)**, complex form. -/
theorem pwFunC_eq_zero_of_not_mem_Icc {A B : ℚ} (h : ∀ P ∈ ps, A ≤ P.a ∧ P.b ≤ B) {t : ℝ}
    (ht : t ∉ Icc (A : ℝ) B) : pwFunC ps t = 0 := by
  simp [pwFunC, pwFun_eq_zero_of_not_mem_Icc h ht]

/-- **(3c)**, complex form. -/
theorem pwFunC_eq_zero_of_not_mem_Ioo {A B : ℚ} (h : ∀ P ∈ ps, A ≤ P.a ∧ P.b ≤ B)
    (hs : smoothB ps 0 = true) {t : ℝ} (ht : t ∉ Ioo (A : ℝ) B) : pwFunC ps t = 0 := by
  simp [pwFunC, pwFun_eq_zero_of_not_mem_Ioo h hs ht]

/-- `pwFun ps` is integrable. -/
theorem integrable_pwFun (ps : List Piece) : Integrable (pwFun ps) := by
  obtain ⟨B, R, _, hB, hR⟩ := exists_bound_support_pwFun ps
  exact integrable_of_bound_support (measurable_pwFun ps) hB hR

/-- `pwFunC ps` is integrable. -/
theorem integrable_pwFunC (ps : List Piece) : Integrable (pwFunC ps) :=
  (integrable_pwFun ps).ofReal

/-- `pwFunC ps` is square integrable. -/
theorem memLp_two_pwFunC (ps : List Piece) : MemLp (pwFunC ps) 2 := by
  obtain ⟨B, R, _, hB, hR⟩ := exists_bound_support_pwFun ps
  have hm : Measurable (pwFunC ps) := Complex.measurable_ofReal.comp (measurable_pwFun ps)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ((integrable_pwFun ps).norm.const_mul B).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), pwFunC, Complex.norm_real, Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)

/-! ## Values and iterated derivatives -/

/-- `derivPiecesN (j+1) = derivPieces ∘ derivPiecesN j`. -/
theorem derivPiecesN_succ' (j : ℕ) (ps : List Piece) :
    derivPiecesN (j + 1) ps = derivPieces (derivPiecesN j ps) := by
  induction j generalizing ps with
  | zero => rfl
  | succ j ih => exact ih (derivPieces ps)

/-- The pieces of the `j`-th derivative, explicitly. -/
theorem derivPiecesN_eq (j : ℕ) (ps : List Piece) :
    derivPiecesN j ps = ps.map fun P ↦ ⟨P.a, P.b, qDerivN j P.c⟩ := by
  induction j with
  | zero => exact (List.map_id ps).symm
  | succ j ih =>
    rw [derivPiecesN_succ', ih, derivPieces_eq, List.map_map]
    refine List.map_congr_left fun P _ ↦ ?_
    simp [Piece.deriv, qDerivN_succ']

/-- The `j`-th derivative pieces of a `C^k` list are `C^{k-j}`. -/
theorem smoothB_derivPiecesN {k : ℕ} (j : ℕ) (hj : j ≤ k) (h : smoothB ps k = true) :
    smoothB (derivPiecesN j ps) (k - j) = true := by
  induction j with
  | zero => simpa [derivPiecesN] using h
  | succ j ih =>
    have h' := ih (by omega)
    rw [show k - j = k - (j + 1) + 1 by omega] at h'
    rw [derivPiecesN_succ']
    exact smoothB_derivPieces h'

/-- The value at a rational point: `pwFun (derivPiecesN j ps) q = valQ ps j q`. -/
theorem pwFun_derivPiecesN_eq_valQ (j : ℕ) (q : ℚ) :
    pwFun (derivPiecesN j ps) q = (valQ ps j q : ℝ) := by
  rw [derivPiecesN_eq, valQ, Rat.cast_list_sum, pwFun, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun P _ ↦ ?_
  simp only [Function.comp_apply, Piece.toFun, Rat.cast_le, Rat.cast_lt]
  split_ifs <;> simp [cast_qEval]

/-- **(2)** `pwFun ps q = valQ ps 0 q`. -/
theorem pwFun_eq_valQ (q : ℚ) : pwFun ps q = (valQ ps 0 q : ℝ) :=
  pwFun_derivPiecesN_eq_valQ 0 q

/-- **(2)** The iterated derivatives: `iteratedDeriv j (pwFun ps) = pwFun (derivPiecesN j ps)`
when `smoothB ps k = true` and `j ≤ k`. -/
theorem iteratedDeriv_pwFun {k : ℕ} (h : smoothB ps k = true) {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (pwFun ps) = pwFun (derivPiecesN j ps) := by
  induction j with
  | zero => simp [derivPiecesN]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (by omega), derivPiecesN_succ']
    have hs := smoothB_mono (l := 1) (by omega) (smoothB_derivPiecesN j (by omega) h)
    exact funext fun x ↦ (hasDerivAt_pwFun hs x).deriv

/-- **(2)** `iteratedDeriv j (pwFun ps) q = valQ ps j q` for `j ≤ k`. -/
theorem iteratedDeriv_pwFun_eq_valQ {k : ℕ} (h : smoothB ps k = true) {j : ℕ} (hj : j ≤ k)
    (q : ℚ) : iteratedDeriv j (pwFun ps) q = (valQ ps j q : ℝ) := by
  rw [iteratedDeriv_pwFun h hj, pwFun_derivPiecesN_eq_valQ]

/-- **(2)** `deriv (pwFun ps) q = valQ ps 1 q` under `smoothB ps 1`. -/
theorem deriv_pwFun_eq_valQ (h : smoothB ps 1 = true) (q : ℚ) :
    deriv (pwFun ps) q = (valQ ps 1 q : ℝ) := by
  rw [← iteratedDeriv_one, iteratedDeriv_pwFun_eq_valQ h le_rfl]

/-! ## Exact integrals -/

/-- `∫_α^β P Q` for polynomials with rational coefficients, `0` if `β ≤ α`. -/
def polyInnerQ (c d : List ℚ) (α β : ℚ) : ℚ :=
  if α < β then
    ((List.range c.length).map fun i ↦ ((List.range d.length).map fun k ↦
      c.getD i 0 * d.getD k 0 * (β ^ (i + k + 1) - α ^ (i + k + 1)) / ((i + k + 1 : ℕ) : ℚ)).sum).sum
  else 0

/-- The exact integral `∫ pwFun ps * pwFun qs`. -/
def innerQ (ps qs : List Piece) : ℚ :=
  (ps.map fun P ↦ (qs.map fun Q ↦ polyInnerQ P.c Q.c (max P.a Q.a) (min P.b Q.b)).sum).sum

/-- The product of two pieces is an indicator on the intersection of their intervals. -/
theorem toFun_mul_toFun (P Q : Piece) (t : ℝ) :
    P.toFun t * Q.toFun t = (Ico ((max P.a Q.a : ℚ) : ℝ) ((min P.b Q.b : ℚ) : ℝ)).indicator
      (fun t ↦ rEval P.c t * rEval Q.c t) t := by
  rw [toFun_eq_indicator, toFun_eq_indicator]
  push_cast
  rw [← Ico_inter_Ico]
  simp only [indicator, mem_inter_iff]
  split_ifs <;> simp_all

/-- The product of two pieces is integrable. -/
theorem integrable_toFun_mul_toFun (P Q : Piece) : Integrable fun t ↦ P.toFun t * Q.toFun t := by
  simp_rw [toFun_mul_toFun]
  rw [integrable_indicator_iff measurableSet_Ico]
  exact ((continuous_rEval P.c).mul (continuous_rEval Q.c)).integrableOn_Icc.mono_set
    Ico_subset_Icc_self

/-- The integral of the product of two pieces is `polyInnerQ`. -/
theorem integral_toFun_mul_toFun (P Q : Piece) :
    ∫ t, P.toFun t * Q.toFun t =
      (polyInnerQ P.c Q.c (max P.a Q.a) (min P.b Q.b) : ℝ) := by
  simp_rw [toFun_mul_toFun]
  rw [integral_indicator measurableSet_Ico]
  set α := max P.a Q.a
  set β := min P.b Q.b
  unfold polyInnerQ
  split_ifs with h
  · have h' : (α : ℝ) ≤ β := by exact_mod_cast h.le
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h']
    simp_rw [rEval_eq_sum, Finset.sum_mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun i _ ↦ by
      exact (continuous_finsetSum _ fun k _ ↦ by fun_prop).intervalIntegrable _ _)]
    rw [Rat.cast_list_sum, List.map_map, list_sum_map_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ by
      exact (by fun_prop : Continuous fun t : ℝ ↦ (P.c.getD i 0 : ℝ) * t ^ i *
        ((Q.c.getD k 0 : ℝ) * t ^ k)).intervalIntegrable _ _)]
    simp only [Function.comp_apply]
    rw [cast_list_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : ∀ t : ℝ, (P.c.getD i 0 : ℝ) * t ^ i * ((Q.c.getD k 0 : ℝ) * t ^ k) =
        ((P.c.getD i 0 : ℝ) * (Q.c.getD k 0 : ℝ)) * t ^ (i + k) := fun t ↦ by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  · have : Ico (α : ℝ) β = ∅ := Ico_eq_empty (by exact_mod_cast h)
    simp [this]

/-- **(4)** The exact integral: `∫ pwFun ps * pwFun qs = innerQ ps qs`. -/
theorem integral_pwFun_mul_pwFun (ps qs : List Piece) :
    ∫ t, pwFun ps t * pwFun qs t = (innerQ ps qs : ℝ) := by
  have hexp : ∀ t, pwFun ps t * pwFun qs t =
      (ps.map fun P ↦ (qs.map fun Q ↦ P.toFun t * Q.toFun t).sum).sum := by
    intro t
    rw [pwFun, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun P _ ↦ ?_
    rw [pwFun, ← List.sum_map_mul_left]
  simp_rw [hexp]
  rw [integral_list_sum _ _ fun P _ ↦ integrable_list_sum _ _ fun Q _ ↦
    integrable_toFun_mul_toFun P Q]
  rw [innerQ, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun P _ ↦ ?_
  rw [integral_list_sum _ _ fun Q _ ↦ integrable_toFun_mul_toFun P Q]
  simp only [Function.comp_apply, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun Q _ ↦ ?_
  rw [integral_toFun_mul_toFun]
  rfl

/-! ## Primitives -/

/-- Coefficients of `Σ c_i t^{i+1} / (i + n)` (auxiliary for `polyInt`). -/
def polyIntAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | n, c :: cs => (c / n) :: polyIntAux (n + 1) cs

/-- Coefficients of the primitive vanishing at `0`. -/
def polyInt (c : List ℚ) : List ℚ := 0 :: polyIntAux 1 c

/-- Coefficients of the primitive vanishing at `a`. -/
def antiFrom (c : List ℚ) (a : ℚ) : List ℚ := (-qEval (polyInt c) a) :: polyIntAux 1 c

/-- The largest right end of the pieces (`0` for the empty list). -/
def maxB (ps : List Piece) : ℚ :=
  ps.foldr (fun P m ↦ max P.b m) (match ps with | [] => 0 | P :: _ => P.b)

/-- The primitive `t ↦ ∫_{-∞}^t u` as a piece list: on each piece `[a, b)` the primitive of its
polynomial vanishing at `a`, and on `[b, M)` (`M = maxB ps`) the constant `∫_a^b P`. It is the
primitive of `pwFun ps` on `(-∞, M)`, and it vanishes from `M` on, which is the primitive itself
when `∫ u = 0`. -/
def prim (ps : List Piece) : List Piece :=
  ps.flatMap fun P ↦ ⟨P.a, P.b, antiFrom P.c P.a⟩ ::
    if P.b < maxB ps then [⟨P.b, maxB ps, [qEval (polyInt P.c) P.b - qEval (polyInt P.c) P.a]⟩]
    else []

/-- The two-fold primitive `U₂ = prim (prim ps)`, as computable rational data. -/
def prim2 (ps : List Piece) : List Piece := prim (prim ps)

/-- Drop trailing zero coefficients. -/
def trimZ : List ℚ → List ℚ
  | [] => []
  | c :: cs => if c = 0 ∧ trimZ cs = [] then [] else c :: trimZ cs

/-- Normal form of a piece list: trailing zeros dropped and zero pieces removed. -/
def normPw (ps : List Piece) : List Piece :=
  (ps.map fun P ↦ (⟨P.a, P.b, trimZ P.c⟩ : Piece)).filter fun P ↦ !P.c.isEmpty

/-- The check that the second derivative pieces of `X` are `ps` up to normal form. -/
def secondDerivB (X ps : List Piece) : Bool :=
  decide (normPw (derivPieces (derivPieces X)) = normPw ps)

/-- Dropping trailing zeros does not change the polynomial. -/
theorem rEval_trimZ (c : List ℚ) (t : ℝ) : rEval (trimZ c) t = rEval c t := by
  induction c with
  | nil => rfl
  | cons c cs ih =>
    simp only [trimZ]
    split_ifs with h
    · rw [rEval_nil, rEval_cons, ← ih, h.2, h.1]; simp
    · rw [rEval_cons, rEval_cons, ih]

/-- The normal form has the same function. -/
theorem pwFun_normPw (ps : List Piece) : pwFun (normPw ps) = pwFun ps := by
  funext t
  induction ps with
  | nil => rfl
  | cons P ps ih =>
    simp only [normPw, List.map_cons, List.filter_cons] at ih ⊢
    rw [pwFun_cons]
    split_ifs with h
    · rw [pwFun_cons, ih]
      congr 1
      simp [Piece.toFun, rEval_trimZ]
    · rw [ih]
      have : trimZ P.c = [] := by simpa using h
      have h0 : P.toFun t = 0 := by
        simp only [Piece.toFun]
        rw [← rEval_trimZ, this]
        simp
      rw [h0, zero_add]

/-- **Two derivatives.** If `smoothB X 1 = true` and `secondDerivB X ps = true`, then
`pwFun (derivPieces X)` is the derivative of `pwFun X` everywhere, and `pwFun ps` is the
derivative of `pwFun (derivPieces X)` off the knots of `X`. -/
theorem hasDerivAt_twice_of_check {X ps : List Piece} (hX : smoothB X 1 = true)
    (hc : secondDerivB X ps = true) :
    (∀ t, HasDerivAt (pwFun X) (pwFun (derivPieces X) t) t) ∧
      ∀ t ∉ (knots X).toFinset, HasDerivAt (pwFun (derivPieces X)) (pwFun ps t) t := by
  refine ⟨hasDerivAt_pwFun hX, fun t ht ↦ ?_⟩
  have hc' : normPw (derivPieces (derivPieces X)) = normPw ps := of_decide_eq_true hc
  have h := hasDerivAt_pwFun_of_not_mem_knots (ps := derivPieces X)
    (by rw [knots_derivPieces]; exact ht)
  rwa [← pwFun_normPw (derivPieces (derivPieces X)), hc', pwFun_normPw] at h

/-- Under the check, the second derivative of `pwFun X` is `pwFun ps` off the knots. -/
theorem deriv_deriv_pwFun_of_check {X ps : List Piece} (hX : smoothB X 1 = true)
    (hc : secondDerivB X ps = true) {t : ℝ} (ht : t ∉ (knots X).toFinset) :
    deriv (deriv (pwFun X)) t = pwFun ps t := by
  obtain ⟨h1, h2⟩ := hasDerivAt_twice_of_check hX hc
  have hd : deriv (pwFun X) = pwFun (derivPieces X) := funext fun x ↦ (h1 x).deriv
  rw [hd, (h2 t ht).deriv]

/-- The check that every piece lies in `[A, B]`. -/
def insideB (ps : List Piece) (A B : ℚ) : Bool := ps.all fun P ↦ decide (A ≤ P.a ∧ P.b ≤ B)

/-- The content of `insideB`. -/
theorem insideB_spec {A B : ℚ} (h : insideB ps A B = true) : ∀ P ∈ ps, A ≤ P.a ∧ P.b ≤ B := by
  simpa [insideB] using h

/-! ## Tests on certificate data

The test function `χ` (continuous, with vanishing moments of order `0` and `1`) of the first
interval of `b1/cert_exact_K8.json` (`δ ∈ [0, 7/64]`), on
`[-2, 0)`, `[0, 1)`, `[1, 2)`. Its exact `L²` norm is the value `L2_chi` of the certificate and
`⟨Ψ₀, χ⟩` is its value `B`. -/

/-- `χ` of the first interval of the certificate. -/
def chiTest : List Piece :=
  [⟨-2, 0, [42119/262144, 1260963/524288, 26019789/2097152, 34011675/1048576, 100598225/2097152, 10918593/262144, 352268301/16777216, 23821941/4194304, 85476105/134217728]⟩,
   ⟨0, 1, [42119/262144, 6490459/2097152, -108058641/4194304, 11483005/131072, -21539315/131072, 1466215821/8388608, -1749795663/16777216, 546223821/16777216, -69504435/16777216]⟩,
   ⟨1, 2, [24505/524288, 6729391/2097152, -108058641/4194304, 11483005/131072, -21539315/131072, 1466215821/8388608, -1749795663/16777216, 546223821/16777216, -69504435/16777216]⟩]

example : smoothB chiTest 0 = true := by decide +kernel
example : smoothB chiTest 1 = false := by decide +kernel
example : momentQ chiTest 0 = 0 ∧ momentQ chiTest 1 = 0 := by decide +kernel
example : smoothB (prim2 chiTest) 2 = true := by decide +kernel
example : innerQ chiTest chiTest = 70981456241980247 / 841967521643888640 := by decide +kernel
example : innerQ (psiPieces 0) chiTest = 359993 / 3145728 := by decide +kernel
example : secondDerivB (prim2 chiTest) chiTest = true := by decide +kernel
example : insideB (prim2 chiTest) (-2) 2 = true := by decide +kernel

end HomSob
end RiemannMasullo
