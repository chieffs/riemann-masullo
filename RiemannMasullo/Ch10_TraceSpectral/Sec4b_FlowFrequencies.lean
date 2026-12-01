module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSeparation
import RiemannMasullo.Ch02_AdelicTheta.Sec2b
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyPathConnected

/-! # The frequencies of a character along the flows of the idele classes

Theorem 10.4.3.5(2), p. 472, on the line (#7406): the counter-test of `Sec4b_LineSepTypes`, which
sees infinitely many angular types, is Bruhat smooth because the frequency of a character along
any one-parameter subgroup of the idele classes is bounded by its archimedean size
`heckeArchSize`.

* `exists_character_flow_exp`: along a one-parameter subgroup `b`, every unitary character `ψ` is
  `t ↦ exp (t Λ)` with `‖Λ‖ ≤ C_b · heckeArchSize ψ`.
* `exists_norm_bruhatDirectionalDeriv_le_heckeArchSize`: the same for the frequency
  `bruhatDirectionalDeriv b ψ 1 = Λ`.

The proof lifts `b` to the ideles (the principal ideles are discrete, so the quotient map is a
covering); the lift has finite component one (`adeleOneParameter_finite_eq_one`), so it is the
product over the infinite places of one-parameter subgroups `s ↦ exp (s z_w)` of the local units,
along which the parameters of `realHeckeCharacter_parameters` and
`complexHeckeCharacter_parameters` give the character explicitly.

`exists_ideleOneParameter_lift` re-proves, for the idele classes, the argument of the private
`oneParameterMap_surjective_of_covering` of `AppD_SchwartzBruhat/Sec1d`. -/

@[expose] public noncomputable section

open Filter MeasureTheory NumberField Set
open scoped NNReal Topology

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "𝕀𝔽" => IdeleGroup (𝓞 F) F

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the counter-test of #7406).
A one-parameter subgroup of the idele classes lifts to a one-parameter subgroup of the ideles with
finite component one.
Reconstruction: The paper does not state this. The principal ideles are discrete, so the quotient
map is a covering and the lift exists and is multiplicative (the argument of the private
`oneParameterMap_surjective_of_covering` of `AppD_SchwartzBruhat/Sec1d`); a connected subgroup of
the finite ideles is trivial (`adeleOneParameter_finite_eq_one`). -/
theorem exists_ideleOneParameter_lift (b : LCATopologicalLie C𝔽) :
    ∃ b' : Multiplicative ℝ →ₜ* 𝕀𝔽, (∀ t, (QuotientGroup.mk (b' t) : C𝔽) = b t) ∧
      ∀ t, (b' t).val.2 = 1 := by
  let N := IdeleGroup.principalSubgroup (𝓞 F) F
  have hcov : IsCoveringMap (QuotientGroup.mk : 𝕀𝔽 → C𝔽) :=
    (N.isQuotientCoveringMap (ideleGroup_quotient.{_, 0} F).2.2.1).isCoveringMap
  let f : C(ℝ, C𝔽) := ⟨fun t ↦ b (Multiplicative.ofAdd t), b.continuous⟩
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := hcov.existsUnique_continuousMap_lifts f 0 1
    (by change (QuotientGroup.mk 1 : C𝔽) = b (Multiplicative.ofAdd 0); simp)
  have hv (t : ℝ) : (QuotientGroup.mk (g t) : C𝔽) = b (Multiplicative.ofAdd t) := congrFun hg t
  have hmul (s t : ℝ) : g (s + t) = g s * g t := by
    let l (p : ℝ × ℝ) := g (p.1 + p.2)
    let r (p : ℝ × ℝ) := g p.1 * g p.2
    have h := hcov.eq_of_comp_eq (g₁ := l) (g₂ := r)
      (g.continuous.comp (continuous_fst.add continuous_snd))
      ((g.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd))
      (funext fun p ↦ by
        simp only [Function.comp_apply, l, r, QuotientGroup.mk_mul, hv, ofAdd_add, map_mul])
      (0, 0) (show g (0 + 0) = g 0 * g 0 by rw [zero_add, hg0, one_mul])
    exact congrFun h (s, t)
  let lift : Multiplicative ℝ →ₜ* 𝕀𝔽 :=
    { toFun t := g t.toAdd, map_one' := hg0, map_mul' s t := hmul s.toAdd t.toAdd,
      continuous_toFun := g.continuous.comp continuous_toAdd }
  refine ⟨lift, fun t ↦ hv t.toAdd, fun t ↦ ?_⟩
  have hpos (u : ℝ≥0ˣ) : ((u : ℝ≥0) : ℝ) ≠ 0 :=
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr u.ne_zero)).ne'
  let e : ℝ≥0ˣ →ₜ* Multiplicative ℝ :=
    { toFun u := Multiplicative.ofAdd (Real.log ((u : ℝ≥0) : ℝ))
      map_one' := by simp
      map_mul' u v := by
        rw [Units.val_mul, NNReal.coe_mul, Real.log_mul (hpos u) (hpos v)]
        rfl
      continuous_toFun := continuous_ofAdd.comp
        ((NNReal.continuous_coe.comp Units.continuous_val).log hpos) }
  have h := adeleOneParameter_finite_eq_one (lift.comp e)
    (Units.mk0 (Real.exp t.toAdd).toNNReal (by positivity))
  have he : e (Units.mk0 (Real.exp t.toAdd).toNNReal (by positivity)) = t := by
    change Multiplicative.ofAdd (Real.log (Real.exp t.toAdd).toNNReal) = t
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
    rfl
  simpa [he] using h

/-- A one-parameter subgroup of `ℂˣ` is `s ↦ exp (s z)`. -/
private theorem flowFreq_complexUnits (y : Multiplicative ℝ →ₜ* ℂˣ) :
    ∃ z : ℂ, ∀ s : ℝ, ((y (Multiplicative.ofAdd s) : ℂˣ) : ℂ) = Complex.exp (s * z) := by
  have hpos (u : ℝ≥0ˣ) : (0 : ℝ) < ((u : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr u.ne_zero)
  let lg : ℝ≥0ˣ →ₜ* Multiplicative ℝ :=
    { toFun u := Multiplicative.ofAdd (Real.log ((u : ℝ≥0) : ℝ))
      map_one' := by simp
      map_mul' u v := by
        rw [Units.val_mul, NNReal.coe_mul, Real.log_mul (hpos u).ne' (hpos v).ne']
        rfl
      continuous_toFun := continuous_ofAdd.comp
        ((NNReal.continuous_coe.comp Units.continuous_val).log fun u ↦ (hpos u).ne') }
  let c : ℝ≥0ˣ →ₜ* ℂ :=
    { toFun u := ((y (lg u) : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' u v := by simp
      continuous_toFun := Units.continuous_val.comp (y.continuous.comp lg.continuous) }
  obtain ⟨z, hz, -⟩ := existsUnique_complexPower c
  refine ⟨z, fun s ↦ ?_⟩
  let u : ℝ≥0ˣ := Units.mk0 (Real.exp s).toNNReal (by positivity)
  have hu : lg u = Multiplicative.ofAdd s := by
    change Multiplicative.ofAdd (Real.log (Real.exp s).toNNReal) = _
    rw [Real.coe_toNNReal _ (Real.exp_pos s).le, Real.log_exp]
  have h := hz u
  change ((y (lg u) : ℂˣ) : ℂ) = _ at h
  rw [hu] at h
  rw [h]
  change ((((Real.exp s).toNNReal : ℝ≥0) : ℝ) : ℂ) ^ z = _
  rw [Real.coe_toNNReal _ (Real.exp_pos s).le, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'), ← Complex.ofReal_log (Real.exp_pos s).le,
    Real.log_exp, mul_comm]

/-- `(e^x)^a = e^{a x}` for real `x`. -/
private theorem flowFreq_exp_cpow (x : ℝ) (a : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ a = Complex.exp (a * x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]

open Classical in
/-- The archimedean size of a unitary character at one infinite place: the summand of
`heckeArchSize` at that place. -/
private def flowFreqPlaceSize (ψ : PontryaginDual C𝔽) (w : InfinitePlace F) : ℝ :=
  if hw : w.IsReal then
      ‖(realHeckeCharacter_parameters ψ w hw).exists.choose.1‖
    else
      ‖(complexHeckeCharacter_parameters ψ w
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose.1‖ +
        |((complexHeckeCharacter_parameters ψ w
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose.2 : ℝ)|

/-- The archimedean size is the sum of the sizes at the infinite places. -/
private theorem heckeArchSize_eq_sum_flowFreqPlaceSize (ψ : PontryaginDual C𝔽) :
    heckeArchSize ψ = ∑ w, flowFreqPlaceSize ψ w := by
  unfold heckeArchSize flowFreqPlaceSize
  rfl

/-- At a real place: along a one-parameter subgroup of the local units, a character is
`t ↦ exp (t l)` with `‖l‖ ≤ 2 ‖z‖` times its size at the place. -/
private theorem flowFreq_real (w : InfinitePlace F) (hw : w.IsReal)
    (x : Multiplicative ℝ →ₜ* w.Completionˣ) :
    ∃ z : ℂ, ∀ ψ : PontryaginDual C𝔽, ∃ l : ℂ, ‖l‖ ≤ 2 * ‖z‖ * flowFreqPlaceSize ψ w ∧
      ∀ t : ℝ, (ψ (IdeleClassGroup.ofCompletion (𝓞 F) F w (x (Multiplicative.ofAdd t))) : ℂ) =
        Complex.exp (t * l) := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  have he : Continuous e := (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).continuous
  let y : Multiplicative ℝ →ₜ* ℝˣ :=
    ⟨(Units.map e.toMonoidHom).comp x.toMonoidHom, (he.units_map _).comp x.continuous⟩
  let yC : Multiplicative ℝ →ₜ* ℂˣ :=
    ⟨(Units.map Complex.ofRealHom.toMonoidHom).comp y.toMonoidHom,
      (Complex.continuous_ofReal.units_map _).comp y.continuous⟩
  obtain ⟨z, hz⟩ := flowFreq_complexUnits yC
  have hyz (t : ℝ) : (((y (Multiplicative.ofAdd t) : ℝˣ) : ℝ) : ℂ) = Complex.exp (t * z) := hz t
  have hnorm (t : ℝ) : ‖((y (Multiplicative.ofAdd t) : ℝˣ) : ℝ)‖ = Real.exp (t * z.re) := by
    rw [← Complex.norm_real, hyz, Complex.norm_exp, Complex.re_ofReal_mul]
  have hpos (t : ℝ) : 0 < ((y (Multiplicative.ofAdd t) : ℝˣ) : ℝ) := by
    have h2 : y (Multiplicative.ofAdd t) =
        y (Multiplicative.ofAdd (t / 2)) * y (Multiplicative.ofAdd (t / 2)) := by
      rw [← map_mul, ← ofAdd_add, add_halves]
    rw [h2, Units.val_mul]
    exact mul_self_pos.mpr (Units.ne_zero _)
  refine ⟨z, fun ψ ↦ ?_⟩
  set a := (realHeckeCharacter_parameters ψ w hw).exists.choose with ha
  refine ⟨a.1 * z.re, ?_, fun t ↦ ?_⟩
  · have hsize : flowFreqPlaceSize ψ w = ‖a.1‖ := by
      simp only [flowFreqPlaceSize, hw, ↓reduceDIte, ha]
    rw [hsize, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    nlinarith [norm_nonneg a.1, norm_nonneg z]
  · have hx : x (Multiplicative.ofAdd t) =
        Units.map e.symm.toMonoidHom (y (Multiplicative.ofAdd t)) := by
      apply Units.ext
      change _ = e.symm (e _)
      rw [RingEquiv.symm_apply_apply]
      rfl
    have hψ := (realHeckeCharacter_parameters ψ w hw).exists.choose_spec.2
      (y (Multiplicative.ofAdd t))
    change (ψ _ : ℂ) * (_ : ℂ) ^ (0 : ℂ) = _ at hψ
    rw [Complex.cpow_zero, mul_one] at hψ
    have hif : (if 0 < ((y (Multiplicative.ofAdd t) : ℝˣ) : ℝ) then (1 : ℂ) else -1) = 1 := by
      simp [hpos t]
    rw [hx, hψ, ← ha, hif, one_pow, mul_one, hnorm, flowFreq_exp_cpow]
    congr 1
    push_cast
    ring

/-- At a complex place: along a one-parameter subgroup of the local units, a character is
`t ↦ exp (t l)` with `‖l‖ ≤ 2 ‖z‖` times its size at the place. -/
private theorem flowFreq_complex (w : InfinitePlace F) (hw : ¬ w.IsReal)
    (x : Multiplicative ℝ →ₜ* w.Completionˣ) :
    ∃ z : ℂ, ∀ ψ : PontryaginDual C𝔽, ∃ l : ℂ, ‖l‖ ≤ 2 * ‖z‖ * flowFreqPlaceSize ψ w ∧
      ∀ t : ℝ, (ψ (IdeleClassGroup.ofCompletion (𝓞 F) F w (x (Multiplicative.ofAdd t))) : ℂ) =
        Complex.exp (t * l) := by
  have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
  have he : Continuous e := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).continuous
  let y : Multiplicative ℝ →ₜ* ℂˣ :=
    ⟨(Units.map e.toMonoidHom).comp x.toMonoidHom, (he.units_map _).comp x.continuous⟩
  obtain ⟨z, hz⟩ := flowFreq_complexUnits y
  have hnorm (t : ℝ) : ‖((y (Multiplicative.ofAdd t) : ℂˣ) : ℂ)‖ = Real.exp (t * z.re) := by
    rw [hz, Complex.norm_exp, Complex.re_ofReal_mul]
  refine ⟨z, fun ψ ↦ ?_⟩
  set a := (complexHeckeCharacter_parameters ψ w hc).exists.choose with ha
  refine ⟨2 * a.1 * z.re + a.2 * (z.im * Complex.I), ?_, fun t ↦ ?_⟩
  · have hsize : flowFreqPlaceSize ψ w = ‖a.1‖ + |(a.2 : ℝ)| := by
      simp only [flowFreqPlaceSize, hw, ↓reduceDIte, ha]
    rw [hsize]
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    calc ‖2 * a.1 * z.re + a.2 * (z.im * Complex.I)‖ ≤
          ‖2 * a.1 * z.re‖ + ‖(a.2 : ℂ) * (z.im * Complex.I)‖ := norm_add_le _ _
      _ = 2 * ‖a.1‖ * |z.re| + |(a.2 : ℝ)| * |z.im| := by
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one, Complex.norm_intCast]
      _ ≤ 2 * ‖a.1‖ * ‖z‖ + |(a.2 : ℝ)| * ‖z‖ := by gcongr
      _ ≤ 2 * ‖z‖ * (‖a.1‖ + |(a.2 : ℝ)|) := by nlinarith [abs_nonneg (a.2 : ℝ), norm_nonneg z]
  · have hx : x (Multiplicative.ofAdd t) =
        Units.map e.symm.toMonoidHom (y (Multiplicative.ofAdd t)) := by
      apply Units.ext
      change _ = e.symm (e _)
      rw [RingEquiv.symm_apply_apply]
      rfl
    have hψ := (complexHeckeCharacter_parameters ψ w hc).exists.choose_spec.2
      (y (Multiplicative.ofAdd t))
    change (ψ _ : ℂ) * (_ : ℂ) ^ (0 : ℂ) = _ at hψ
    rw [Complex.cpow_zero, mul_one] at hψ
    have hsq : ‖((y (Multiplicative.ofAdd t) : ℂˣ) : ℂ)‖ ^ 2 = Real.exp (2 * (t * z.re)) := by
      rw [hnorm, ← Real.exp_nat_mul]; push_cast; ring_nf
    have harg : ((y (Multiplicative.ofAdd t) : ℂˣ) : ℂ) /
        (‖((y (Multiplicative.ofAdd t) : ℂˣ) : ℂ)‖ : ℂ) = Complex.exp (t * (z.im * Complex.I)) := by
      rw [hnorm, hz, Complex.ofReal_exp, ← Complex.exp_sub]
      congr 1
      apply Complex.ext <;> simp
    rw [hx, hψ, ← ha, hsq, harg, flowFreq_exp_cpow, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The archimedean component at `w` of an idele. -/
private def flowFreqComponent (w : InfinitePlace F) : 𝕀𝔽 →* w.Completionˣ :=
  Units.map ((Pi.evalMonoidHom (fun v : InfinitePlace F ↦ v.Completion) w).comp
    (MonoidHom.fst _ _))

private theorem flowFreqComponent_continuous (w : InfinitePlace F) :
    Continuous (flowFreqComponent (F := F) w) :=
  Continuous.units_map _ ((continuous_apply w).comp continuous_fst)

/-- An idele with finite component one is the product of its archimedean components. -/
private theorem flowFreq_eq_prod (g : 𝕀𝔽) (hg : g.val.2 = 1) :
    g = ∏ w, IdeleGroup.ofCompletion (𝓞 F) F w (flowFreqComponent w g) := by
  classical
  apply Units.ext
  rw [Units.coe_prod]
  apply Prod.ext
  · rw [Prod.fst_prod]
    funext v
    rw [Finset.prod_apply]
    change g.val.1 v = ∏ w, (Pi.mulSingle (M := fun v : InfinitePlace F ↦ v.Completion) w
      (g.val.1 w)) v
    rw [Finset.prod_eq_single v (fun w _ hw ↦ Pi.mulSingle_eq_of_ne' hw _) (by simp),
      Pi.mulSingle_eq_same]
  · rw [Prod.snd_prod, hg]
    exact (Finset.prod_eq_one fun w _ ↦ rfl).symm

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the size in which the spacing of the zeros is measured).
Along a one-parameter subgroup `b` of the idele classes every unitary character is
`t ↦ exp (t Λ)`, with `‖Λ‖ ≤ C · heckeArchSize ψ` for a constant `C` that depends on `b` only.
Reconstruction: The paper does not state this. The lift of `b` to the ideles
(`exists_ideleOneParameter_lift`) is the product over the infinite places of one-parameter
subgroups `s ↦ exp (s z_w)` of the local units, and the character at each place is given by its
radial exponent and its sign parity or angular weight; so `Λ` is a combination of these
parameters with coefficients `Re z_w`, `Im z_w`, and `C = ∑_w 2 |z_w|`. -/
theorem exists_character_flow_exp (b : LCATopologicalLie C𝔽) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : PontryaginDual C𝔽, ∃ Λ : ℂ, ‖Λ‖ ≤ C * heckeArchSize ψ ∧
      ∀ t : ℝ, (ψ (b (Multiplicative.ofAdd t)) : ℂ) = Complex.exp (t * Λ) := by
  classical
  obtain ⟨b', hb', hfin⟩ := exists_ideleOneParameter_lift b
  let x (w : InfinitePlace F) : Multiplicative ℝ →ₜ* w.Completionˣ :=
    ⟨(flowFreqComponent w).comp b'.toMonoidHom,
      (flowFreqComponent_continuous w).comp b'.continuous⟩
  have hz (w : InfinitePlace F) : ∃ z : ℂ, ∀ ψ : PontryaginDual C𝔽, ∃ l : ℂ,
      ‖l‖ ≤ 2 * ‖z‖ * flowFreqPlaceSize ψ w ∧ ∀ t : ℝ,
        (ψ (IdeleClassGroup.ofCompletion (𝓞 F) F w (x w (Multiplicative.ofAdd t))) : ℂ) =
          Complex.exp (t * l) := by
    by_cases hw : w.IsReal
    · exact flowFreq_real w hw (x w)
    · exact flowFreq_complex w hw (x w)
  choose z hz using hz
  refine ⟨∑ w, 2 * ‖z w‖, by positivity, fun ψ ↦ ?_⟩
  choose l hl hval using fun w ↦ hz w ψ
  refine ⟨∑ w, l w, ?_, fun t ↦ ?_⟩
  · rw [heckeArchSize_eq_sum_flowFreqPlaceSize, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ (hl w).trans ?_)
    have hs0 (v : InfinitePlace F) : 0 ≤ flowFreqPlaceSize ψ v := by
      unfold flowFreqPlaceSize; split_ifs <;> positivity
    have h1 : 2 * ‖z w‖ ≤ ∑ v, 2 * ‖z v‖ :=
      Finset.single_le_sum (f := fun v ↦ 2 * ‖z v‖) (fun _ _ ↦ by positivity) (Finset.mem_univ w)
    exact mul_le_mul_of_nonneg_right h1 (hs0 w)
  · rw [← hb', flowFreq_eq_prod _ (hfin _), QuotientGroup.mk_prod, map_prod]
    rw [show ((∏ w, ψ (QuotientGroup.mk (IdeleGroup.ofCompletion (𝓞 F) F w
        (flowFreqComponent w (b' (Multiplicative.ofAdd t))))) : Circle) : ℂ) =
        ∏ w, (ψ (QuotientGroup.mk (IdeleGroup.ofCompletion (𝓞 F) F w
          (flowFreqComponent w (b' (Multiplicative.ofAdd t))))) : ℂ) from
      map_prod Circle.coeHom _ _]
    rw [Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun w _ ↦ hval w t

/-- Paper: Theorem 10.4.3.5(2), p. 472 (the size in which the spacing of the zeros is measured).
The frequency `bruhatDirectionalDeriv b ψ 1` of a unitary character along a one-parameter
subgroup `b` of the idele classes is at most `C · heckeArchSize ψ`, for a constant `C` that
depends on `b` only.
Reconstruction: The paper does not state this; it is `exists_character_flow_exp`, differentiated
at `t = 0`. It is the input that the #7921 description names as missing for the counter-test
that sees infinitely many angular types. -/
theorem exists_norm_bruhatDirectionalDeriv_le_heckeArchSize (b : LCATopologicalLie C𝔽) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : PontryaginDual C𝔽,
      ‖bruhatDirectionalDeriv b (fun g ↦ (ψ g : ℂ)) 1‖ ≤ C * heckeArchSize ψ := by
  obtain ⟨C, hC0, hC⟩ := exists_character_flow_exp b
  refine ⟨C, hC0, fun ψ ↦ ?_⟩
  obtain ⟨Λ, hΛ, hform⟩ := hC ψ
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * Λ)) Λ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Λ) Λ 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Λ
    simpa using h1.cexp
  have hdd : bruhatDirectionalDeriv b (fun g ↦ (ψ g : ℂ)) 1 = Λ := by
    unfold bruhatDirectionalDeriv
    simp_rw [one_mul]
    rw [funext hform]
    exact hd.deriv
  rw [hdd]
  exact hΛ

end RiemannMasullo
