module

public import RiemannMasullo.AppD_SchwartzBruhat.Sec1c
import RiemannMasullo.ForMathlib.Topology.Covering.AddCircle
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Series of characters with rapidly decreasing coefficients are Bruhat smooth

Theorem 10.4.3.5(2), p. 472, on the line (#7406): the counter-test of `Sec4b_LineSepTypes` is a
series `∑ᵢ cᵢ ψᵢ` of characters of the idele classes, one for each of infinitely many angular
types. This file proves, for any locally compact abelian group `G`, that such a series is Bruhat
smooth (`isBruhatSmooth_tsum_character`) when the characters are trivial on one good subgroup `k`
and the coefficients decay faster than any power of a size that bounds the frequencies of the
characters along every one-parameter subgroup of `G`.

On an elementary presentation of a structural quotient by `k`, each character is a linear phase
`exp (2πi Lᵢ x)` on the cover (as in `pontryaginDual_mem_bruhatSmooth`). The coordinate flows of
the cover lift to one-parameter subgroups of `G` (the quotient is by a compact subgroup), so the
hypothesis bounds `‖Lᵢ‖`, and the series of derivatives converges (`contDiff_tsum`).

`characterSeries_flow_lift` and `characterSeries_extend_real` re-prove the private
`oneParameterMap_quotient_surjective` and `openSubgroup_extend_real` of
`AppD_SchwartzBruhat/Sec1d`, which `AppB_AnalyticNT/Sec4b` already copies as
`explicitFormula_count_flow_lift` and `explicitFormula_count_extend_real`; making either public
would rebuild the many modules above those files. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace RiemannMasullo

section FlowLift

variable {X : Type*} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]

/-- A real-valued homomorphism on an open subgroup extends to the whole group. A re-proof of the
private `openSubgroup_extend_real` of `AppD_SchwartzBruhat/Sec1d`. -/
private theorem characterSeries_extend_real (J : Subgroup X) (hJ : IsOpen (J : Set X))
    (g : J →ₜ* Multiplicative ℝ) : ∃ f : X →ₜ* Multiplicative ℝ, ∀ x : J, f x.val = g x := by
  let i : Additive J →+ Additive X := MonoidHom.toAdditive J.subtype
  let l : Additive J →+ ℝ := MonoidHom.toAdditive g.toMonoidHom
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom i
    Subtype.val_injective l
  let f : X →* Multiplicative ℝ := AddMonoidHom.toMultiplicative v
  have he (x : J) : f x.val = g x := DFunLike.congr_fun hv (Additive.ofMul x)
  refine ⟨⟨f, continuous_of_continuousAt_one f ?_⟩, he⟩
  have hc : ContinuousAt (f ∘ Subtype.val : J → Multiplicative ℝ) 1 :=
    by rw [show (f ∘ Subtype.val : J → _) = g from funext he]; exact g.continuous.continuousAt
  exact hJ.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hc

variable [T2Space X] [LocallyCompactSpace X]

/-- One-parameter subgroups lift through the quotient by a compact subgroup. A re-proof of the
private `oneParameterMap_quotient_surjective` of `AppD_SchwartzBruhat/Sec1d` (copied in
`AppB_AnalyticNT/Sec4b` as `explicitFormula_count_flow_lift`). -/
private theorem characterSeries_flow_lift (K : Subgroup X) (hk : IsCompact (K : Set X))
    (a : Multiplicative ℝ →ₜ* X ⧸ K) :
    ∃ b : Multiplicative ℝ →ₜ* X, ∀ t, (QuotientGroup.mk (b t) : X ⧸ K) = a t := by
  have : T2Space (X ⧸ K) := IsTopologicalGroup.t2Space_iff_one_closed.mpr <| by
    rw [← (QuotientGroup.isQuotientMap_mk K).isCoinducing.isClosed_preimage]
    convert hk.isClosed using 1
    simpa only [QuotientGroup.mk_one] using QuotientGroup.preimage_mk_one K
  let q : X →ₜ* X ⧸ K := ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩
  obtain ⟨Z, hZ⟩ := lcaQuotientDual_equiv_annihilator K hk.isClosed
  obtain ⟨ea, hea⟩ := lcaTopologicalLie_dual (G := X)
  obtain ⟨eb, heb⟩ := lcaTopologicalLie_dual (G := X ⧸ K)
  let e := exists_realPontryaginDualEquiv.choose
  let g := (e.symm : PontryaginDual (Multiplicative ℝ) →ₜ* Multiplicative ℝ).comp
    ((eb a).comp (Z.symm : lcaAnnihilator K →ₜ* _))
  obtain ⟨f, hf⟩ := characterSeries_extend_real (lcaAnnihilator K)
    (isOpen_lcaAnnihilator K hk) g
  let u := (e : Multiplicative ℝ →ₜ* PontryaginDual (Multiplicative ℝ)).comp f
  let b := ea.symm u
  have hb : PontryaginDual.map b = u := (hea _).symm.trans (ea.apply_symm_apply u)
  have hqb : q.comp b = a := by
    apply eb.injective
    rw [heb]
    apply ContinuousMonoidHom.ext
    intro χ
    apply PontryaginDual.ext
    intro t
    have he : PontryaginDual.map q χ = (Z χ).val :=
      PontryaginDual.ext fun x ↦ (hZ χ x).symm
    change χ (q (b t)) = eb a χ t
    calc χ (q (b t)) = PontryaginDual.map b (PontryaginDual.map q χ) t := rfl
      _ = e (f (Z χ).val) t := by rw [hb, he]; rfl
      _ = eb a χ t := by
        rw [hf]
        change e (e.symm (eb a (Z.symm (Z χ)))) t = _
        rw [e.apply_symm_apply, Z.symm_apply_apply]
  exact ⟨b, fun t ↦ congrArg (fun c : Multiplicative ℝ →ₜ* X ⧸ K ↦ c t) hqb⟩

end FlowLift

section CharacterSeries

/-- On the cover of an elementary presentation, a continuous character is a linear phase
times its value at the origin of the fiber. -/
private theorem characterSeries_cover_phase {Q : Type*} [CommGroup Q] [TopologicalSpace Q]
    (χ₀ : Q →* Circle) (hχ₀ : Continuous χ₀) (e : ElementaryLCAPresentation Q) :
    ∃ Lc : EuclideanSpace ℝ (Fin e.realDim) × EuclideanSpace ℝ (Fin e.torusDim) →L[ℝ] ℝ,
      (∀ x, ((χ₀ (e.equiv.symm (Multiplicative.ofAdd (elementaryCoverZeroHom (r := e.latticeRank)
        (F := e.finiteFactor) x))) : Circle) : ℂ) =
          Complex.exp (↑(2 * Real.pi * Lc x) * Complex.I)) ∧
      ∀ x z b, ((χ₀ (e.equiv.symm (Multiplicative.ofAdd (elementaryCover x z b))) : Circle) : ℂ) =
        Complex.exp (↑(2 * Real.pi * Lc x) * Complex.I) *
          ((χ₀ (e.equiv.symm (Multiplicative.ofAdd (elementaryCover 0 z b))) : Circle) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin e.realDim) × EuclideanSpace ℝ (Fin e.torusDim)
  let cover := elementaryCoverZeroHom (m := e.realDim) (n := e.torusDim) (r := e.latticeRank)
    (F := e.finiteFactor)
  have hCover : Continuous cover := elementaryCoverZeroHom_continuous_isOpenMap.1
  let ψ := χ₀.comp e.equiv.symm.toMulEquiv.toMonoidHom
  let circleEquiv : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let phase : E →+ AddCircle (1 : ℝ) :=
    { toFun := fun x ↦ circleEquiv.symm (ψ (Multiplicative.ofAdd (cover x)))
      map_zero' := by
        apply circleEquiv.injective
        simp [circleEquiv, AddCircle.homeomorphCircle_apply]
      map_add' := by
        intro x y
        apply circleEquiv.injective
        have hAdd (u v : AddCircle (1 : ℝ)) :
            circleEquiv (u + v) = circleEquiv u * circleEquiv v := by
          simp only [circleEquiv, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
        change circleEquiv (circleEquiv.symm (ψ (Multiplicative.ofAdd (cover (x + y))))) = _
        simp only [circleEquiv.apply_symm_apply, hAdd, map_add]
        exact map_mul ψ (Multiplicative.ofAdd (cover x)) (Multiplicative.ofAdd (cover y)) }
  have hPhase : Continuous phase :=
    circleEquiv.symm.continuous.comp (hχ₀.comp (e.equiv.symm.continuous.comp hCover))
  obtain ⟨Lc, hL⟩ := exists_addCircle_coe_linearMap_eq phase hPhase
  have hExp (x : E) : ψ (Multiplicative.ofAdd (cover x)) = Circle.exp (2 * Real.pi * Lc x) := by
    have h := congrArg circleEquiv (hL x)
    have hApply : circleEquiv (phase x) = ψ (Multiplicative.ofAdd (cover x)) :=
      circleEquiv.apply_symm_apply _
    simpa only [hApply, circleEquiv, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one] using h.symm
  refine ⟨Lc, fun x ↦ ?_, fun x z b ↦ ?_⟩
  · change (ψ (Multiplicative.ofAdd (cover x)) : ℂ) = _
    rw [hExp, Circle.coe_exp]
  have hShift : cover x + elementaryCover 0 z b = elementaryCover x z b := by
    refine Prod.ext (add_zero _) (Prod.ext ?_ (zero_add _))
    funext j
    change (x.2 j : AddCircle (1 : ℝ)) + ((0 : ℝ) : AddCircle (1 : ℝ)) =
      (x.2 j : AddCircle (1 : ℝ))
    rw [AddCircle.coe_zero, add_zero]
  rw [← hShift]
  change (ψ (Multiplicative.ofAdd (cover x) * Multiplicative.ofAdd (elementaryCover 0 z b)) : ℂ) = _
  rw [map_mul, hExp, Circle.coe_mul, Circle.coe_exp]
  rfl

/-- The `p`-th derivative of a linear phase `x ↦ exp(i L x)` has norm at most `‖L‖^p`. -/
private theorem characterSeries_norm_iteratedFDeriv_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (p : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ p (fun y ↦ Complex.exp (↑(L y) * Complex.I)) x‖ ≤ ‖L‖ ^ p := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (↑t * Complex.I)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hderiv (q : ℕ) : iteratedDeriv q g = fun t ↦ Complex.I ^ q * g t := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have h : HasDerivAt g (g t * Complex.I) t := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (↑t * Complex.I : ℂ)) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        exact h1.cexp
      rw [(h.const_mul (Complex.I ^ q)).deriv]
      ring
  have hgb (q : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ q g t‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hderiv]
    simp [g, Complex.norm_exp_ofReal_mul_I]
  have hcomp : (fun y ↦ Complex.exp (↑(L y) * Complex.I)) = g ∘ L := rfl
  rw [hcomp, L.iteratedFDeriv_comp_right hg x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖iteratedFDeriv ℝ p g (L x)‖ * ‖L‖ ^ p ≤ 1 * ‖L‖ ^ p := by
        gcongr
        exact hgb p (L x)
    _ = ‖L‖ ^ p := one_mul _

/-- A series of linear phases with rapidly decreasing coefficients is smooth: the `n`-th
derivative of the `i`-th term is at most `‖c i‖ (2π ‖L_i‖)^n`. -/
private theorem characterSeries_contDiff_fiber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (c : ι → ℂ) (S : ι → ℝ) (κ : ι → ℂ) (hκ : ∀ i, ‖κ i‖ = 1)
    (Lc : ι → E →L[ℝ] ℝ) (K : ℝ) (hLn : ∀ i, ‖Lc i‖ ≤ K * (1 + |S i|))
    (hc : ∀ p : ℕ, Summable fun i ↦ ‖c i‖ * (1 + |S i|) ^ p) (p : ℕ) :
    ContDiff ℝ (p : ℕ∞) (fun x ↦ ∑' i, (c i * κ i) *
      Complex.exp (↑(2 * Real.pi * Lc i x) * Complex.I)) := by
  let ℓ (i : ι) : E →L[ℝ] ℝ := (2 * Real.pi) • Lc i
  let Fn (i : ι) (x : E) : ℂ := (c i * κ i) * Complex.exp (↑(ℓ i x) * Complex.I)
  have hfun : (fun x ↦ ∑' i, (c i * κ i) * Complex.exp (↑(2 * Real.pi * Lc i x) * Complex.I)) =
      fun x ↦ ∑' i, Fn i x := by
    funext x
    refine tsum_congr fun i ↦ ?_
    simp only [Fn, ℓ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hexp (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ Complex.exp (↑(ℓ i x) * Complex.I)) :=
    ((Complex.ofRealCLM.contDiff.comp (ℓ i).contDiff).mul contDiff_const).cexp
  refine contDiff_tsum (v := fun n i ↦ ‖c i‖ * (2 * Real.pi * K * (1 + |S i|)) ^ n)
    (fun i ↦ (contDiff_const.mul (hexp i)).of_le (by exact_mod_cast le_top)) (fun n _ ↦ ?_)
    (fun n i x _ ↦ ?_)
  · refine ((hc n).mul_left ((2 * Real.pi * K) ^ n)).congr fun i ↦ ?_
    simp only [mul_pow]
    ring
  · have h1 : iteratedFDeriv ℝ n (Fn i) x =
        (c i * κ i) • iteratedFDeriv ℝ n (fun y ↦ Complex.exp (↑(ℓ i y) * Complex.I)) x := by
      show iteratedFDeriv ℝ n (fun y ↦ (c i * κ i) • Complex.exp (↑(ℓ i y) * Complex.I)) x = _
      exact iteratedFDeriv_const_smul_apply' ((hexp i).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [h1, norm_smul, norm_mul, hκ, mul_one]
    refine mul_le_mul_of_nonneg_left ((characterSeries_norm_iteratedFDeriv_exp (ℓ i) n x).trans ?_)
      (norm_nonneg _)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
    have hℓ : ‖ℓ i‖ = 2 * Real.pi * ‖Lc i‖ := by
      simp only [ℓ, norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
    rw [hℓ]
    have := mul_le_mul_of_nonneg_left (hLn i) Real.two_pi_pos.le
    linarith

/-- Along the lift to `G` of the coordinate flow `s ↦ s • v` of an elementary presentation of a
structural quotient, a character whose descent is the phase `exp (2πi L)` on the cover has
frequency `2πi L v`. -/
private theorem characterSeries_flow_freq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (a : BruhatStructuralPair G)
    (hNc : IsCompact (((OrderDual.ofDual a.val.2).comap a.val.1.subtype : Subgroup a.val.1) :
      Set a.val.1))
    (e : ElementaryLCAPresentation a.quotient)
    (v : EuclideanSpace ℝ (Fin e.realDim) × EuclideanSpace ℝ (Fin e.torusDim)) :
    ∃ bG : LCATopologicalLie G, ∀ (χ₀ : a.quotient →* Circle) (ψ : PontryaginDual G),
      (∀ x : a.val.1, χ₀ (QuotientGroup.mk x) = ψ x.val) →
      ∀ L : EuclideanSpace ℝ (Fin e.realDim) × EuclideanSpace ℝ (Fin e.torusDim) →L[ℝ] ℝ,
      (∀ x, ((χ₀ (e.equiv.symm (Multiplicative.ofAdd (elementaryCoverZeroHom (r := e.latticeRank)
        (F := e.finiteFactor) x))) : Circle) : ℂ) =
          Complex.exp (↑(2 * Real.pi * L x) * Complex.I)) →
      bruhatDirectionalDeriv bG (fun g ↦ (ψ g : ℂ)) 1 = (2 * Real.pi * L v : ℝ) * Complex.I := by
  have : LocallyCompactSpace a.val.1 := a.property.1.locallyCompactSpace
  let cover := elementaryCoverZeroHom (m := e.realDim) (n := e.torusDim) (r := e.latticeRank)
    (F := e.finiteFactor)
  have hCover : Continuous cover := elementaryCoverZeroHom_continuous_isOpenMap.1
  let β : Multiplicative ℝ →ₜ* a.quotient :=
    { toFun := fun s ↦ e.equiv.symm (Multiplicative.ofAdd (cover (s.toAdd • v)))
      map_one' := by
        change e.equiv.symm (Multiplicative.ofAdd (cover ((0 : ℝ) • v))) = 1
        rw [zero_smul, map_zero, ofAdd_zero, map_one]
      map_mul' := fun s t ↦ by
        change e.equiv.symm (Multiplicative.ofAdd (cover ((s.toAdd + t.toAdd) • v))) = _
        rw [add_smul, map_add, ofAdd_add, map_mul]
      continuous_toFun := e.equiv.symm.continuous.comp (continuous_ofAdd.comp
        (hCover.comp (continuous_toAdd.smul continuous_const))) }
  obtain ⟨b', hb'⟩ := characterSeries_flow_lift _ hNc β
  let bG : LCATopologicalLie G :=
    (⟨a.val.1.subtype, continuous_subtype_val⟩ : a.val.1 →ₜ* G).comp b'
  refine ⟨bG, fun χ₀ ψ hχψ L hL ↦ ?_⟩
  have hval (t : ℝ) : (ψ (1 * bG (Multiplicative.ofAdd t)) : ℂ) =
      Complex.exp (↑t * ((2 * Real.pi * L v : ℝ) * Complex.I)) := by
    rw [one_mul]
    have h1 : ψ (bG (Multiplicative.ofAdd t)) =
        χ₀ (e.equiv.symm (Multiplicative.ofAdd (cover (t • v)))) := by
      rw [show e.equiv.symm (Multiplicative.ofAdd (cover (t • v))) =
        β (Multiplicative.ofAdd t) from rfl, ← hb', hχψ]
      rfl
    rw [h1, hL (t • v), map_smul, smul_eq_mul]
    congr 1
    push_cast
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (↑t * ((2 * Real.pi * L v : ℝ) * Complex.I)))
      ((2 * Real.pi * L v : ℝ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((2 * Real.pi * L v : ℝ) * Complex.I))
        ((2 * Real.pi * L v : ℝ) * Complex.I) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        ((2 * Real.pi * L v : ℝ) * Complex.I)
    simpa using h1.cexp
  unfold bruhatDirectionalDeriv
  rw [funext hval]
  exact hd.deriv

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G]

/-- Paper: Theorem 10.4.3.5(2), p. 472 (a tool for the counter-test of #7406).
A series `∑ᵢ cᵢ ψᵢ` of characters that are all trivial on one good subgroup `k` is Bruhat
smooth when there is a size `Sᵢ` such that, along every one-parameter subgroup `b`, the
frequencies `bruhatDirectionalDeriv b ψᵢ 1` are at most `C_b (1 + |Sᵢ|)`, and the coefficients
satisfy `∑ᵢ ‖cᵢ‖ (1 + |Sᵢ|)^p < ∞` for every `p`.
Reconstruction: The paper does not state this. On the cover of an elementary presentation of a
structural quotient by `k`, the `i`-th term is `cᵢ κᵢ exp (2πi Lᵢ x)` with `|κᵢ| = 1`; the
coordinate flows of the cover lift to one-parameter subgroups of `G`, which bounds `‖Lᵢ‖` by a
constant times `1 + |Sᵢ|`, and the `p`-th derivatives of the terms are summable. -/
theorem isBruhatSmooth_tsum_character {ι : Type*} (k : Subgroup G) (hk : IsBruhatGoodSubgroup k)
    (ψ : ι → PontryaginDual G) (hψk : ∀ i, ∀ h ∈ k, ψ i h = 1) (c : ι → ℂ) (S : ι → ℝ)
    (hfreq : ∀ b : LCATopologicalLie G, ∃ C : ℝ, ∀ i,
      ‖bruhatDirectionalDeriv b (fun g ↦ (ψ i g : ℂ)) 1‖ ≤ C * (1 + |S i|))
    (hc : ∀ p : ℕ, Summable fun i ↦ ‖c i‖ * (1 + |S i|) ^ p) :
    IsBruhatSmooth (fun g ↦ ∑' i, c i * (ψ i g : ℂ)) := by
  intro p
  refine ⟨k, hk, fun h x ↦ ?_, fun a ha ↦ ?_⟩
  · refine tsum_congr fun i ↦ ?_
    rw [map_mul, hψk i h.val h.property, one_mul]
  -- descend the characters to the structural quotient
  let N := (OrderDual.ofDual a.val.2).comap a.val.1.subtype
  have hN (i : ι) : N ≤ ((ψ i).toMonoidHom.comp a.val.1.subtype).ker := by
    intro x hx
    have hxk : (x : G) ∈ k := ha ▸ hx
    exact MonoidHom.mem_ker.mpr (hψk i x hxk)
  let χ₀ (i : ι) : a.quotient →* Circle :=
    QuotientGroup.lift N ((ψ i).toMonoidHom.comp a.val.1.subtype) (hN i)
  have hχ₀ (i : ι) : Continuous (χ₀ i) := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    ((ψ i).continuous.comp continuous_subtype_val)
  refine ⟨fun x ↦ ∑' i, c i * (χ₀ i x : ℂ), fun x ↦ rfl, fun e z b ↦ ?_⟩
  choose Lc hLc0 hLc using fun i ↦ characterSeries_cover_phase (χ₀ i) (hχ₀ i) e
  let E := EuclideanSpace ℝ (Fin e.realDim) × EuclideanSpace ℝ (Fin e.torusDim)
  let cover := elementaryCoverZeroHom (m := e.realDim) (n := e.torusDim) (r := e.latticeRank)
    (F := e.finiteFactor)
  have hCover : Continuous cover := elementaryCoverZeroHom_continuous_isOpenMap.1
  -- the good subgroup inside the open subgroup is compact
  have hle : OrderDual.ofDual a.val.2 ≤ a.val.1 := a.property.2.2.2
  have : LocallyCompactSpace a.val.1 := a.property.1.locallyCompactSpace
  have hNc : IsCompact (N : Set a.val.1) := by
    rw [Subtype.isCompact_iff]
    have himg : (Subtype.val '' (N : Set a.val.1)) = (k : Set G) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ha ▸ hy
      · intro hx
        exact ⟨⟨x, hle (ha ▸ hx)⟩, ha ▸ hx, rfl⟩
    rw [himg]
    exact hk.isCompact
  -- the frequencies along the coordinate flows of the cover
  have hcoord (v : E) : ∃ C : ℝ, ∀ i, |Lc i v| ≤ C * (1 + |S i|) := by
    obtain ⟨bG, hbG⟩ := characterSeries_flow_freq a hNc e v
    obtain ⟨C, hC⟩ := hfreq bG
    refine ⟨C / (2 * Real.pi), fun i ↦ ?_⟩
    have h3 := hC i
    rw [hbG (χ₀ i) (ψ i) (fun x ↦ QuotientGroup.lift_mk _ _ _) (Lc i) (hLc0 i), norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  -- a bound on the linear phases through a basis
  let B := Module.finBasis ℝ E
  choose Cv hCv using fun j ↦ hcoord (B j)
  set K : ℝ := (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) *
    ‖B.equivFunL.toContinuousLinearMap‖ * ∑ j, |Cv j| with hK
  have hLn (i : ι) : ‖Lc i‖ ≤ K * (1 + |S i|) := by
    have hM : 0 ≤ (∑ j, |Cv j|) * (1 + |S i|) := by positivity
    have h := B.opNorm_le (u := Lc i) hM fun j ↦ by
      rw [Real.norm_eq_abs]
      refine (hCv j i).trans ?_
      have h1 : Cv j ≤ ∑ j, |Cv j| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦ |Cv j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [nsmul_eq_mul] at h
    rw [hK]
    linarith [h]
  -- the series on the fiber
  have hfun : (fun x : E ↦ ∑' i, c i *
      (χ₀ i (e.equiv.symm (Multiplicative.ofAdd (elementaryCover x z b))) : ℂ)) =
      fun x ↦ ∑' i,
        (c i * (χ₀ i (e.equiv.symm (Multiplicative.ofAdd (elementaryCover 0 z b))) : ℂ)) *
        Complex.exp (↑(2 * Real.pi * Lc i x) * Complex.I) := by
    funext x
    refine tsum_congr fun i ↦ ?_
    rw [hLc i x z b, mul_comm (Complex.exp _), ← mul_assoc]
  beta_reduce
  rw [hfun]
  exact characterSeries_contDiff_fiber c S _ (fun i ↦ Circle.norm_coe _) Lc K hLn hc p

end CharacterSeries

end RiemannMasullo
