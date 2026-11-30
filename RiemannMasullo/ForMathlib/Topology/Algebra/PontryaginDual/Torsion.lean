module

public import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Separation.Connected

/-! # Characters of a compact totally disconnected group have finite order -/

@[expose] public section

open Real

namespace RiemannMasullo

/-- On a compact totally disconnected group every continuous homomorphism to the circle has
finite order: some positive power of it is trivial. The preimage of the open arc `|arg z| < π/2`
contains an open normal subgroup, on which the homomorphism is trivial (the arc contains no
nontrivial subgroup of the circle); an open subgroup of a compact group has finite index `n`, and
every `n`-th power lies in it.

The homomorphism is a bare function with `map_mul`, so that the lemma applies to a character of
a subgroup whose monoid structure is found by a different instance path than its group
structure. -/
theorem exists_pow_eq_one_of_totallyDisconnectedSpace {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (ψ : G → Circle) (hψ : Continuous ψ) (hmul : ∀ x y, ψ (x * y) = ψ x * ψ y) :
    ∃ n : ℕ, 0 < n ∧ ∀ g, ψ g ^ n = 1 := by
  let f : G →* Circle :=
    { toFun := ψ
      map_one' := by
        have h := hmul 1 1
        rw [one_mul] at h
        exact (mul_eq_left.mp h.symm)
      map_mul' := hmul }
  have : T2Space G := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  have hU : IsOpen (ψ ⁻¹' Circle.centeredArc (π / 2)) :=
    (Circle.isOpen_centeredArc (π / 2)).preimage hψ
  have h1 : (1 : G) ∈ ψ ⁻¹' Circle.centeredArc (π / 2) := by
    rw [Set.mem_preimage, show ψ 1 = 1 from map_one f,
      Circle.mem_centeredArc (by linarith [pi_pos])]
    simp [pi_pos]
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  have hker (h : G) (hh : h ∈ H.toSubgroup) : ψ h = 1 :=
    Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ by
      rw [show ψ h ^ n = ψ (h ^ n) from (map_pow f h n).symm]
      exact hH (H.toSubgroup.pow_mem hh n)
  have : Finite (G ⧸ H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen H.toSubgroup H.toOpenSubgroup.isOpen
  refine ⟨H.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun g ↦ ?_⟩
  rw [show ψ g ^ H.toSubgroup.index = ψ (g ^ H.toSubgroup.index) from (map_pow f g _).symm]
  exact hker _ (H.toSubgroup.pow_index_mem g)

end RiemannMasullo
