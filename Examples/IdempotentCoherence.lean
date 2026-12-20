module

import HigherToposTheory.Chapter4.IdempotentCoherence

/-!
# The coherent isomorphism for the walking retract's nonidentity idempotent
-/

open CategoryTheory SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (Idem WalkingIdempotentEnd)

namespace HigherToposTheory.Examples

open WalkingRetract

private abbrev walkingVertex : (IdemPlus : SSet.{0}) _⦋0⦌ := nerveEquiv.symm X

private def loop : (IdemPlus : SSet.{0}).Edge walkingVertex walkingVertex :=
  nerve.edgeMk e.{0}

set_option backward.isDefEq.respectTransparency false in
private theorem loop_ne_id : loop ≠ Edge.id (X := IdemPlus.{0}) walkingVertex := by
  intro h
  apply e_ne_id
  rw [← nerve.edgeMk_id] at h
  have h' := congrArg nerve.homEquiv h
  simpa only [loop, nerve.homEquiv_edgeMk] using h'

set_option backward.isDefEq.respectTransparency false in
example : loop ≠ Edge.id (X := IdemPlus.{0}) walkingVertex ∧
    HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint (C := IdemPlus.{0}) (x := walkingVertex) loop) := by
  constructor
  · exact loop_ne_id
  · apply hasCoherentIdempotentTriangle_of_idem_extension
    refine ⟨idemToIdemPlus, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let a := SingleObj.star (ULift.{0} WalkingIdempotentEnd)
    let f : a ⟶ a := ULift.up WalkingIdempotentEnd.idempotent
    have h : idemChainE.{0} 1 = ComposableArrows.mk₁ f := ComposableArrows.ext₁ rfl rfl rfl
    change (nerveMap idemInclusion).app (Opposite.op ⦋1⦌) (idemChainE 1) = ComposableArrows.mk₁ e.{0}
    rw [h, nerveMap_app_mk₁, idemInclusion_map_idempotent]

private def walkingTetrahedron : (Δ[3] : SSet.{0}) ⟶ IdemPlus :=
  SSet.yonedaEquiv.symm (idemChainE 3) ≫ idemToIdemPlus

set_option backward.isDefEq.respectTransparency false in
/-- The actual boundary of the walking retract's idempotent tetrahedron has
a nonidentity edge and gives a commuting endpoint square. -/
example :
    let b := (SSet.boundary.{0} 3).ι ≫ walkingTetrahedron
    (stdSimplex.δ 2 ≫ boundary.ι 3 ≫ b = SSet.yonedaEquiv.symm loop.edge) ∧
      loop ≠ Edge.id walkingVertex ∧
      CoherentNerveTetrahedronCommutes
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj IdemPlus.{0}))
        (b ≫ topologicalCoherentRealizationAdjunction.unit.app IdemPlus.{0}) := by
  let b := (SSet.boundary.{0} 3).ι ≫ walkingTetrahedron
  refine ⟨?_, loop_ne_id, (exists_tetrahedron_iff_coherentNerveTetrahedronCommutes b).mp
    ⟨walkingTetrahedron, rfl⟩⟩
  have hδ {n : ℕ} (i : Fin (n + 2)) : (Idem : SSet.{0}).δ i (idemChainE (n + 1)) = idemChainE n :=
    (idem_mem_nonDegenerate_iff _).mp
      (idem_δ_mem_nonDegenerate i ((idem_mem_nonDegenerate_iff _).mpr rfl))
  dsimp only [b, walkingTetrahedron]
  rw [← Category.assoc (boundary.ι 3), boundary.ι_ι, ← Category.assoc (stdSimplex.δ 3),
    stdSimplex.δ_comp_yonedaEquiv_symm, hδ,
    ← Category.assoc (stdSimplex.δ 2), stdSimplex.δ_comp_yonedaEquiv_symm, hδ]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let a := SingleObj.star (ULift.{0} WalkingIdempotentEnd)
  let f : a ⟶ a := ULift.up WalkingIdempotentEnd.idempotent
  have h : idemChainE.{0} 1 = ComposableArrows.mk₁ f := ComposableArrows.ext₁ rfl rfl rfl
  change (nerveMap idemInclusion).app (Opposite.op ⦋1⦌) (idemChainE 1) = ComposableArrows.mk₁ e.{0}
  rw [h, nerveMap_app_mk₁, idemInclusion_map_idempotent]

end HigherToposTheory.Examples
