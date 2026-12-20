module

import HigherToposTheory

/-!
# A literal triangle for the walking retract's nonidentity idempotent
-/

open CategoryTheory SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (WalkingIdempotentEnd)

namespace HigherToposTheory

open WalkingRetract CoherentNerveBoundaryFillers

private abbrev walkingVertex : (IdemPlus : SSet.{0}) _⦋0⦌ := nerveEquiv.symm X

private def loop : (IdemPlus : SSet.{0}).Edge walkingVertex walkingVertex :=
  nerve.edgeMk e.{0}

set_option backward.isDefEq.respectTransparency false in
private theorem loop_ne_id : loop ≠ Edge.id (X := IdemPlus.{0}) walkingVertex := by
  intro h
  apply e_ne_id
  rw [← nerve.edgeMk_id] at h
  simpa only [loop, nerve.homEquiv_edgeMk] using congrArg nerve.homEquiv h

private def walkingTriangle : (Δ[2] : SSet.{0}) ⟶ IdemPlus :=
  SSet.yonedaEquiv.symm (idemChainE 2) ≫ idemToIdemPlus

set_option backward.isDefEq.respectTransparency false in
private theorem walkingTriangle_edge (i : Fin 3) :
    stdSimplex.δ i ≫ walkingTriangle = SSet.yonedaEquiv.symm loop.edge := by
  have hδ := (idem_mem_nonDegenerate_iff _).mp
    (idem_δ_mem_nonDegenerate i ((idem_mem_nonDegenerate_iff _).mpr
      (rfl : idemChainE.{0} 2 = idemChainE 2)))
  dsimp only [walkingTriangle]
  rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hδ]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let a := SingleObj.star (ULift.{0} WalkingIdempotentEnd)
  let f : a ⟶ a := ULift.up WalkingIdempotentEnd.idempotent
  have he : idemChainE.{0} 1 = ComposableArrows.mk₁ f := ComposableArrows.ext₁ rfl rfl rfl
  change (nerveMap idemInclusion).app (Opposite.op ⦋1⦌) (idemChainE 1) = ComposableArrows.mk₁ e.{0}
  rw [he, nerveMap_app_mk₁, idemInclusion_map_idempotent]

set_option backward.isDefEq.respectTransparency false in
example :
    ∃ s : (Δ[2] : SSet.{0}) ⟶ IdemPlus,
      (∀ i : Fin 3, stdSimplex.δ i ≫ s = SSet.yonedaEquiv.symm loop.edge) ∧
      loop ≠ Edge.id walkingVertex := by
  let b := (boundary.{0} 2).ι ≫ walkingTriangle
  let η := topologicalCoherentRealizationAdjunction.unit.app IdemPlus.{0}
  let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj IdemPlus.{0})
  let b' : (∂Δ[2] : SSet.{0}) ⟶ simplicialNerveFunctor.obj D := b ≫ η
  let t : NerveFillers b' := ⟨walkingTriangle ≫ η, (Category.assoc _ _ _).symm⟩
  let h := SSet.FundamentalGroupoid.homMk (coherentNerveTriangleEdge b' t)
  obtain ⟨s, hs, _, _, _⟩ := exists_triangle_with_coherentRealization_representative b h
  refine ⟨s, fun i ↦ ?_, loop_ne_id⟩
  rw [← boundary.ι_ι, Category.assoc, hs, ← Category.assoc, boundary.ι_ι]
  exact walkingTriangle_edge i

end HigherToposTheory
