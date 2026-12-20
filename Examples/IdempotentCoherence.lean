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
example : loop ≠ Edge.id (X := IdemPlus.{0}) walkingVertex ∧
    HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint (C := IdemPlus.{0}) (x := walkingVertex) loop) := by
  constructor
  · intro h
    apply e_ne_id
    rw [← nerve.edgeMk_id] at h
    have h' := congrArg nerve.homEquiv h
    simpa only [loop, nerve.homEquiv_edgeMk] using h'
  · apply hasCoherentIdempotentTriangle_of_idem_extension
    refine ⟨idemToIdemPlus, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let a := SingleObj.star (ULift.{0} WalkingIdempotentEnd)
    let f : a ⟶ a := ULift.up WalkingIdempotentEnd.idempotent
    have h : idemChainE.{0} 1 = ComposableArrows.mk₁ f := ComposableArrows.ext₁ rfl rfl rfl
    change (nerveMap idemInclusion).app (Opposite.op ⦋1⦌) (idemChainE 1) = ComposableArrows.mk₁ e.{0}
    rw [h, nerveMap_app_mk₁, idemInclusion_map_idempotent]

end HigherToposTheory.Examples
