module

import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModel
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Strict inversion in an ordinary category

Take the trivial model on sets with the Cartesian product. Invert the
enriched arrow from the second object of the walking isomorphism to the
first, and check the original restricted classifier and pushout leg.
-/

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace TrivialExcellentModelExamples

attribute [local instance] enrichedCategory

noncomputable section

private abbrev V := Type
local instance : ModelCategory V := trivialModelStructure V
local instance : (weakEquivalences V).IsMonoidal := trivialModel_weakEquivalences_isMonoidal

private abbrev twoObjects : EnrichedCat.{0,1,0} V := walkingIsomorphism V

private def swap : twoObjects ⟶ twoObjects where
  obj
    | .source => .target
    | .target => .source
  map _ _ := 𝟙 _
  map_id _ := Category.id_comp _
  map_comp _ _ _ := isTerminalTensorUnit.hom_ext _ _

private abbrev forward := walkingArrowToIsomorphism V
private abbrev reversed := forward ≫ swap

private instance : IsIso (localizedClassifiedEdge reversed) := by
  rw [localizedClassifiedEdge_comp]
  let : IsIso (localizedClassifiedEdge forward) :=
    isIso_localizedClassifiedEdge_walkingArrowToIsomorphism (V := V)
  exact (forgetHo swap).map_isIso (localizedClassifiedEdge forward)

private instance : IsIso (strictClassifiedEdge reversed) :=
  isIso_strictClassifiedEdge_of_localized reversed

local instance : IsLocallyPresentable.{0} (EnrichedCat.{0,1,0} V) :=
  EnrichedCocompleteness.locallyPresentable

example :
    reversed.obj WalkingArrow.Obj.source = forward.obj WalkingArrow.Obj.target ∧
    reversed.obj WalkingArrow.Obj.target = forward.obj WalkingArrow.Obj.source ∧
    reversed.obj WalkingArrow.Obj.source ≠ reversed.obj WalkingArrow.Obj.target ∧
    forward ≫ extendStrictIsomorphism reversed = reversed ∧
    IsIso (pushout.inr forward reversed) := by
  refine ⟨rfl, rfl, ?_, walkingArrowToIsomorphism_extendStrictIsomorphism reversed,
    isIso_pushoutInr_walkingArrowToIsomorphism reversed⟩
  intro h
  change WalkingIsomorphismObject.target = WalkingIsomorphismObject.source at h
  cases h

end

end TrivialExcellentModelExamples
