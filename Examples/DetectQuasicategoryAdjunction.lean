module

import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace DetectQuasicategoryAdjunctionExamples

/-- An arbitrary enriched right adjoint of the actual homotopy functor is
equivalent to the existence of a simplicial right adjoint with a universal unit. -/
example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    (∃ G : EnrichedFunctor SimplicialGeometricHomotopyCategory
        (SimplicialMap.homotopyEnrichment D) (SimplicialMap.homotopyEnrichment C),
      Nonempty (HomotopyEnrichedAdjunction (SimplicialMap.homotopyEnrichedFunctor f) G)) ↔
      ∃ (g : D ⟶ C) (η : AdjunctionUnitTransformation f g), η.IsUnit := by
  constructor
  · rintro ⟨G, ⟨adj⟩⟩
    obtain ⟨g, hg⟩ := exists_quasicategoryRightAdjoint_of_homotopyEnrichedAdjunction f adj
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hg
    exact ⟨g, η, hη⟩
  · rintro ⟨g, η, hη⟩
    have adj := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2 ⟨η, hη⟩
    exact ⟨SimplicialMap.homotopyEnrichedFunctor g, adj.nonempty_homotopyEnrichedAdjunction⟩

end DetectQuasicategoryAdjunctionExamples
