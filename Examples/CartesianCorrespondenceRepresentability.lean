module

import HigherToposTheory.Chapter5.CartesianCorrespondenceRepresentability

/-! The identity projection of the standard interval has both of its literal
fibers, and its forward edge supplies a nondegenerate Cartesian component. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

namespace CartesianCorrespondenceRepresentabilityExamples

private abbrev interval : SSet.{0} := Δ[1]
private abbrev projection : interval ⟶ interval := 𝟙 interval

example : Nonempty (CartesianCorrespondenceRepresentation projection) :=
  nonempty_cartesianCorrespondenceRepresentation_of_isCartesianFibration projection
    (isCartesianFibration_of_isIso projection)

example (R : CartesianCorrespondenceRepresentation projection)
    (d : (correspondenceTargetFiber projection) _⦋0⦌) :
    ∃ (f : interval ⟶ interval), f ≫ projection = 𝟙 interval ∧
      f.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (correspondenceTargetInclusion projection).app (Opposite.op ⦋0⦌) d ∧
      IsCartesianEdge projection f := by
  let : InnerFibration projection := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact (isCartesianFibration_iff_exists_forward_cartesianEdge projection).1
    (isCartesianFibration_of_cartesianCorrespondenceRepresentation projection R) d

end CartesianCorrespondenceRepresentabilityExamples
