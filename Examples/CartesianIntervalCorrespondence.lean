module

import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.CartesianIntervalCorrespondence
open scoped Simplicial

namespace HigherToposTheory.CartesianIntervalCorrespondence.Examples

noncomputable section

private abbrev Source := (Δ[2] : SSet.{2})
private abbrev Target := (Δ[1] : SSet.{2})
private abbrev lastSide : Target ⟶ Source := stdSimplex.δ (0 : Fin 3)
private abbrev lastVertex : Target _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

-- The chosen cross edge for the last side of a triangle remembers its
-- actual image vertex and ends at the specified target-fiber vertex.
example :
    let edge := crossEdgeOver lastSide lastVertex
    IsCartesianEdge (totalOver lastSide).hom edge.left ∧
      (probeEquiv lastSide _ edge).base = SSet.const (stdSimplex.obj₀Equiv.symm 2) ∧
      edge.left ≫ (totalOver lastSide).hom = 𝟙 Target ∧
      stdSimplex.δ (0 : Fin 2) ≫ edge.left =
        SSet.const lastVertex ≫ (targetFiberIso lastSide).hom ≫ pullback.fst _ _ := by
  refine ⟨crossEdgeOver_isCartesian _ _, ?_, Over.w _, crossEdgeOver_atTarget _ _⟩
  rw [crossEdgeOver_base]
  congr 1

end

end HigherToposTheory.CartesianIntervalCorrespondence.Examples
