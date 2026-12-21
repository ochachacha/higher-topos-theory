module

import HigherToposTheory.Chapter5.FiniteLoopIndObstruction
import Mathlib.Tactic.NormNum

/-! The same finite loop supports different rational division diagrams. -/

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

open FiniteLoopIndObstruction

private abbrev Q : FiniteLoopIndObstruction.Ab := AsSmall.up.obj (ModuleCat.of ℤ ℚ)

private noncomputable abbrev divide (n : ℕ) : Q ⟶ Q :=
  AsSmall.up.map (ModuleCat.ofHom (rationalDivision n))

example : rationalLoopVertex 2 ≠ rationalLoopVertex 3 := by
  intro h
  rw [rationalLoopVertex_eq, rationalLoopVertex_eq] at h
  have hDiagram := (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab)).injective h
  have hEdge := congrArg
    (fun f : (loop : SSet.{1}) ⟶ nerve FiniteLoopIndObstruction.Ab ↦ loopEdge ≫ f) hDiagram
  rw [loopEdge_loopDiagram, loopEdge_loopDiagram] at hEdge
  have hArrow : Arrow.mk (divide 2) = Arrow.mk (divide 3) :=
    congrArg ComposableArrows.arrowEquiv ((SSet.yonedaEquiv
      (X := nerve FiniteLoopIndObstruction.Ab) (n := ⦋1⦌)).symm.injective hEdge)
  have hMap : divide 2 = divide 3 := (Arrow.mk_inj Q Q).1 hArrow
  have hValue := congrArg (fun f : Q ⟶ Q ↦ f.down.hom (6 : ℚ)) hMap
  change rationalDivision 2 (6 : ℚ) = rationalDivision 3 (6 : ℚ) at hValue
  norm_num [rationalDivision_apply] at hValue

end HigherToposTheory.Examples
