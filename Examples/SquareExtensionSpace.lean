module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.SquareExtensionSpace
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Opposite SimplexCategory SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace SquareExtensionSpace

/-- A nonidentity tetrahedron into a standard simplex. -/
def tetrahedron : (Δ[3] : SSet.{0}) ⟶ Δ[4] :=
  stdSimplex.δ 1

/-- The square obtained by restricting the original tetrahedron. -/
def boundaryDiagram : (squareExtensionBoundary : SSet.{0}) ⟶ Δ[4] :=
  squareExtensionBoundary.ι ≫ tetrahedron

/-- The two triangles of the original square have different middle vertices. -/
theorem boundaryDiagram_distinct :
    SimplicialSquareGluing.triangle10 ≫ squareExtensionBoundaryIso.hom ≫ boundaryDiagram ≠
      SimplicialSquareGluing.triangle01 ≫ squareExtensionBoundaryIso.hom ≫ boundaryDiagram := by
  rw [boundaryDiagram, triangle10_squareExtensionBoundaryIso_assoc,
    triangle01_squareExtensionBoundaryIso_assoc]
  intro h
  have h' := congrArg (fun f : (Δ[2] : SSet.{0}) ⟶ Δ[4] ↦
    SSet.yonedaEquiv f (1 : Fin 3)) h
  exact (by decide : (2 : Fin 5) ≠ 3) h'

/-- The chosen tetrahedron defines an extension of the fixed nonconstant square. -/
def originalExtension : (Δ[0] : SSet.{0}) ⟶ squareExtensionFiber boundaryDiagram :=
  (squareExtensionFiberHomEquiv boundaryDiagram).symm
    ⟨fst (Δ[3] : SSet.{0}) Δ[0] ≫ tetrahedron, by
      simp only [whiskerRight_fst_assoc, boundaryDiagram]⟩

/-- Passing through the original iterated-slice mapping space recovers the
chosen nonidentity tetrahedron. -/
theorem comparison_recovers_tetrahedron :
    (squareExtensionFiberHomEquiv boundaryDiagram
      (originalExtension ≫ squareExtensionFiberToMappingSpace boundaryDiagram ≫
        squareMappingSpaceToExtensionFiber boundaryDiagram)).val =
      fst (Δ[3] : SSet.{0}) Δ[0] ≫ tetrahedron := by
  let i := squareExtensionBoundary.ι ▷ (Δ[0] : SSet.{0})
  have hi : Function.Surjective (i.app (op ⦋0⦌)) := by
    rintro ⟨x, y⟩
    obtain ⟨x', hx'⟩ := squareExtensionBoundary_surjective_vertices x
    exact ⟨⟨x', y⟩, Prod.ext hx' rfl⟩
  apply stdSimplex_hom_ext_of_surjective_vertices i hi
  exact ((squareExtensionFiberHomEquiv boundaryDiagram _).property).trans
    (show i ≫ (fst (Δ[3] : SSet.{0}) Δ[0] ≫ tetrahedron) = _ by
      simp only [i, whiskerRight_fst_assoc, boundaryDiagram]).symm

end SquareExtensionSpace
