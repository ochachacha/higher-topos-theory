module

import HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

/-!
The compact Yoneda image of the walking arrow has a morphism in the original
direction. The reverse hom is empty, so the two endpoint images stay
inequivalent in the compact target.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactIndIdempotentCompletion

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev I : SSet.{1} := Δ[1]
private abbrev κ := Cardinal.aleph0.{1}
private instance : A.Quasicategory :=
  (isKappaFiltered_stdSimplexOne.{0,1} Cardinal.isRegular_aleph0).quasicategory

private def y : I ⟶ (compactIndObjects A κ : SSet.{1}) :=
  (uliftStdIso.{0,1} ⦋1⦌).inv ≫ printedCompactIndYoneda A Cardinal.isRegular_aleph0

private abbrev a (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev Ya (i : Fin 2) := HomotopyCategory.mk (y.app (op ⦋0⦌) (a i))

example : Nonempty (Ya 0 ⟶ Ya 1) ∧ IsEmpty (Ya 1 ⟶ Ya 0) := by
  have hY := printedCompactIndYoneda_isIdempotentCompletion_and_essentiallySmall
    A Cardinal.isRegular_aleph0
  have hf : SimplicialMap.IsFullyFaithful y :=
    ((SimplicialMap.precomp_geometricEquivalence_iff (uliftStdIso.{0,1} ⦋1⦌).inv
      (printedCompactIndYoneda A Cardinal.isRegular_aleph0)
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1).2 hY.1.isFullyFaithful
  obtain ⟨h⟩ := hf.ordinary
  constructor
  · obtain ⟨v⟩ := (nonempty_rightMappingSpace_stdSimplex_vertices_iff.{1} (0 : Fin 2) 1).2 (by decide)
    exact ⟨(mapHomotopyCategory y).map (HomotopyCategory.homMk
      (rightMappingSpaceVertexEquiv (a 0) (a 1) v))⟩
  · refine ⟨fun g ↦ ?_⟩
    have f : HomotopyCategory.mk (a 1) ⟶ HomotopyCategory.mk (a 0) := h.preimage g
    let : I.Quasicategory := (isKappaFiltered_stdSimplexOne.{1,1} Cardinal.isRegular_aleph0).quasicategory
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f
    exact (by decide : ¬ (1 : Fin 2) ≤ 0)
      ((nonempty_rightMappingSpace_stdSimplex_vertices_iff.{1} (1 : Fin 2) 0).1
        ⟨(rightMappingSpaceVertexEquiv (a 1) (a 0)).symm e⟩)

end

end HigherToposTheory.Examples.CompactIndIdempotentCompletion
