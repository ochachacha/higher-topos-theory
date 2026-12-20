module

import HigherToposTheory.Chapter5.IndEquivalenceCriterion
import HigherToposTheory.Chapter4.FiniteColimits
import Examples.CompactYonedaInInd

/-!
# Original maps for the Ind equivalence criterion

The inclusion takes the actual Ind-Yoneda walking arrow to the printed
Yoneda diagram. Evaluation at its target distinguishes its two vertices.
The witness checks the images of the supplied cone and the maps on right
mapping spaces at both ends of the diagram.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.IndEquivalenceCriterion

noncomputable section

open CompactYonedaInInd (ArrowShape I κ diagram endpoint evaluation evaluated)

private local instance : ArrowShape.Quasicategory :=
  (isKappaFiltered_stdSimplexOne.{0, 1} Cardinal.isRegular_aleph0).quasicategory

private abbrev inclusion := (indObjects ArrowShape κ).ι

theorem walkingArrow_originalIndMaps :
    diagram ≫ inclusion = (uliftStdIso.{0, 1} ⦋1⦌).inv ≫ printedYonedaEmbedding ArrowShape ∧
    IsEmpty ((evaluated 0) _⦋0⦌) ∧ Nonempty ((evaluated 1) _⦋0⦌) ∧
    (∀ a b : Fin 2, simplicialGeometricWeakEquivalences (rightMappingSpaceMap inclusion
      (printedIndYonedaVertex Cardinal.isRegular_aleph0 (endpoint a))
      (printedIndYonedaVertex Cardinal.isRegular_aleph0 (endpoint b)))) ∧
    ∃ c : simplicialRightCone I ⟶ (indObjects ArrowShape κ : SSet.{1}),
      simplicialRightConeDiagram.app I ≫ c = diagram ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ inclusion) := by
  obtain ⟨hd, h₀, h₁, c, hcbase, hc, _, _⟩ := CompactYonedaInInd.compactYonedaWalkingArrow
  have hI : IsKappaFiltered I κ :=
    (isKappaFiltered_iff_shared _ _).2 (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  let : FunctorToTypes.Small.{0} I := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  refine ⟨hd, h₀, h₁, ?_, c, hcbase, hc, isColimitDiagram_indObjects_inclusion hI c hc⟩
  intro a b
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap inclusion).1
      (isFullyFaithful_fullSubcategory_ι _) _ _)

/-- With the supplied density presentations, the criterion checks
generation for the original walking-arrow Yoneda map. -/
theorem walkingArrow_yoneda_generates
    (hPres : ∀ x : (indObjects ArrowShape κ : SSet.{1}) _⦋0⦌,
      HasIndYonedaPresentation Cardinal.isRegular_aleph0 x) :
    GeneratesUnderSmallKappaFilteredColimits.{0, 1, 1}
      (printedIndYoneda ArrowShape (κ := κ) Cardinal.isRegular_aleph0) κ := by
  let D := (indObjects ArrowShape κ : SSet.{1})
  have hF : PreservesSmallKappaFilteredColimits.{0, 1, 1} (𝟙 D) κ := by
    intro I hsmall hI c hc
    exact (congrArg (fun t : simplicialRightCone I ⟶ D ↦ IsColimitDiagram t)
      (Category.comp_id c)).mpr hc
  have h := printedInd_equivalenceCriterion_of_presentations (κ := κ) Cardinal.isRegular_aleph0 (𝟙 D)
    (admitsSmallKappaFilteredColimits_ind κ) hF hPres
  exact (congrArg (fun f ↦ GeneratesUnderSmallKappaFilteredColimits.{0, 1, 1} f κ)
    (Category.comp_id (printedIndYoneda ArrowShape (κ := κ) Cardinal.isRegular_aleph0))).mp
      (h.2.1 (SimplicialMap.IsCategoricalEquivalence.id D)).2.2

end

end HigherToposTheory.Examples.IndEquivalenceCriterion
