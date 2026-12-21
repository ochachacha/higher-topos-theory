module

public import HigherToposTheory.Chapter5.AbelianGroupZeroTruncatedSpaces
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
import all HigherToposTheory.Chapter5.AbelianGroupZeroTruncatedSpaces
import all HigherToposTheory.Chapter2.CoherentNerveEdge

/-!
# Coherence of the abelian-group generator comparison

The evaluated printed and discrete restricted Yoneda diagrams land in the full
subcategory of zero-truncated spaces. The comparison uses the actual maps between
their Kan values, including the contravariance of the first generator variable.
-/

public section

open CategoryTheory Opposite SSet CartesianMonoidalCategory MonoidalClosed
open EnrichedCategory EnrichedOrdinaryCategory
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.AbelianGroupInfinityIndComparison

noncomputable section

abbrev GeneratorDiagramDomain : SSet.{1} :=
  (SSet.uliftFunctor.{1, 0}).obj base.op ⊗ (SSet.uliftFunctor.{1, 0}).obj base


/-- The full evaluated printed generator diagram, with codomain restricted to
zero-truncated spaces. -/
def printedGeneratorZeroTruncated : GeneratorDiagramDomain ⟶ (zeroTruncatedSpaces.{0} : SSet.{1}) :=
  Subcomplex.lift (uncurry (printedYonedaEmbedding base))
    (range_le_fullSubcategory_of_vertices zeroTruncatedSpace _
    printedGeneratorEvaluation_zeroTruncated)

/-- The full evaluated restricted Yoneda diagram with the same codomain restriction. -/
def restrictedGeneratorZeroTruncated : GeneratorDiagramDomain ⟶ (zeroTruncatedSpaces.{0} : SSet.{1}) :=
  Subcomplex.lift (uncurry (inclusionNerve ≫ discreteRestrictedYoneda))
    (range_le_fullSubcategory_of_vertices zeroTruncatedSpace _
    restrictedGeneratorEvaluation_zeroTruncated)

@[reassoc (attr := simp)]
theorem printedGeneratorZeroTruncated_ι :
    printedGeneratorZeroTruncated ≫ zeroTruncatedSpaces.ι =
      uncurry (printedYonedaEmbedding base) := by
  unfold printedGeneratorZeroTruncated
  exact Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem restrictedGeneratorZeroTruncated_ι :
    restrictedGeneratorZeroTruncated ≫ zeroTruncatedSpaces.ι =
      uncurry (inclusionNerve ≫ discreteRestrictedYoneda) := by
  unfold restrictedGeneratorZeroTruncated
  exact Subcomplex.lift_ι _ _

end

end HigherToposTheory.AbelianGroupInfinityIndComparison
