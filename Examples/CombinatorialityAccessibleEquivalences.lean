module

import HigherToposTheory.Chapter1.CombinatorialityAccessibleEquivalences
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory MorphismProperty HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheoryExamples

/-- Use the boundary and horn sets in the Kan–Quillen model structure to obtain
accessibility, then recover a small generating set whose right lifting class
is the original class of Kan fibrations and whose weak saturation contains the
inner horn inclusion `Λ[2, 1] ⟶ Δ[2]`. -/
example :
    letI := kanQuillenModelCategory.{0}
    ∃ (J : MorphismProperty SSet.{0}) (_ : IsSmall.{0} J),
      J.rlp = fibrations SSet.{0} ∧ weakSaturation.{0} J (horn 2 (1 : Fin 3)).ι := by
  let := kanQuillenModelCategory.{0}
  let : IsLocallyPresentable.{0} SSet.{0} :=
    ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, inferInstance⟩
  let : IsSmall.{0} modelCategoryQuillen.I.{0} := isSmall_ofHoms _
  have hI : cofibrations SSet.{0} = weakSaturation.{0} modelCategoryQuillen.I := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, boundary_rlp_llp_eq_monomorphisms]
    rfl
  have hHorns : trivialCofibrations SSet.{0} = weakSaturation.{0} modelCategoryQuillen.J := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, ← fibrations_llp]
    rfl
  have hCriterion := combinatoriality_iff_accessible_weakEquivalences modelCategoryQuillen.I hI
  have hAccessible := hCriterion.mp ⟨modelCategoryQuillen.J, inferInstance, hHorns⟩
  obtain ⟨J, hSmall, hJ⟩ := hCriterion.mpr hAccessible
  refine ⟨J, hSmall, ?_, ?_⟩
  · rw [← rlp_weakSaturation, ← hJ, trivialCofibrations_rlp]
  · rw [← hJ, hHorns]
    exact le_weakSaturation _ _ (modelCategoryQuillen.horn_ι_mem_J 2 (1 : Fin 3))

end HigherToposTheoryExamples
