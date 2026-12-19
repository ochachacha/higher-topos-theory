module

import HigherToposTheory.Chapter5.CartesianIntervalMappingCriterion

/-! The forward edge of the walking arrow over the identity projection satisfies
HTT Lemma 5.2.2.10. -/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace CartesianIntervalMappingCriterionExamples

private def forward : SSet.Edge ((SSet.stdSimplex.obj₀Equiv.{u} (n := 1)).symm 0)
    (SSet.stdSimplex.obj₀Equiv.symm 1) :=
  SSet.Edge.mk (SSet.stdSimplex.edge 1 0 1 (by decide)) (by
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl) (by
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl)

private theorem forward_over_identity :
    SSet.yonedaEquiv.symm forward.{u}.edge ≫ 𝟙 _ = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [Category.comp_id]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> rfl

example : IsIso (toKanHomotopyCategory.map
    (rightMappingSpacePostcompose (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) forward)) := by
  let p := 𝟙 (Δ[1] : SSet.{u})
  let : SSet.InnerFibration p := ⟨SSet.innerFibrations.of_isIso p⟩
  have h := isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose p forward forward_over_identity
  dsimp only at h
  exact h.1 (isCartesianEdge_of_isIso p _) _ rfl

end CartesianIntervalMappingCriterionExamples
