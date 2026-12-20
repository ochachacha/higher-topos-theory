module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.PresheafYonedaSelfKan
public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

open PresheafAmbient

/-- A colimit-preserving functor on the original presheaves admits a right
adjoint, with local smallness in the fixed original space-value universe. -/
theorem exists_rightAdjoint_originalPresheafFunctor
    (A : SSet.{u}) [A.Quasicategory] {D : SSet.{max (u+1) w}} [D.Quasicategory]
    (F : PresheafAmbient.presheaves.{u,w} A ⟶ D)
    (hD : ∀ x z : D _⦋0⦌, IsEssentiallySmallSpace.{u} (HigherToposTheory.rightMappingSpace x z))
    (hF : PreservesSmallColimits.{u} F) :
    ∃ G : D ⟶ PresheafAmbient.presheaves.{u,w} A, IsQuasicategoryLeftAdjoint F G := by
  apply (exists_rightAdjoint_iff_pullback_preservesRepresentability F).2
  apply (preservesRepresentableRightFibrations_iff_pointOvercategories F).2
  intro d
  let s : (Δ[0] : SSet.{max (u+1) w}) ⟶ D := SSet.const d
  let p := simplicialOvercategoryProjection s
  refine ⟨(isRightFibration_iff_rightFibrations _).2 (rightFibrations.of_isPullback
    (IsPullback.of_hasPullback p F) ((isRightFibration_iff_rightFibrations p).1
      (isRightFibration_simplicialOvercategoryProjection s))), ?_⟩
  change ∃ t : (PointwiseKanExtension.relativeLink F (SSet.const d)).obj (op ⦋0⦌), IsFinal _ t
  rw [← SSet.yonedaEquiv_symm_zero d]
  exact exists_final_originalPresheafComma A F d hD hF

/-- The existence and unit clauses for the original presheaf functor give
the printed self left Kan extension for the adjunction just constructed. -/
theorem exists_rightAdjoint_and_selfLeftKan_originalPresheafFunctor
    (A : SSet.{u}) [A.Quasicategory] {D : SSet.{max (u+1) w}} [D.Quasicategory]
    (F : PresheafAmbient.presheaves.{u,w} A ⟶ D)
    (hD : ∀ x z : D _⦋0⦌, IsEssentiallySmallSpace.{u} (HigherToposTheory.rightMappingSpace x z))
    (hF : PreservesSmallColimits.{u} F) :
    ∃ (G : D ⟶ PresheafAmbient.presheaves.{u,w} A) (η : AdjunctionUnitTransformation F G),
      η.IsUnit ∧ (presheafYonedaUnitExtension A η).IsLeftKan := by
  obtain ⟨G, hG⟩ := exists_rightAdjoint_originalPresheafFunctor A F hD hF
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 hG
  exact ⟨G, η, hη, isLeftKan_presheafYonedaUnitExtension A hF hη⟩

end HigherToposTheory
