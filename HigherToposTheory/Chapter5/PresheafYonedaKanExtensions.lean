module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.RightAdjointOriginalPresheaves
public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.ExplicitPresheafValueLift
public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.LiteralRestrictedYonedaValues
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.RestrictedYonedaIdentification
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.RawLiteralYonedaLift

public section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

open PresheafAmbient

noncomputable section

/-- **HTT Corollary 5.2.6.5.** The original small-colimit preserving presheaf
functor has a right adjoint. Enlarging the Kan values of the right adjoint
recovers the original composite of the larger Yoneda and restriction functors.
The same adjunction unit exhibits the composite with the original left adjoint
as the left Kan extension of the given Yoneda restriction along itself. -/
theorem exists_rightAdjoint_literalRestrictedYoneda_and_selfLeftKan
    (A : SSet.{u}) [A.Quasicategory] {D : SSet.{max (u+1) w}} [D.Quasicategory]
    (F : PresheafAmbient.presheaves.{u,w} A ⟶ D)
    (hD : ∀ x z : D _⦋0⦌, IsEssentiallySmallSpace.{u} (HigherToposTheory.rightMappingSpace x z))
    (hF : PreservesSmallColimits.{u} F) :
    ∃ (G : D ⟶ PresheafAmbient.presheaves.{u,w} A) (η : AdjunctionUnitTransformation F G),
      AreHomotopic (RefineAmbient.{max (u+1) w}.map G ≫ (refinementIso.{u,w} (printedPresheaves A)).hom ≫
          presheafValueUniverseLift.{u,w} A)
        (largeRestrictedYoneda (yoneda.{u,w} A ≫ F)) ∧
      η.IsUnit ∧ (presheafYonedaUnitExtension A η).IsLeftKan := by
  obtain ⟨G, hG⟩ := exists_rightAdjoint_originalPresheafFunctor A F hD hF
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 hG
  exact ⟨G, η, areHomotopic_restrictedYoneda_of_adjoint A hG (presheafValueUniverseLift A)
    (preservesSmallColimits_presheafValueUniverseLift A) (areHomotopic_yoneda_valueUniverseLift A),
    hη, isLeftKan_presheafYonedaUnitExtension A hF hη⟩

end

end HigherToposTheory
