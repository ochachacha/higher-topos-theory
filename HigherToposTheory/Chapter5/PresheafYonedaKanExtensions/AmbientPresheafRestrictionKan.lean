module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.KanTargetRestriction
public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.AdjunctionAmbientLift
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

open PresheafAmbient

set_option backward.isDefEq.respectTransparency false in
/-- The corrected composite in HTT 5.2.6.7 with its actual Yoneda restriction
and an independent common ambient for the target. -/
theorem exists_ambientRestriction_leftKanExtension
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B)
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (H : PresheafAmbient.presheaves.{u,w} A ⟶ X)
    (hH : PresheafAmbient.PreservesSmallColimits.{u} H) :
    ∃ e : LeftExtension (ambientLift.{u,w}.map ((SSet.uliftFunctor.{u+1,u}).map f))
        (yoneda.{u,w} A ≫ H),
      e.target = yoneda.{u,w} B ≫ ambientLift.{u,w}.map (presheaves.restrict f) ≫ H ∧ e.IsLeftKan := by
  let L := ambientLift.{u,w}
  let : (L.obj (presheaves A)).Quasicategory := PresheafAmbient.presheaves_quasicategory A
  let : (L.obj (presheaves B)).Quasicategory := PresheafAmbient.presheaves_quasicategory B
  let F := L.map (presheaves.pushforward f)
  let G := L.map (presheaves.restrict f)
  have hFG : IsQuasicategoryLeftAdjoint F G :=
    AdjunctionAmbientLift.isQuasicategoryLeftAdjoint_ulift.{u+1,w} (presheaves.pushforward_isLeftAdjoint f)
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 hFG
  have hSquare := AdjunctionAmbientLift.areHomotopic_ulift.{u+1,w} (printedYonedaSquare_for_restrictionKan f)
  rw [Functor.map_comp, Functor.map_comp] at hSquare
  exact exists_leftKanExtension_of_fullImages hη (yoneda.{u,w} A) (yoneda.{u,w} B)
    (L.map ((SSet.uliftFunctor.{u+1,u}).map f)) (categoricalEquivalences_yonedaCorestriction A)
    (categoricalEquivalences_yonedaCorestriction B) hSquare H
    (isPointwiseLeftKan_of_preservesSmallColimits A hH)


end HigherToposTheory
