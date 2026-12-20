module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.AmbientPresheafRestrictionKan
public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.RightAdjointOriginalPresheaves
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.PresheafYonedaSelfKan
public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.LeftKanUniqueness
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.LeftKanUniqueness
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w v

namespace HigherToposTheory

open PresheafAmbient

noncomputable section

abbrev RefineAmbient := SSet.uliftFunctor.{v+1,v}
abbrev SmallBase (A : SSet.{u}) :=
  ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj A)

def refinementIso (X : SSet.{u+1}) :
    RefineAmbient.{max (u+1) w}.obj (ambientLift.{u,w}.obj X) ≅
      ambientLift.{u,max (u+1) w + 1}.obj X :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun z ↦ ⟨z.down.down⟩
      invFun := fun z ↦ ⟨⟨z.down⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem refinementIso_naturality {X Y : SSet.{u+1}} (f : X ⟶ Y) :
    RefineAmbient.{max (u+1) w}.map (ambientLift.{u,w}.map f) ≫ (refinementIso.{u,w} Y).hom =
      (refinementIso.{u,w} X).hom ≫ ambientLift.{u,max (u+1) w + 1}.map f := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem areHomotopic_restrictedYoneda_of_adjoint (A : SSet.{u}) [A.Quasicategory]
    {D : SSet.{max (u+1) w}} [D.Quasicategory]
    {F : PresheafAmbient.presheaves.{u,w} A ⟶ D}
    {G : D ⟶ PresheafAmbient.presheaves.{u,w} A}
    (h : IsQuasicategoryLeftAdjoint F G)
    (H : PresheafAmbient.presheaves.{u,max (u+1) w+1} A ⟶ presheaves (SmallBase.{u,w} A))
    (hH : PreservesSmallColimits.{u} H)
    (hJ : AreHomotopic ((refinementIso.{u,w} ((SSet.uliftFunctor.{u+1,u}).obj A)).hom ≫
          yoneda.{u,max (u+1) w + 1} A ≫ H) (printedYonedaEmbedding (SmallBase.{u,w} A))) :
    AreHomotopic (RefineAmbient.{max (u+1) w}.map G ≫ (refinementIso.{u,w} (printedPresheaves A)).hom ≫ H)
      (largeRestrictedYoneda (yoneda.{u,w} A ≫ F)) := by
  let L := RefineAmbient.{max (u+1) w}
  let S := SmallBase.{u,w} A
  let X := presheaves S
  let e := refinementIso.{u,w} (printedPresheaves A)
  let eS := refinementIso.{u,w} ((SSet.uliftFunctor.{u+1,u}).obj A)
  let j := yoneda.{u,max (u+1) w + 1} A
  let f := yoneda.{u,w} A ≫ F
  let F' := e.inv ≫ L.map F
  let G' := L.map G ≫ e.hom
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (L.obj (PresheafAmbient.presheaves.{u,w} A)).Quasicategory :=
    (quasicategory_ulift_iff (PresheafAmbient.presheaves.{u,w} A)).2 inferInstance
  let : S.Quasicategory := (quasicategory_ulift_iff _).2
    ((quasicategory_ulift_iff A).2 inferInstance)
  have hE : IsQuasicategoryLeftAdjoint e.inv e.hom :=
    isQuasicategoryLeftAdjoint_section_trivial (trivialKanFibrations.of_isIso e.hom) e.inv e.inv_hom_id
  have hL : IsQuasicategoryLeftAdjoint (L.map F) (L.map G) :=
    AdjunctionAmbientLift.isQuasicategoryLeftAdjoint_ulift h
  have hAdj : IsQuasicategoryLeftAdjoint F' G' :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hE hL
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F' G').1 hAdj
  have hJ' : (eS.hom ≫ j) ≫ F' = L.map f := by
    change (eS.hom ≫ j) ≫ e.inv ≫ L.map F = _
    have h₀ : eS.hom ≫ j = L.map (yoneda.{u,w} A) ≫ e.hom :=
      (refinementIso_naturality.{u,w} (printedYonedaEmbedding A)).symm
    rw [h₀, Category.assoc, e.hom_inv_id_assoc, ← Functor.map_comp]
  have hKan := isLeftKanExtensionAlongSource_comp η j eS.hom H
    (isLeftKan_presheafYonedaWhiskeredUnit A H hH hη) (categoricalEquivalences.of_isIso _)
  have hPack : ∃ E : LeftExtension ((eS.hom ≫ j) ≫ F') ((eS.hom ≫ j) ≫ H),
      E.target = G' ≫ H ∧ E.IsLeftKan :=
    ⟨η.leftExtensionAlongSource (eS.hom ≫ j) H,
      AdjunctionUnitTransformation.leftExtensionAlongSource_target _ _ _, hKan⟩
  rw [hJ'] at hPack
  obtain ⟨E, hET, hE'⟩ := hPack
  have hId : PresheafUniversalProperty.PreservesSmallColimits (𝟙 X) := by
    intro K _ c hc
    rwa [Category.comp_id]
  obtain ⟨E', hET', hE''⟩ := exists_printedRestriction_leftKanExtension f (𝟙 X) hId
  have hc := LeftKanExtension.areHomotopic_target_of_leftKan E E' hE' hE'' (by
    rw [show printedYonedaEmbedding S ≫ 𝟙 X = printedYonedaEmbedding S from Category.comp_id _]
    change AreHomotopic ((eS.hom ≫ j) ≫ H) (printedYonedaEmbedding S)
    rw [Category.assoc]
    exact hJ)
  rw [hET, hET', Category.comp_id] at hc
  change AreHomotopic (L.map G ≫ e.hom ≫ H) (printedYonedaEmbedding D ≫ presheaves.restrict f)
  exact Category.assoc (L.map G) e.hom H ▸ hc



end

end HigherToposTheory
