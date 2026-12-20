module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.PresheafValueUniverse
public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.RestrictedYonedaIdentification
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w v

namespace HigherToposTheory

open PresheafAmbient
open IndAmbient (shrinkLiftIso descendCone liftCone isColimitDiagram_liftCone_iff liftCone_descendCone)

noncomputable section

private abbrev U := SSet.uliftFunctor.{max (u+1) w+1,u+1}
private abbrev W := SSet.uliftFunctor.{v+1,v}
private abbrev I (A : SSet.{u}) := SSet.uliftFunctor.{u+1,u}.obj A.op

/-- The comparison between the two lifts of the actual opposite indexing shape. -/
def presheafValueLiftIndexIso (A : SSet.{u}) :
    (SSet.uliftFunctor.{max (u+1) w+1,max (u+1) w}).obj (SmallBase.{u,w} A).op ≅
      (SSet.uliftFunctor.{max (u+1) w+1,u+1}).obj ((SSet.uliftFunctor.{u+1,u}).obj A.op) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (ULift.up (opObjEquiv.symm (opObjEquiv x.down).down.down))
      invFun := fun x ↦ ULift.up (opObjEquiv.symm (ULift.up (ULift.up (opObjEquiv x.down.down))))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

/-- The pointwise change of values for the original presheaves. Its index
change is the canonical identification of the lifted opposites. -/
def presheafValueUniverseLift (A : SSet.{u}) :
    PresheafAmbient.presheaves.{u,max (u+1) w+1} A ⟶ presheaves (SmallBase.{u,w} A) :=
  simplicialULiftExpComparison.{u+1,max (u+1) w+1} (I A) spaces.{u} ≫
    (ihom (U.{u,w}.obj (I A))).map PresheafValueUniverse.spacesValueUniverseLift.{u,w} ≫
    (pre (presheafValueLiftIndexIso.{u,w} A).hom).app spaces.{max (u+1) w}

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem expComparison_eval {K X : SSet.{u}} (k : K _⦋0⦌) :
    simplicialULiftExpComparison.{u,v} K X ≫ evalAtVertex (ULift.up.{v} k) _ =
      (SSet.uliftFunctor.{v,u}).map (evalAtVertex k X) := by
  let L := SSet.uliftFunctor.{v,u}
  rw [comp_evalAtVertex, simplicialULiftExpComparison, uncurry_curry]
  change lift (SSet.const (ULift.up.{v} k)) (𝟙 _) ≫
      Functor.LaxMonoidal.μ L K ((ihom K).obj X) ≫ L.map ((ihom.ev K).app X) =
    L.map (lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app X)
  rw [Functor.map_comp, ← Category.assoc]
  congr 1
  let m := Functor.LaxMonoidal.μ L K ((ihom K).obj X)
  apply (cancel_mono (inv m)).1
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · have hf : inv m ≫ fst (L.obj K) (L.obj ((ihom K).obj X)) = L.map (fst K ((ihom K).obj X)) := by
      rw [← Functor.Monoidal.μ_fst L K ((ihom K).obj X), IsIso.inv_hom_id_assoc]
    rw [Category.assoc, hf, ← Functor.map_comp, lift_fst, lift_fst]
    rfl
  · have hs : inv m ≫ snd (L.obj K) (L.obj ((ihom K).obj X)) = L.map (snd K ((ihom K).obj X)) := by
      rw [← Functor.Monoidal.μ_snd L K ((ihom K).obj X), IsIso.inv_hom_id_assoc]
    rw [Category.assoc, hs, ← Functor.map_comp, lift_snd, lift_snd]
    exact (L.map_id _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pre_evalAtVertex {K L X : SSet.{u}} (i : K ⟶ L) (x : K _⦋0⦌) :
    (pre i).app X ≫ evalAtVertex x X = evalAtVertex (i.app (op ⦋0⦌) x) X := by
  rw [comp_evalAtVertex]
  have hi := uncurry_pre_app (f := 𝟙 ((ihom L).obj X)) (g := i)
  rw [Category.id_comp] at hi
  rw [hi, ← Category.assoc]
  have he := comp_evalAtVertex (i.app (op ⦋0⦌) x) (𝟙 ((ihom L).obj X))
  rw [Category.id_comp] at he
  rw [he]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the comparison is the actual enlarged evaluation at
the corresponding original index. -/
private theorem presheafValueUniverseLift_evaluation (A : SSet.{u}) (k : (I A) _⦋0⦌) :
    presheafValueUniverseLift.{u,w} A ≫
      evalAtVertex ((presheafValueLiftIndexIso.{u,w} A).inv.app (op ⦋0⦌) (ULift.up k)) spaces.{max (u+1) w} =
    U.{u,w}.map (evalAtVertex k spaces.{u}) ≫ PresheafValueUniverse.spacesValueUniverseLift.{u,w} := by
  rw [presheafValueUniverseLift, Category.assoc, Category.assoc, pre_evalAtVertex,
    Iso.inv_hom_id_app_apply, ihom_map_comp_evalAtVertex, expComparison_eval_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise enlargement preserves the supplied original small colimits. -/
theorem preservesSmallColimits_presheafValueUniverseLift (A : SSet.{u}) :
    PresheafAmbient.PreservesSmallColimits.{u} (presheafValueUniverseLift.{u,w} A) := by
  intro K hK c hc
  let : FunctorToTypes.Small.{u+1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u+1}.symm)
  let J := FunctorToTypes.shrink.{u+1} K
  let i := shrinkLiftIso.{u+1,max (u+1) w+1} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((i.app d).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialRightConeFunctor.map i.hom
  let q := descendCone.{u+1,max (u+1) w+1} (t ≫ c)
  have hl : liftCone.{u+1,max (u+1) w+1} q = t ≫ c := liftCone_descendCone _
  have hq : IsColimitDiagram q :=
    (isColimitDiagram_liftCone_iff q).1
      (hl.symm ▸ (isColimitDiagram_restrict_iff (isCofinal_of_isIso i.hom) c).1 hc)
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso i.hom) (c ≫ presheafValueUniverseLift A)).2
  change IsColimitDiagram ((t ≫ c) ≫ presheafValueUniverseLift A)
  rw [← hl]
  let : FunctorToTypes.Small.{max (u+1) w} (U.{u,w}.obj J) := fun d ↦ by
    let : Small.{u} ((U.{u,w}.obj J).obj d) := IndAmbient.small_lift.{u+1,max (u+1) w+1,u} J d
    exact small_lift.{max (u+1) w+1,max (u+1) w,u} _
  apply (isColimitDiagram_functorSpaces_iff _).2
  intro x
  obtain ⟨k, rfl⟩ := (presheafValueLiftIndexIso.{u,w} A).app (op ⦋0⦌) |>.toEquiv.symm.surjective x
  obtain ⟨k, rfl⟩ := ULift.up_surjective k
  change IsColimitDiagram (liftCone.{u+1,max (u+1) w+1} q ≫ presheafValueUniverseLift.{u,w} A ≫
    evalAtVertex ((presheafValueLiftIndexIso.{u,w} A).inv.app (op ⦋0⦌) (ULift.up k)) spaces.{max (u+1) w})
  rw [presheafValueUniverseLift_evaluation, ← Category.assoc]
  change IsColimitDiagram (liftCone.{u+1,max (u+1) w+1}
    (q ≫ evalAtVertex k spaces.{u}) ≫ PresheafValueUniverse.spacesValueUniverseLift.{u,w})
  exact PresheafValueUniverse.isColimitDiagram_liftCone_valueUniverseLift _
    ((isColimitDiagram_functorSpaces_iff q).1 hq k)

end

end HigherToposTheory
