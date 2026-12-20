module

import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.RawValueLabelLift
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.EnrichedUniversePairs
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.EnrichedHomUniverse
import all HigherToposTheory.Chapter5.PrintedYoneda

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresheafValueUniverse

noncomputable section

open SimplicialCategoryUniverse (liftObject liftPair liftPair_map)
private abbrev O := NativeCoherentOpposite.O
private abbrev P (C : SmallSimplicialCategory.{u}) := SimplicialCategoryProduct.obj (O C) C
private abbrev C' (C : SmallSimplicialCategory.{u}) :=
  SimplicialCategoryUniverse.lift.{u,max (u+1) w} C

private theorem kanLiftHom (C : SmallSimplicialCategory.{u})
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) (x y : C'.{u,w} C) :
    (x ⟶[SSet.{max (u+1) w}] y).KanComplex :=
  (kanComplex_ulift_iff _).2 (hC (show SimplicialCategoryUniverse.Objects.{u,max (u+1) w} C from x).down
    (show SimplicialCategoryUniverse.Objects.{u,max (u+1) w} C from y).down)

set_option backward.isDefEq.respectTransparency false in
theorem rawLiftedLabel_map {C : SmallSimplicialCategory.{u}} (F : EnrichedFunctor SSet.{u} C KanCat.{u})
    (a b : C) :
    (rawLiftedLabel.{u,w} F).map (liftObject.{u,max (u+1) w} a) (liftObject.{u,max (u+1) w} b) =
      L.{u,w}.map (F.map a b) ≫ Comparison.{u,w} (F.obj a).obj (F.obj b).obj := by
  change (L.{u,w}.map (𝟙 _ ≫ F.map a b ≫ 𝟙 _)) ≫
    Comparison.{u,w} (F.obj a).obj (F.obj b).obj = _
  rw [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Lifting the actual old Hom label to new Kan values agrees with the
two-variable Hom label of the lifted enriched category. -/
theorem rawLiftedLabel_hom (C : SmallSimplicialCategory.{u})
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) :
    rawLiftedLabel.{u,w} (coherentTwoVariableHom C hC) =
      (liftPair.{u,max (u+1) w} C).comp SSet.{max (u+1) w}
        (coherentTwoVariableHom (C'.{u,w} C) (kanLiftHom C hC)) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  rintro ⟨a⟩ ⟨b⟩
  let K := a.1.unop ⟶[SSet.{u}] a.2
  let T := b.1.unop ⟶[SSet.{u}] b.2
  let μ := Functor.LaxMonoidal.μ L.{u,w}
    (b.1.unop ⟶[SSet.{u}] a.1.unop) (a.2 ⟶[SSet.{u}] b.2)
  change (rawLiftedLabel.{u,w} (coherentTwoVariableHom C hC)).map
      (liftObject.{u,max (u+1) w} a) (liftObject.{u,max (u+1) w} b) ≫ eqToHom (by rfl) = _
  rw [eqToHom_refl, Category.comp_id, rawLiftedLabel_map]
  apply (cancel_epi μ).1
  change μ ≫ L.{u,w}.map (curry (homAction a b)) ≫ Comparison.{u,w} K T =
    μ ≫ (liftPair.{u,max (u+1) w} C).map
      (liftObject.{u,max (u+1) w} a) (liftObject.{u,max (u+1) w} b) ≫
        curry (homAction (B := C'.{u,w} C) _ _)
  rw [liftPair_map, IsIso.hom_inv_id_assoc]
  exact EnrichedHomUniverse.curry_homAction_comparison.{u,max (u+1) w} a b

end

end HigherToposTheory.PresheafValueUniverse
