module

public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.SimplicialCategoryUniverse

noncomputable section

private abbrev L := SSet.uliftFunctor.{w,u}

/-- The universe-lifted object type retains the original enrichment. -/
abbrev Objects (C : SmallSimplicialCategory.{u}) := ULift.{w} C

instance (C : SmallSimplicialCategory.{u}) : EnrichedCategory SSet.{u} (Objects.{u,w} C) where
  Hom X Y := (show ULift.{w} C from X).down ⟶[SSet.{u}] (show ULift.{w} C from Y).down
  id X := eId SSet.{u} (show ULift.{w} C from X).down
  comp X Y Z := eComp SSet.{u} (show ULift.{w} C from X).down
    (show ULift.{w} C from Y).down (show ULift.{w} C from Z).down
  id_comp X Y := e_id_comp SSet.{u} (show ULift.{w} C from X).down (show ULift.{w} C from Y).down
  comp_id X Y := e_comp_id SSet.{u} (show ULift.{w} C from X).down (show ULift.{w} C from Y).down
  assoc X Y Z T := e_assoc SSet.{u} (show ULift.{w} C from X).down (show ULift.{w} C from Y).down
    (show ULift.{w} C from Z).down (show ULift.{w} C from T).down

/-- Ordinary arrows between lifted objects come from the original enrichment. -/
abbrev Ordinary (C : SmallSimplicialCategory.{u}) :=
  ForgetEnrichment SSet.{u} (Objects.{u,w} C)

/-- Simultaneously lift the objects and the enriched Hom simplicial sets. -/
abbrev lift (C : SmallSimplicialCategory.{u}) :=
  simplicialEnrichmentULift.{u,w} (Ordinary.{u,w} C)

set_option backward.isDefEq.respectTransparency false in
def up (C : SmallSimplicialCategory.{u}) : EnrichedFunctor SSet.{u} C (Ordinary.{u,w} C) where
  obj x := (show Objects.{u,w} C from ULift.up x)
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ (𝟙 _) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x y z
    simp

set_option backward.isDefEq.respectTransparency false in
def down (C : SmallSimplicialCategory.{u}) : EnrichedFunctor SSet.{u} (Ordinary.{u,w} C) C where
  obj x := (show ULift.{w} C from x).down
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    let xx := (show ULift.{w} C from x).down
    let yy := (show ULift.{w} C from y).down
    let zz := (show ULift.{w} C from z).down
    change eComp SSet.{u} xx yy zz ≫ (𝟙 _) =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} xx yy zz
    simp

private theorem up_down (C : SmallSimplicialCategory.{u}) :
    (up.{u,w} C).comp SSet.{u} (down C) = EnrichedFunctor.id SSet.{u} C := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro x y
  rfl

private theorem down_up (C : SmallSimplicialCategory.{u}) :
    (down.{u,w} C).comp SSet.{u} (up C) = EnrichedFunctor.id SSet.{u} (Ordinary.{u,w} C) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro x y
  rfl

set_option backward.isDefEq.respectTransparency false in
private def nerveObjectsIso (C : SmallSimplicialCategory.{u}) :
    L.{u,w}.obj (simplicialNerveFunctor.obj C) ≅
      @CategoryTheory.SimplicialNerve.{u,max u w} (Ordinary.{u,w} C) _ _ :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun a ↦ a.down.comp SSet.{u} (up C)
      invFun := fun a ↦ ULift.up (a.comp SSet.{u} (down C))
      left_inv := fun a ↦ by
        change ULift.up ((a.down.comp _ (up C)).comp _ (down C)) = a
        rw [EnrichedFunctor.comp_assoc, up_down]
        rfl
      right_inv := fun a ↦ by
        change (a.comp _ (down C)).comp _ (up C) = a
        rw [EnrichedFunctor.comp_assoc, down_up]
        rfl }) (by
    intros
    apply ConcreteCategory.hom_ext
    intro x
    exact EnrichedFunctor.comp_assoc _ _ _)

/-- The canonical identification of lifted nerves, including every simplex. -/
def nerveLiftIso (C : SmallSimplicialCategory.{u}) :
    (SSet.uliftFunctor.{w,u}).obj (simplicialNerveFunctor.obj C) ≅
      simplicialNerveFunctor.obj (lift.{u,w} C) :=
  nerveObjectsIso.{u,w} C ≪≫ (simplicialNerveEnrichmentULiftIso.{u,w} (Ordinary.{u,w} C)).symm

/-- The ordinal comparison identifies precisely the Hom transport of the
original simplex, with the original object labels lifted. -/
theorem nerveLiftIso_simplex (C : SmallSimplicialCategory.{u}) (d : SimplexCategoryᵒᵖ)
    (s : (simplicialNerveFunctor.obj C).obj d) :
    (uliftOrdinalEnrichedFunctor.{u,w} d.unop.len).comp SSet.{max u w}
      ((nerveLiftIso.{u,w} C).hom.app d (ULift.up s)) =
      enrichedFunctorTransport (SSet.uliftFunctor.{w,u}) (s.comp SSet.{u} (up C)) := by
  rw [← nerveSimplexEquiv_transport]
  let e := simplicialNerveEnrichmentULiftIso.{u,w} (Ordinary.{u,w} C)
  change enrichedFunctorTransport (SSet.uliftFunctor.{w,u})
    (e.hom.app d (e.inv.app d ((nerveObjectsIso.{u,w} C).hom.app d (ULift.up s)))) = _
  rw [Iso.inv_hom_id_app_apply]
  rfl

end

end HigherToposTheory.SimplicialCategoryUniverse
