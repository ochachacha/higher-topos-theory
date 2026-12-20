module

import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.SmallCoherentNerveUniverse
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open Functor.LaxMonoidal (μ)
open scoped Simplicial

universe u w

namespace HigherToposTheory.EnrichedHomUniverse

noncomputable section

private abbrev L := SSet.uliftFunctor.{w,u}
private abbrev O := NativeCoherentOpposite.O
private abbrev P (C : SmallSimplicialCategory.{u}) := SimplicialCategoryProduct.obj (O C) C
private abbrev C' (C : SmallSimplicialCategory.{u}) := SimplicialCategoryUniverse.lift.{u,w} C
private abbrev up {C : SmallSimplicialCategory.{u}} (a : C) : C'.{u,w} C :=
  (ULift.up a : SimplicialCategoryUniverse.Objects.{u,w} C)
private abbrev pairUp {C : SmallSimplicialCategory.{u}} (a : P C) : P (C'.{u,w} C) :=
  (op (up a.1.unop), up a.2)

set_option backward.isDefEq.respectTransparency false in
private theorem cmp_up {C : SmallSimplicialCategory.{u}} (x y z : C) (d : SimplexCategoryᵒᵖ)
    (f : (x ⟶[SSet.{u}] y).obj d) (g : (y ⟶[SSet.{u}] z).obj d) :
    cmp (x := up.{u,w} x) (y := up.{u,w} y) (z := up.{u,w} z)
      (ULift.up f) (ULift.up g) = ULift.up (cmp (x := x) (y := y) (z := z) f g) := by
  let I := x ⟶[SSet.{u}] y
  let J := y ⟶[SSet.{u}] z
  have hμ := uliftTensor_app d (X := I) (Y := J)
    (ULift.up.{w} f : (L.{u,w}.obj I).obj d) (ULift.up.{w} g : (L.{u,w}.obj J).obj d)
  change (L.{u,w}.map (eComp SSet.{u} x y z)).app d
      ((μ L.{u,w} I J).app d (ULift.up f, ULift.up g)) =
    ULift.up ((eComp SSet.{u} x y z).app d (f,g))
  exact congrArg (fun t : (L.{u,w}.obj (I ⊗ J)).obj d ↦
    (L.{u,w}.map (eComp SSet.{u} x y z)).app d t) hμ

set_option backward.isDefEq.respectTransparency false in
/-- After lifting both contravariant and covariant variables, the actual
two-variable enriched Hom action is precisely the lifted action. -/
theorem homAction_comparison {C : SmallSimplicialCategory.{u}} (a b : P C) :
    (𝟙 _ ⊗ₘ μ L.{u,w} (b.1.unop ⟶[SSet.{u}] a.1.unop) (a.2 ⟶[SSet.{u}] b.2)) ≫
      μ L.{u,w} (homValue C a)
        ((b.1.unop ⟶[SSet.{u}] a.1.unop) ⊗ (a.2 ⟶[SSet.{u}] b.2)) ≫
          L.{u,w}.map (homAction a b) =
    homAction (B := C'.{u,w} C) (pairUp a) (pairUp b) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨h⟩, ⟨⟨f⟩, ⟨g⟩⟩⟩
  let X := a.1.unop ⟶[SSet.{u}] a.2
  let R := b.1.unop ⟶[SSet.{u}] a.1.unop
  let S := a.2 ⟶[SSet.{u}] b.2
  have hr := uliftTensor_app d (X := R) (Y := S)
    (ULift.up.{w} f : (L.{u,w}.obj R).obj d) (ULift.up.{w} g : (L.{u,w}.obj S).obj d)
  have hh := uliftTensor_app d (X := X) (Y := R ⊗ S)
    (ULift.up.{w} h : (L.{u,w}.obj X).obj d) (ULift.up.{w} (f,g) : (L.{u,w}.obj (R ⊗ S)).obj d)
  change (L.{u,w}.map (homAction a b)).app d
    ((μ L.{u,w} X (R ⊗ S)).app d (ULift.up h, (μ L.{u,w} R S).app d (ULift.up f, ULift.up g))) =
      cmp (x := up.{u,w} b.1.unop) (y := up.{u,w} a.1.unop) (z := up.{u,w} b.2)
        (ULift.up f) (cmp (x := up.{u,w} a.1.unop) (y := up.{u,w} a.2) (z := up.{u,w} b.2)
          (ULift.up h) (ULift.up g))
  rw [hr, hh, cmp_up, cmp_up]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The same identity on maps of the actual exponential Hom objects. -/
theorem curry_homAction_comparison {C : SmallSimplicialCategory.{u}} (a b : P C) :
    μ L.{u,w} (b.1.unop ⟶[SSet.{u}] a.1.unop) (a.2 ⟶[SSet.{u}] b.2) ≫
      L.{u,w}.map (MonoidalClosed.curry (homAction a b)) ≫
        simplicialULiftExpComparison.{u,w} (homValue C a) (homValue C b) =
      MonoidalClosed.curry (homAction (B := C'.{u,w} C) (pairUp a) (pairUp b)) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_map_simplicialULiftExpComparison, uncurry_curry]
  simpa only [id_tensorHom, uncurry_curry] using homAction_comparison.{u,w} a b

end

end HigherToposTheory.EnrichedHomUniverse
