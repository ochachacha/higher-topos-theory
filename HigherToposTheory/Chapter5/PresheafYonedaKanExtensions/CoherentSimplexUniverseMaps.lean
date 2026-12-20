module

import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.SmallCoherentNerveUniverse
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter4.NecklaceColimit

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SimplicialThickening
open scoped Simplicial

universe u w

namespace HigherToposTheory.SimplicialCategoryUniverse

noncomputable section

private abbrev L := SSet.uliftFunctor.{w,u}
private abbrev O := NativeCoherentOpposite.O
private abbrev R := NativeCoherentOpposite.revForward
private abbrev B (d : SimplexCategory) := cosimplicialThickening.{u}.obj d
private abbrev j {d : SimplexCategory} (x : B.{u} d) : B.{max u w} d := ⟨⟨x.as.down⟩⟩
private abbrev liftObject {C : SmallSimplicialCategory.{u}} (x : C) : lift.{u,w} C :=
  (ULift.up x : Objects.{u,w} C)
private abbrev flipped {d : SimplexCategory} (x : B.{u} d) : B.{u} d := ((R d).obj x).unop

set_option backward.isDefEq.respectTransparency false in
private theorem uliftOrdinal_reverse (d : SimplexCategory) (x y : B.{u} d) :
    L.{u,w}.map ((R d).map x y) ≫
      (uliftOrdinalHomIso.{u,w} d.len (flipped y).as.down (flipped x).as.down).hom =
    (uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom ≫ (R d).map (j x) (j y) := by
  apply SSet.hom_ext
  intro s
  apply ConcreteCategory.hom_ext
  intro a
  apply nerve.ext_of_isThin (C := SimplicialThickening.Path (j (flipped y)).as (j (flipped x)).as)
  funext i
  apply SimplicialThickening.Path.ext
  change (((uliftOrdinalHomIso.{u,w} d.len (flipped y).as.down (flipped x).as.down).hom.app s
      (ULift.up ((R d).map x y |>.app s a.down))).obj i).I =
    ((((R d).map (j x) (j y)).app s
      ((uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom.app s a)).obj i).I
  rw [uliftOrdinalHomIso_hom_app_obj_I, NativeCoherentOpposite.revForward_map_obj,
    NativeCoherentOpposite.revForward_map_obj]
  change (fun x ↦ ULift.up.{max u w} x.down) '' (NativeCoherentOpposite.rev '' _) =
    NativeCoherentOpposite.rev '' (((uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom.app s a).obj i).I
  rw [uliftOrdinalHomIso_hom_app_obj_I, Set.image_image, Set.image_image]

/-- Raise the actual old coherent simplex via the canonical nerve comparison. -/
abbrev liftedCoherentSimplex {C : SmallSimplicialCategory.{u}} {d : SimplexCategory}
    (s : B.{u} d ⟶ C) : B.{max u w} d ⟶ lift.{u,w} C :=
  (nerveLiftIso.{u,w} C).hom.app (op d) (ULift.up s)

set_option backward.isDefEq.respectTransparency false in
theorem liftedCoherentSimplex_obj {C : SmallSimplicialCategory.{u}} {d : SimplexCategory}
    (s : B.{u} d ⟶ C) (x : B.{u} d) :
    (liftedCoherentSimplex.{u,w} s).obj (j x) = liftObject.{u,w} (s.obj x) :=
  congrArg (fun k ↦ k.obj x) (nerveLiftIso_simplex.{u,w} C (op d) s)

set_option backward.isDefEq.respectTransparency false in
/-- On the actual Hom of the lifted simplex the old enriched action is
recovered by the canonical ordinal relabeling in the source. -/
theorem liftedCoherentSimplex_homMap {C : SmallSimplicialCategory.{u}} {d : SimplexCategory}
    (s : B.{u} d ⟶ C) (x y : B.{u} d) :
    (uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom ≫
      RightMappingComparison.homMap (liftedCoherentSimplex.{u,w} s)
        (liftedCoherentSimplex_obj s x) (liftedCoherentSimplex_obj s y) =
      L.{u,w}.map (s.map x y) := by
  have h := nerveLiftIso_simplex.{u,w} C (op d) s
  have hc {A : Type u} [EnrichedCategory SSet.{max u w} A]
      {F G : EnrichedFunctor SSet.{max u w} A (lift.{u,w} C)} (e : F = G)
      (a b : A) :
      F.map a b ≫ eqToHom (by rw [e]) = G.map a b := by
    subst G
    exact Category.comp_id _
  have hm := hc h x y
  change (((uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom ≫
    (liftedCoherentSimplex.{u,w} s).map (j x) (j y)) ≫ eqToHom _) =
      L.{u,w}.map (s.map x y ≫ 𝟙 _) at hm
  rw [Category.assoc, Category.comp_id] at hm
  exact hm

set_option backward.isDefEq.respectTransparency false in
/-- The contravariant projection uses the same ordinal relabeling and the
literal reversal of paths. -/
theorem liftedCoherentSimplex_reverse_homMap {C : SmallSimplicialCategory.{u}} {d : SimplexCategory}
    (s : B.{u} d ⟶ C) (x y : B.{u} d) :
    (uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom ≫
      (R d).map (j x) (j y) ≫
        RightMappingComparison.homMap (liftedCoherentSimplex.{u,w} s)
          (liftedCoherentSimplex_obj s (flipped y)) (liftedCoherentSimplex_obj s (flipped x)) =
    L.{u,w}.map ((R d).map x y ≫ s.map (flipped y) (flipped x)) := by
  rw [← Category.assoc, ← uliftOrdinal_reverse, Category.assoc,
    liftedCoherentSimplex_homMap, Functor.map_comp]

end

end HigherToposTheory.SimplicialCategoryUniverse
