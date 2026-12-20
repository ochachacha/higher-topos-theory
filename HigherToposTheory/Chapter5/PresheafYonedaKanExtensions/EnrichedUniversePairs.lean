module

import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.CoherentSimplexUniverseMaps
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.EnrichedHomUniverse
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter1.SimplicialCategoryProducts

open CategoryTheory CartesianMonoidalCategory Limits EnrichedCategory
  MonoidalCategory BraidedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.SimplicialCategoryUniverse

noncomputable section

private abbrev L := SSet.uliftFunctor.{w,u}
private abbrev O := NativeCoherentOpposite.O
private abbrev R := NativeCoherentOpposite.revForward
private abbrev B (d : SimplexCategory) := cosimplicialThickening.{u}.obj d
private abbrev P (C : SmallSimplicialCategory.{u}) := SimplicialCategoryProduct.obj (O C) C
private abbrev μLift := @Functor.LaxMonoidal.μ (SSet.{u}) _ _ (SSet.{max u w}) _ _ L.{u,w} _
open SimplicialCategoryProduct (π₁ π₂)
open SimplicialThickening (uliftOrdinalHomIso)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted enriched functor carries the actual lifted old objects and
actual lifted old Hom maps. -/
def liftFunctor {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    lift.{u,w} C ⟶ lift.{u,w} D := by
  change EnrichedFunctor SSet.{max u w}
    (TransportEnrichment L.{u,w} (Ordinary.{u,w} C))
    (TransportEnrichment L.{u,w} (Ordinary.{u,w} D))
  exact enrichedFunctorTransport L.{u,w}
    ((down.{u,w} C).comp SSet.{u} (F.comp SSet.{u} (up.{u,w} D)))

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem liftFunctor_map {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (a b : C) :
    (liftFunctor.{u,w} F).map (liftObject.{u,w} a) (liftObject.{u,w} b) =
      L.{u,w}.map (F.map a b) := by
  change L.{u,w}.map (𝟙 _ ≫ F.map a b ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem liftedCoherentSimplex_comp {C D : SmallSimplicialCategory.{u}} {d : SimplexCategory}
    (a : B.{u} d ⟶ C) (F : C ⟶ D) :
    liftedCoherentSimplex.{u,w} (a ≫ F) =
      liftedCoherentSimplex.{u,w} a ≫ liftFunctor.{u,w} F := by
  let ord := uliftOrdinalEnrichedFunctor.{u,w} d.len
  let E := EnrichedFunctor.precompEquiv (C := lift.{u,w} D) ord
    (ordinalObjectEquiv.{u,w} d.len) (fun _ ↦ rfl) (fun x y ↦ by
      change IsIso (uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom
      infer_instance)
  apply E.injective
  dsimp only [E]
  rw [EnrichedFunctor.precompEquiv_apply, EnrichedFunctor.precompEquiv_apply]
  change ord.comp _ (liftedCoherentSimplex.{u,w} (a ≫ F)) =
    ord.comp _ ((liftedCoherentSimplex.{u,w} a).comp _ (liftFunctor.{u,w} F))
  rw [← EnrichedFunctor.comp_assoc]
  have h₀ := nerveLiftIso_simplex.{u,w} D (op d) (a ≫ F)
  have h₁ := nerveLiftIso_simplex.{u,w} C (op d) a
  change ord.comp _ (liftedCoherentSimplex.{u,w} (a ≫ F)) = _ at h₀
  change ord.comp _ (liftedCoherentSimplex.{u,w} a) = _ at h₁
  rw [h₀, h₁]
  change enrichedFunctorTransport L.{u,w} ((a ≫ F).comp _ (up.{u,w} D)) =
    (enrichedFunctorTransport L.{u,w} (a.comp _ (up.{u,w} C))).comp _
      (enrichedFunctorTransport L.{u,w} ((down.{u,w} C).comp _
        (F.comp _ (up.{u,w} D))))
  rw [← enrichedFunctorTransport_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem μLift_braiding (A B : SSet.{u}) :
    μLift.{u,w} A B ≫ L.{u,w}.map (β_ A B).hom =
      (β_ (L.{u,w}.obj A) (L.{u,w}.obj B)).hom ≫ μLift.{u,w} B A := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a,b⟩
  change (L.{u,w}.map (β_ A B).hom).app d ((μLift.{u,w} A B).app d (a,b)) =
    (μLift.{u,w} B A).app d (b,a)
  rw [uliftTensor_app, uliftTensor_app]
  rfl

/-- Lifting an enriched opposite is strictly compatible with reversing the
two object labels and the same Hom before lifting. -/
def liftOpposite (C : SmallSimplicialCategory.{u}) : lift.{u,w} (O C) ⟶ O (lift.{u,w} C) where
  obj x := op (liftObject.{u,w} (show Objects.{u,w} (O C) from x).down.unop)
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    let a := (show Objects.{u,w} (O C) from x).down
    let b := (show Objects.{u,w} (O C) from y).down
    let c := (show Objects.{u,w} (O C) from z).down
    let I := b.unop ⟶[SSet.{u}] a.unop
    let J := c.unop ⟶[SSet.{u}] b.unop
    change (μLift.{u,w} I J ≫ L.{u,w}.map (eComp SSet.{u} a b c)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{max u w}
        (op (liftObject.{u,w} a.unop)) (op (liftObject.{u,w} b.unop))
        (op (liftObject.{u,w} c.unop))
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    have h₀ := eComp_op_eq SSet.{u} (C := C) c b a
    have h₁ := eComp_op_eq SSet.{max u w} (C := lift.{u,w} C)
      (op (liftObject.{u,w} c.unop)) (op (liftObject.{u,w} b.unop))
      (op (liftObject.{u,w} a.unop))
    have hL := congrArg (fun k : I ⊗ J ⟶ (c.unop ⟶[SSet.{u}] a.unop) ↦
      μLift.{u,w} I J ≫ L.{u,w}.map k) h₀
    have hM : μLift.{u,w} I J ≫ L.{u,w}.map
        ((β_ I J).hom ≫ eComp SSet.{u} c.unop b.unop a.unop) =
      (β_ (L.{u,w}.obj I) (L.{u,w}.obj J)).hom ≫
        (μLift.{u,w} J I ≫ L.{u,w}.map (eComp SSet.{u} c.unop b.unop a.unop)) := by
      rw [Functor.map_comp, ← Category.assoc, μLift_braiding, Category.assoc]
    exact hL.trans (hM.trans h₁.symm)

set_option backward.isDefEq.respectTransparency false in
theorem liftedCoherentSimplex_reverse {C : SmallSimplicialCategory.{u}} {d : SimplexCategory}
    (s : B.{u} d ⟶ C) :
    liftedCoherentSimplex.{u,w} (R.{u} d ≫ NativeCoherentOpposite.opHom s) ≫
      liftOpposite.{u,w} C =
    R.{max u w} d ≫ NativeCoherentOpposite.opHom (liftedCoherentSimplex.{u,w} s) := by
  let a : B.{u} d ⟶ O C := R.{u} d ≫ NativeCoherentOpposite.opHom s
  let f := liftedCoherentSimplex.{u,w} a ≫ liftOpposite.{u,w} C
  let g := R.{max u w} d ≫ NativeCoherentOpposite.opHom (liftedCoherentSimplex.{u,w} s)
  let j (x : B.{u} d) : B.{max u w} d := ⟨⟨x.as.down⟩⟩
  have hsurj : Function.Surjective j := by rintro ⟨⟨x⟩⟩; exact ⟨⟨⟨x⟩⟩, rfl⟩
  have hg (x : B.{u} d) : g.obj (j x) = op (liftObject.{u,w} (s.obj (flipped x))) :=
    congrArg op (liftedCoherentSimplex_obj.{u,w} s (flipped x))
  have hobj (x : B.{max u w} d) : f.obj x = g.obj x := by
    obtain ⟨y,rfl⟩ := hsurj x
    change (liftOpposite.{u,w} C).obj ((liftedCoherentSimplex.{u,w} a).obj (j y)) =
      op ((liftedCoherentSimplex.{u,w} s).obj (j (flipped y)))
    rw [liftedCoherentSimplex_obj, liftedCoherentSimplex_obj]
    rfl
  refine EnrichedFunctor.ext _ hobj ?_
  intro x y
  obtain ⟨x,rfl⟩ := hsurj x
  obtain ⟨y,rfl⟩ := hsurj y
  change f.map (j x) (j y) ≫ eqToHom (by rw [hobj, hobj]) = g.map (j x) (j y)
  apply (cancel_epi (uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom).1
  apply (cancel_mono (eqToHom (by rw [hg, hg]; rfl) :
    (g.obj (j x) ⟶[SSet.{max u w}] g.obj (j y)) ⟶
      (liftObject.{u,w} (s.obj (flipped y)) ⟶[SSet.{max u w}] liftObject.{u,w} (s.obj (flipped x))))).1
  simp only [Category.assoc, eqToHom_trans]
  have hfm : f.map (j x) (j y) = (liftedCoherentSimplex.{u,w} a).map (j x) (j y) := Category.comp_id _
  rw [hfm]
  have hl := liftedCoherentSimplex_homMap.{u,w} a x y
  have hr := liftedCoherentSimplex_reverse_homMap.{u,w} s x y
  change _ = L.{u,w}.map (a.map x y) at hr
  have h := hl.trans hr.symm
  simp only [RightMappingComparison.homMap] at h
  with_unfolding_all exact h

/-- Compare the lifted pair object with the pair of lifted objects. -/
def liftPair (C : SmallSimplicialCategory.{u}) : lift.{u,w} (P C) ⟶ P (lift.{u,w} C) :=
  SimplicialCategoryProduct.pair (liftFunctor.{u,w} (π₁ (O C) C) ≫ liftOpposite.{u,w} C)
    (liftFunctor.{u,w} (π₂ (O C) C))

set_option backward.isDefEq.respectTransparency false in
theorem liftPair_map (C : SmallSimplicialCategory.{u}) (a b : P C) :
    (liftPair.{u,w} C).map (liftObject.{u,w} a) (liftObject.{u,w} b) =
      inv (μLift.{u,w} (b.1.unop ⟶[SSet.{u}] a.1.unop) (a.2 ⟶[SSet.{u}] b.2)) := by
  let I := b.1.unop ⟶[SSet.{u}] a.1.unop
  let J := a.2 ⟶[SSet.{u}] b.2
  change CartesianMonoidalCategory.lift
    ((liftFunctor.{u,w} (π₁ (O C) C)).map (liftObject a) (liftObject b) ≫ 𝟙 _)
    ((liftFunctor.{u,w} (π₂ (O C) C)).map (liftObject a) (liftObject b)) = _
  rw [Category.comp_id, liftFunctor_map, liftFunctor_map]
  change CartesianMonoidalCategory.lift (L.{u,w}.map (fst I J)) (L.{u,w}.map (snd I J)) =
    inv (μLift.{u,w} I J)
  apply CartesianMonoidalCategory.hom_ext
  · rw [show inv (μLift.{u,w} I J) ≫ fst (L.{u,w}.obj I) (L.{u,w}.obj J) = _ from
      (congrArg (inv (μLift.{u,w} I J) ≫ ·) (Functor.Monoidal.μ_fst L.{u,w} I J).symm).trans
        (IsIso.inv_hom_id_assoc _ _), CartesianMonoidalCategory.lift_fst]
  · rw [show inv (μLift.{u,w} I J) ≫ snd (L.{u,w}.obj I) (L.{u,w}.obj J) = _ from
      (congrArg (inv (μLift.{u,w} I J) ≫ ·) (Functor.Monoidal.μ_snd L.{u,w} I J).symm).trans
        (IsIso.inv_hom_id_assoc _ _), CartesianMonoidalCategory.lift_snd]

set_option backward.isDefEq.respectTransparency false in
theorem liftedCoherentSimplex_pair (C : SmallSimplicialCategory.{u}) {d : SimplexCategory}
    (s t : B.{u} d ⟶ C) :
    liftedCoherentSimplex.{u,w} (SimplicialCategoryProduct.pair (R.{u} d ≫ NativeCoherentOpposite.opHom s) t) ≫
      liftPair.{u,w} C =
    SimplicialCategoryProduct.pair (R.{max u w} d ≫ NativeCoherentOpposite.opHom (liftedCoherentSimplex.{u,w} s))
      (liftedCoherentSimplex.{u,w} t) := by
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
  · change _ ≫ π₁ _ _ = _ ≫ π₁ _ _
    simp only [Category.assoc, liftPair, SimplicialCategoryProduct.pair_π₁]
    rw [← Category.assoc, ← liftedCoherentSimplex_comp, SimplicialCategoryProduct.pair_π₁,
      liftedCoherentSimplex_reverse]
  · change _ ≫ π₂ _ _ = _ ≫ π₂ _ _
    simp only [Category.assoc, liftPair, SimplicialCategoryProduct.pair_π₂, ← liftedCoherentSimplex_comp,
      SimplicialCategoryProduct.pair_π₂]

end

end HigherToposTheory.SimplicialCategoryUniverse
