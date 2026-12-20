module

import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.KanComponents
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.CoherentNerveArrows
import all HigherToposTheory.Chapter4.GeneralLeftExtension
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PresheafYonedaChange
import HigherToposTheory.Chapter2.HomotopicMorphisms
import all LeanFormalizations.Quasicategories.PointwiseIsomorphisms

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.EnrichedKanLabelEquivalence

noncomputable section

private abbrev U := SSet.uliftFunctor.{u + 1, u}
private abbrev N := simplicialNerveFunctor.{u}

private abbrev labelPrism {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (S : EnrichedFunctor SSet.{u} C KanCat.{u}) (T : EnrichedFunctor SSet.{u} D KanCat.{u})
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) S (F.comp SSet.{u} T)) :
    U.obj (N.obj C) ⊗ (Δ[1] : SSet.{u+1}) ⟶ spaces.{u} :=
  (liftCylinderIso (N.obj C)).inv ≫ U.map (coherentCollageCylinder F) ≫
    liftedSimplicialNerveMap
      (SimplicialEnrichedCollage.desc F S T
        η)

set_option backward.isDefEq.respectTransparency false in
private theorem labelPrism_zero {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (S : EnrichedFunctor SSet.{u} C KanCat.{u}) (T : EnrichedFunctor SSet.{u} D KanCat.{u})
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) S (F.comp SSet.{u} T)) :
    SSet.ι₀ ≫ labelPrism F S T η = liftedSimplicialNerveMap S := by
  rw [labelPrism, ← liftCylinderIso_ι₀]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
  change U.map (coherentCylinderEndpoint _ 0 ≫ coherentCollageCylinder F) ≫ _ = _
  rw [coherentCollageCylinder_source, presheaves.liftedNerveMap_pre,
    SimplicialEnrichedCollage.sourceInclusion_comp_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem labelPrism_one {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (S : EnrichedFunctor SSet.{u} C KanCat.{u}) (T : EnrichedFunctor SSet.{u} D KanCat.{u})
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) S (F.comp SSet.{u} T)) :
    SSet.ι₁ ≫ labelPrism F S T η = U.map (N.map F) ≫ liftedSimplicialNerveMap T := by
  rw [labelPrism, ← liftCylinderIso_ι₁]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
  change U.map (coherentCylinderEndpoint _ 1 ≫ coherentCollageCylinder F) ≫ _ = _
  rw [coherentCollageCylinder_target, Functor.map_comp, Category.assoc]
  have h := presheaves.liftedNerveMap_pre
    (C := D) (E := simplicialCollage F) (SimplicialEnrichedCollage.targetInclusion F)
    (SimplicialEnrichedCollage.desc F S T
      η)
  rw [SimplicialEnrichedCollage.targetInclusion_comp_desc] at h
  rw [h, presheaves.liftedNerveMap_pre]

private theorem isIso_spaces_homMk_anchored (s : spaces.{u} _⦋1⦌) {X Y : KanCat.{u}}
    (ha : s.obj coherentIntervalSource.{u} = X) (hb : s.obj coherentIntervalTarget.{u} = Y)
    (f : X.obj ⟶ Y.obj)
    (hs : coherentIntervalPathIso.{u}.hom ≫ s.map coherentIntervalSource.{u} coherentIntervalTarget.{u} ≫
      eqToHom (by rw [ha, hb]; rfl) = curry' f)
    (hf : simplicialGeometricWeakEquivalences f) :
    IsIso (HomotopyCategory.homMk (SSet.Edge.mk' s)) := by
  subst X Y
  refine isIso_spaces_homMk_of_geometricWeakEquivalence s f ?_ hf
  exact (congrArg (coherentIntervalPathIso.{u}.hom ≫ ·) (Category.comp_id _).symm).trans hs

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_bridge_desc {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (S : EnrichedFunctor SSet.{u} C KanCat.{u}) (T : EnrichedFunctor SSet.{u} D KanCat.{u})
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) S (F.comp SSet.{u} T)) (a : C)
    (f : (S.obj a).obj ⟶ (T.obj (F.obj a)).obj) (hf : η.app a = curry' f)
    (hF : simplicialGeometricWeakEquivalences f) :
    let B := simplicialCollage F
    let E : EnrichedFunctor SSet.{u} B KanCat.{u} :=
      SimplicialEnrichedCollage.desc F S T
        η
    let g := coherentCollageBridge F a
    IsIso (HomotopyCategory.homMk (SSet.Edge.mk' (X := spaces.{u})
      ((SSet.yonedaEquiv g.val).comp SSet.{u} E))) := by
  let E := SimplicialEnrichedCollage.desc F S T
    η
  let g := coherentCollageBridge F a
  let j := SSet.yonedaEquiv g.val
  let s : spaces.{u} _⦋1⦌ := j.comp SSet.{u} E
  let x := SimplicialEnrichedCollage.source F a
  let y := SimplicialEnrichedCollage.target F (F.obj a)
  have hx : j.obj coherentIntervalSource.{u} = x :=
    (coherentNerveEdge_source g.val).symm.trans g.property.1
  have hy : j.obj coherentIntervalTarget.{u} = y :=
    (coherentNerveEdge_target g.val).symm.trans g.property.2
  have hsx := congrArg E.obj hx
  have hsy := congrArg E.obj hy
  refine isIso_spaces_homMk_anchored s hsx hsy f ?_ hF
  have h := coherentNerveEdgeEquiv_coherentCollageBridge F a
  rw [coherentNerveEdgeEquiv_apply] at h
  have h₁ : coherentIntervalPathIso.{u}.hom ≫
      RightMappingComparison.homMap j hx hy = SimplicialEnrichedCollage.mixedEdge F a :=
    (SSet.unitHomEquiv _).injective h
  have h₂ {A : Type u} [EnrichedCategory SSet.{u} A] (G : EnrichedFunctor SSet.{u} A KanCat.{u})
      {p q p' q' : A} (h₀ : p = p') (h₁ : q = q') :
      G.map p q ≫ eqToHom (by rw [h₀, h₁]) =
        eqToHom (by rw [h₀, h₁]) ≫ G.map p' q' := by
    subst p' q'
    simp
  change coherentIntervalPathIso.{u}.hom ≫
      (j.map coherentIntervalSource.{u} coherentIntervalTarget.{u} ≫
        E.map _ _) ≫ eqToHom _ = curry' f
  calc
    _ = coherentIntervalPathIso.{u}.hom ≫
        j.map coherentIntervalSource.{u} coherentIntervalTarget.{u} ≫
          (E.map _ _ ≫ eqToHom _) :=
      congrArg (coherentIntervalPathIso.{u}.hom ≫ ·) (Category.assoc _ _ _)
    _ = (coherentIntervalPathIso.{u}.hom ≫ RightMappingComparison.homMap j hx hy) ≫
        E.map x y := by
      unfold RightMappingComparison.homMap
      rw [h₂ E hx hy]
      simp only [Category.assoc]
    _ = _ := by
      rw [h₁, SimplicialEnrichedCollage.mixedEdge_desc, hf]

private theorem evaluate_curry_prism {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) (v : X _⦋0⦌) :
    curry H ≫ PointwiseIsomorphisms.evaluation X Y v =
      lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H := by
  rw [← PointwiseIsomorphisms.restrict_uncurry, uncurry_curry, ← Category.assoc]
  exact congrArg (fun j : (Δ[1] : SSet.{u}) ⟶ X ⊗ Δ[1] ↦ j ≫ H)
    (CartesianMonoidalCategory.lift_braiding_hom (𝟙 (Δ[1] : SSet.{u})) (SSet.const v : Δ[1] ⟶ X))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The comparison between two space-valued enriched labels is a coherent equivalence
when its actual components are weak homotopy equivalences. -/
theorem areHomotopic_enrichedKanLabels {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (S : EnrichedFunctor SSet.{u} C KanCat.{u}) (T : EnrichedFunctor SSet.{u} D KanCat.{u})
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) S (F.comp SSet.{u} T))
    (hη : ∀ a : C, ∃ f : (S.obj a).obj ⟶ (T.obj (F.obj a)).obj,
      η.app a = curry' f ∧ simplicialGeometricWeakEquivalences f) :
    AreHomotopic (liftedSimplicialNerveMap S)
      (U.map (N.map F) ≫ liftedSimplicialNerveMap T) := by
  let H := labelPrism F S T η
  let X := U.obj (N.obj C)
  let Y := spaces.{u}
  let t := SSet.yonedaEquiv (curry H)
  apply (areHomotopic_iff_exists_equivalenceEdge _ _).2
  refine ⟨t, ?_, ?_, ?_⟩
  · change ((ihom X).obj Y).δ 1 (SSet.yonedaEquiv (curry H)) = _
    rw [LeftExtension.curry_edge_face, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact congrArg (functionSpaceVertexEquiv X Y) (labelPrism_zero F S T η)
  · change ((ihom X).obj Y).δ 0 (SSet.yonedaEquiv (curry H)) = _
    rw [LeftExtension.curry_edge_face, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact congrArg (functionSpaceVertexEquiv X Y) (labelPrism_one F S T η)
  · apply (PointwiseIsomorphisms.isIso_homMk_iff (SSet.Edge.mk' (X := (ihom X).obj Y) t)).2
    rintro ⟨v⟩
    let a := coherentNerveVertexEquiv C v
    let B := simplicialCollage F
    let E : EnrichedFunctor SSet.{u} B KanCat.{u} :=
      SimplicialEnrichedCollage.desc F S T
        η
    let g := coherentCollageBridge F a
    let s : Y _⦋1⦌ := (SSet.yonedaEquiv g.val).comp SSet.{u} E
    have hn : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ coherentCollageCylinder F =
        g.val := by
      have hv : v = (coherentNerveVertexEquiv C).symm a := (Equiv.symm_apply_apply _ _).symm
      exact (congrArg (fun k ↦ (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u}))) ≫
        coherentCollageCylinder F) hv).trans (coherentCollageCylinder_vertical F a)
    have h : lift (SSet.const (ULift.up v)) (𝟙 (Δ[1] : SSet.{u+1})) ≫ H =
        (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.map g.val ≫ liftedSimplicialNerveMap (A := B) E := by
      dsimp only [H, labelPrism]
      rw [← Category.assoc, presheaves.lift_vertical, Category.assoc, ← U.map_comp_assoc, hn]
    have hx := evaluate_curry_prism (X := X) (Y := Y) H (ULift.up v)
    have ht : (PointwiseIsomorphisms.evaluation X Y (ULift.up v)).app (op ⦋1⦌) t = s := by
      have hz := congrArg (SSet.yonedaEquiv (n := ⦋1⦌)) (hx.trans h)
      exact (SSet.yonedaEquiv_comp _ _).symm.trans
        (hz.trans (SSet.yonedaEquiv_comp _ _))
    obtain ⟨f, hf, hw⟩ := hη a
    exact isIso_of_edge_simplex_eq (SSet.Edge.mk' s) _ ht.symm
      (isIso_bridge_desc F S T η a f hf hw)


end

end HigherToposTheory.EnrichedKanLabelEquivalence
