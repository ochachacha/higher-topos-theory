module

import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.ExplicitPresheafValueLift
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.ValueLiftNormalization
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.RestrictedYonedaIdentification
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.EnrichedHomDiagrams
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.YonedaEnrichedLiftSpan
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter5.PrintedYoneda

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w v

namespace HigherToposTheory

open PresheafAmbient

noncomputable section

private abbrev U := SSet.uliftFunctor.{max (u+1) w+1,u+1}
private abbrev M := SSet.uliftFunctor.{v+1,v}
private abbrev L := SSet.uliftFunctor.{u+1,u}
private abbrev yonedaLiftIndexMap (A : SSet.{u}) := (presheafValueLiftIndexIso.{u,w} A).hom
private abbrev yonedaLiftSourceMap (A : SSet.{u}) := (refinementIso.{u,w} (L.obj A)).hom

private abbrev liftedYonedaBifunctor (A : SSet.{u}) :=
  (yonedaLiftIndexMap.{u,w} A ⊗ₘ yonedaLiftSourceMap.{u,w} A) ≫ Functor.LaxMonoidal.μ U.{u,w} (L.obj A.op) (L.obj A) ≫
    U.{u,w}.map (uncurry (printedYonedaEmbedding A))

private def smallBaseDirectLiftIso (A : SSet.{u}) :
    SmallBase.{u,w} A ≅ YonedaEnrichedLiftSpan.S.{u,max (u+1) w} A :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun s ↦ ULift.up s.down.down
      invFun := fun s ↦ ULift.up (ULift.up s.down)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private abbrev smallBaseUnit (A : SSet.{u}) :=
  (smallBaseDirectLiftIso.{u,w} A).hom ≫ YonedaEnrichedLiftSpan.liftedUnit.{u,max (u+1) w} A

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_joint_smallBaseUnit (A : SSet.{u}) :
    AreHomotopic (EnrichedHomDiagrams.joint (smallBaseUnit.{u,w} A)
      (YonedaEnrichedLiftSpan.lift_kanHom A)) (uncurry (printedYonedaEmbedding (SmallBase.{u,w} A))) := by
  let S := SmallBase.{u,w} A
  let E := YonedaEnrichedLiftSpan.E.{u,max (u+1) w} A
  let β := YonedaEnrichedLiftSpan.β.{u,max (u+1) w} A
  let n := simplicialNerveFunctor.{max (u+1) w}
  let t := topologicalCoherentRealizationAdjunction.{max (u+1) w}
  let r := smallBaseUnit.{u,w} A ≫ n.map β
  let α : realizationSingularCategory S ⟶ E :=
    cgSingularEnrichmentFunctor.map ((t.homEquiv _ _).symm r)
  have hc : t.unit.app S ≫ n.map α = r :=
    (t.homEquiv_unit _ _ ((t.homEquiv _ _).symm r)).symm.trans (Equiv.apply_symm_apply _ _)
  let : ∀ a b : realizationSingularCategory S, (a ⟶[SSet.{max (u+1) w}] b).KanComplex := rsKan S
  have hb := YonedaEnrichedLiftSpan.β_isGeometricEquivalence.{u,max (u+1) w} A
  have ha : SimplicialFunctor.IsGeometricEquivalence α := by
    apply (SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve _).2
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalences.of_precomp _ _
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence S).categoricalEquivalences
    change categoricalEquivalences (t.unit.app S ≫ n.map α)
    rw [hc]
    have hβ := ((SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve _).1 hb).categoricalEquivalences
    have hL : categoricalEquivalences (YonedaEnrichedLiftSpan.liftedUnit.{u,max (u+1) w} A) :=
      categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map
          (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences)
        (categoricalEquivalences.of_isIso (SimplicialCategoryUniverse.nerveLiftIso.{u,max (u+1) w}
          (realizationSingularCategory A)).hom)
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso (smallBaseDirectLiftIso.{u,w} A).hom) hL) hβ
  let ffβ := ((SimplicialFunctor.isGeometricEquivalence_iff β).1 hb).1
  let ffα := ((SimplicialFunctor.isGeometricEquivalence_iff α).1 ha).1
  have b := EnrichedHomDiagrams.areHomotopic_joint (smallBaseUnit.{u,w} A) β
    (YonedaEnrichedLiftSpan.lift_kanHom A) (YonedaEnrichedLiftSpan.receiving_kanHom A)
    (fun x y ↦ (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).1 ffβ x y))
  have a := EnrichedHomDiagrams.areHomotopic_joint (t.unit.app S) α (rsKan S)
    (YonedaEnrichedLiftSpan.receiving_kanHom A)
    (fun x y ↦ (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).1 ffα x y))
  rw [EnrichedHomDiagrams.joint_topologicalCoherentRealizationAdjunction_unit, hc] at a
  exact b.trans a.symm

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_presheafValueUniverseLift_yoneda (A : SSet.{u}) :
    uncurry (yonedaLiftSourceMap.{u,w} A ≫ yoneda.{u,max (u+1) w+1} A ≫ presheafValueUniverseLift.{u,w} A) =
      liftedYonedaBifunctor.{u,w} A ≫ PresheafValueUniverse.spacesValueUniverseLift.{u,w} := by
  let j := printedYonedaEmbedding A
  let V := PresheafValueUniverse.spacesValueUniverseLift.{u,w}
  let E := simplicialULiftExpComparison.{u+1,max (u+1) w+1} (L.obj A.op) spaces.{u}
  let P := (pre (yonedaLiftIndexMap.{u,w} A)).app spaces.{max (u+1) w}
  let Q := (ihom (U.{u,w}.obj (L.obj A.op))).map V
  let f := U.{u,w}.map j ≫ E
  have hstep (p : U.{u,w}.obj (L.obj A) ⟶ (ihom (U.{u,w}.obj (L.obj A.op))).obj
      (U.{u,w}.obj spaces.{u})) :
      uncurry (((yonedaLiftSourceMap.{u,w} A ≫ p) ≫ Q) ≫ P) = (yonedaLiftIndexMap.{u,w} A ⊗ₘ yonedaLiftSourceMap.{u,w} A) ≫ uncurry p ≫ V := by
    rw [uncurry_pre_app, uncurry_natural_right, uncurry_natural_left]
    rw [tensorHom_def_assoc]
    rfl
  have h : yonedaLiftSourceMap.{u,w} A ≫ yoneda.{u,max (u+1) w+1} A ≫ presheafValueUniverseLift.{u,w} A =
      ((yonedaLiftSourceMap.{u,w} A ≫ f) ≫ Q) ≫ P := by
    simp only [PresheafAmbient.yoneda, PresheafAmbient.ambientLift, presheafValueUniverseLift,
      f, E, P, Q, V, Category.assoc]
    with_unfolding_all rfl
  simpa only [f, E, uncurry_map_simplicialULiftExpComparison, liftedYonedaBifunctor, Category.assoc]
    using (congrArg uncurry h).trans (hstep f)


set_option backward.isDefEq.respectTransparency false in
/-- Once the strict old simplex calculations identify the raw enlarged
diagram, the literal normalized value change has the same Yoneda embedding. -/
theorem areHomotopic_yoneda_valueUniverseLift_of_raw (A : SSet.{u})
    (hraw : liftedYonedaBifunctor.{u,w} A ≫ PresheafValueUniverse.rawSpacesValueUniverseLift.{u,w} =
      EnrichedHomDiagrams.joint (smallBaseUnit.{u,w} A)
        (YonedaEnrichedLiftSpan.lift_kanHom A)) :
    AreHomotopic (yonedaLiftSourceMap.{u,w} A ≫ yoneda.{u,max (u+1) w+1} A ≫ presheafValueUniverseLift.{u,w} A)
      (printedYonedaEmbedding (SmallBase.{u,w} A)) := by
  let X := M.{max (u+1) w}.obj (SmallBase.{u,w} A).op
  let Y := M.{max (u+1) w}.obj (SmallBase.{u,w} A)
  let Z := spaces.{max (u+1) w}
  let f := yonedaLiftSourceMap.{u,w} A ≫ yoneda.{u,max (u+1) w+1} A ≫ presheafValueUniverseLift.{u,w} A
  let g := printedYonedaEmbedding (SmallBase.{u,w} A)
  have h := (PresheafValueUniverse.areHomotopic_spacesValueUniverseLift.{u,w}.symm.comp_left
    (liftedYonedaBifunctor.{u,w} A)).trans
      (show AreHomotopic (_ ≫ PresheafValueUniverse.rawSpacesValueUniverseLift.{u,w})
        (uncurry (printedYonedaEmbedding (SmallBase.{u,w} A))) from
          hraw.symm ▸ areHomotopic_joint_smallBaseUnit.{u,w} A)
  have h' : AreHomotopic (uncurry f) (uncurry g) := by
    rw [show uncurry f = _ from uncurry_presheafValueUniverseLift_yoneda A]
    exact h
  have : ((ihom X).obj Z).Quasicategory := functorSimplicialSet_quasicategory X Z
  have h₀ := (areHomotopic_iff_areLeftHomotopic (uncurry f) (uncurry g)).1 h'
  have h₁ := (areLeftHomotopic_curry_iff (uncurry f) (uncurry g)).2 h₀
  change AreLeftHomotopic (curry (uncurry f)) (curry (uncurry g)) at h₁
  rw [curry_uncurry, curry_uncurry] at h₁
  exact (areHomotopic_iff_areLeftHomotopic f g).2 h₁

end

end HigherToposTheory
