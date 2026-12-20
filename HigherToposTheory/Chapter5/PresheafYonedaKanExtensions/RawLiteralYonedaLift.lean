module

import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.PresheafLiteralYonedaReduction
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.RawHomLabelEquivalence
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.EnrichedHomDiagrams
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all HigherToposTheory.Chapter5.PrintedYoneda

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

open PresheafAmbient EnrichedHomDiagrams
open PresheafValueUniverse (rawLiftedLabel rawLiftedLabel_hom rawSpacesValueUniverseLift
  rawSpacesValueUniverseLift_liftedSimplicialNerveMap)
open SimplicialCategoryUniverse (liftedCoherentSimplex liftedCoherentSimplex_pair)
open SimplicialCategoryProduct (pair)

private abbrev R := NativeCoherentOpposite.revForward

set_option backward.isDefEq.respectTransparency false in
private theorem joint_simplex {A : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    (g : A ⟶ simplicialNerveFunctor.obj C)
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) (d : SimplexCategoryᵒᵖ)
    (a : A.op.obj d) (b : A.obj d) :
    (joint g hC).app d (ULift.up a, ULift.up b) =
      (pair (R.{u} d.unop ≫ NativeCoherentOpposite.opHom (g.app d (opObjEquiv a)))
        (g.app d b)).comp SSet.{u} (coherentTwoVariableHom C hC) := by
  let L := SSet.uliftFunctor.{u+1,u}
  have hμ := uliftTensor_app d (X := A.op) (Y := A)
    (ULift.up.{u+1} a : (L.obj A.op).obj d) (ULift.up.{u+1} b : (L.obj A).obj d)
  change ((nervePair g).app d ((Functor.LaxMonoidal.μ L A.op A).app d
    (ULift.up a, ULift.up b)).down).comp SSet.{u} (coherentTwoVariableHom C hC) = _
  rw [hμ, nervePair_simplex]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedYonedaBifunctor_rawValueLift (A : SSet.{u}) :
    liftedYonedaBifunctor.{u,w} A ≫ rawSpacesValueUniverseLift.{u,w} =
      joint (smallBaseUnit.{u,w} A) (YonedaEnrichedLiftSpan.lift_kanHom A) := by
  let S := SmallBase.{u,w} A
  let U := SSet.uliftFunctor.{max (u+1) w+1,u+1}
  let L := SSet.uliftFunctor.{u+1,u}
  let C := realizationSingularCategory A
  let g : A ⟶ simplicialNerveFunctor.obj C := topologicalCoherentRealizationAdjunction.unit.app A
  let P := SimplicialCategoryProduct.obj (NativeCoherentOpposite.O C) C
  let F : EnrichedFunctor SSet.{u} P KanCat.{u} := coherentTwoVariableHom C (rsKan A)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩, ⟨y⟩⟩
  let a : A.op.obj d := opObjEquiv.symm (opObjEquiv x).down.down
  let b : A.obj d := y.down.down
  let s : cosimplicialThickening.{u}.obj d.unop ⟶ C := g.app d (opObjEquiv a)
  let t : cosimplicialThickening.{u}.obj d.unop ⟶ C := g.app d b
  let q : cosimplicialThickening.{u}.obj d.unop ⟶ P := pair (R.{u} d.unop ≫ NativeCoherentOpposite.opHom s) t
  have h₁ : (yonedaLiftIndexMap.{u,w} A).app d (ULift.up x) = (ULift.up (ULift.up a) : (U.obj (L.obj A.op)).obj d) := rfl
  have h₂ : (refinementIso.{u,w} (L.obj A)).hom.app d (ULift.up y) = (ULift.up (ULift.up b) : (U.obj (L.obj A)).obj d) := rfl
  have h₃ := uliftTensor_app d (X := L.obj A.op) (Y := L.obj A)
    (ULift.up (ULift.up a) : (U.obj (L.obj A.op)).obj d)
    (ULift.up (ULift.up b) : (U.obj (L.obj A)).obj d)
  have hleft : ((liftedYonedaBifunctor.{u,w} A ≫ rawSpacesValueUniverseLift.{u,w}).app d)
      (ULift.up x, ULift.up y) =
        (liftedCoherentSimplex.{u,max (u+1) w} q).comp _ (rawLiftedLabel.{u,w} F) := by
    unfold liftedYonedaBifunctor
    change (rawSpacesValueUniverseLift.{u,w}).app d (ULift.up
      ((uncurry (printedYonedaEmbedding A)).app d
        ((Functor.LaxMonoidal.μ U (L.obj A.op) (L.obj A)).app d
          (((yonedaLiftIndexMap.{u,w} A).app d (ULift.up x)), ((refinementIso.{u,w} (L.obj A)).hom.app d (ULift.up y)))).down)) = _
    rw [h₁, h₂, h₃, ← EnrichedHomDiagrams.joint_topologicalCoherentRealizationAdjunction_unit]
    change (rawSpacesValueUniverseLift.{u,w}).app d
      (ULift.up ((joint g (rsKan A)).app d (ULift.up a, ULift.up b))) = _
    rw [joint_simplex g (rsKan A) d a b]
    exact rawSpacesValueUniverseLift_liftedSimplicialNerveMap F d q
  rw [hleft, joint_simplex]
  have hs : (smallBaseUnit.{u,w} A).app d (opObjEquiv x) =
      liftedCoherentSimplex.{u,max (u+1) w} s := by
    change liftedCoherentSimplex.{u,max (u+1) w} (g.app d (opObjEquiv x).down.down) = _
    exact congrArg (fun z : A.obj d ↦ liftedCoherentSimplex.{u,max (u+1) w}
      (d := d.unop) (g.app d z)) (Equiv.apply_symm_apply SSet.opObjEquiv _).symm
  have ht : (smallBaseUnit.{u,w} A).app d y = liftedCoherentSimplex.{u,max (u+1) w} t := rfl
  rw [hs, ht, rawLiftedLabel_hom C (rsKan A), ← EnrichedFunctor.comp_assoc]
  let C' := SimplicialCategoryUniverse.lift.{u,max (u+1) w} C
  let P' := SimplicialCategoryProduct.obj (NativeCoherentOpposite.O C') C'
  let E : EnrichedFunctor SSet.{max (u+1) w} P' KanCat.{max (u+1) w} :=
    coherentTwoVariableHom C' (PresheafValueUniverse.kanLiftHom C (rsKan A))
  exact congrArg (fun k : cosimplicialThickening.{max (u+1) w}.obj d.unop ⟶ P' ↦
    k.comp SSet.{max (u+1) w} E) (liftedCoherentSimplex_pair.{u,max (u+1) w} C s t)

/-- The actual change of Kan values carries the original printed Yoneda to
the printed Yoneda of its precisely lifted source. -/
theorem areHomotopic_yoneda_valueUniverseLift (A : SSet.{u}) :
    AreHomotopic ((refinementIso.{u,w} ((SSet.uliftFunctor.{u+1,u}).obj A)).hom ≫
      yoneda.{u,max (u+1) w+1} A ≫ presheafValueUniverseLift.{u,w} A)
      (printedYonedaEmbedding (SmallBase.{u,w} A)) :=
  areHomotopic_yoneda_valueUniverseLift_of_raw A (liftedYonedaBifunctor_rawValueLift A)

end

end HigherToposTheory
