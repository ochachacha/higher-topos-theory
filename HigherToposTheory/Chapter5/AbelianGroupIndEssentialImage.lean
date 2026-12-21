module

public import HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
public import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.Order.Shrink

/-!
# Small colimits in the abelian-group nerve

This supplies the colimit of a density diagram reindexed by a small cofinal
filtered poset, for the Ind comparison in HTT Warning 5.3.5.16 (April 2017,
printed p. 410).
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

namespace HigherToposTheory.AbelianGroupIndEssentialImage

/-- Every actual diagram of lifted small ordinary shape in the abelian-group
nerve has a colimit cone with exactly that base. -/
theorem exists_colimitDiagram_of_small_shape {I : Type} [SmallCategory I]
    (d : nerve (AsSmall.{1} I) ⟶ nerve FiniteLoopIndObstruction.Ab) :
    ∃ q : simplicialRightCone (nerve (AsSmall.{1} I)) ⟶ nerve FiniteLoopIndObstruction.Ab,
      simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q := by
  let F : AsSmall.{1} I ⥤ FiniteLoopIndObstruction.Ab :=
    (nerveFunctor.fullyfaithful.preimage (X := Cat.of (AsSmall.{1} I))
      (Y := Cat.of FiniteLoopIndObstruction.Ab) d).toFunctor
  have hF : nerveMap F = d := nerveFunctor.fullyfaithful.map_preimage
    (X := Cat.of (AsSmall.{1} I)) (Y := Cat.of FiniteLoopIndObstruction.Ab) d
  let e : I ≌ AsSmall.{1} I := AsSmall.equiv
  let a : ModuleCat.{0} ℤ ≌ FiniteLoopIndObstruction.Ab := AsSmall.equiv
  let G := e.functor ⋙ F ⋙ a.inverse
  let c := a.functor.mapCocone ((colimit.cocone G).whisker e.inverse)
  have hc : IsColimit c :=
    isColimitOfPreserves a.functor ((colimit.isColimit G).whiskerEquivalence e.symm)
  let α : (e.inverse ⋙ G) ⋙ a.functor ≅ F :=
    Functor.isoWhiskerRight
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
        Functor.leftUnitor _) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F a.counitIso ≪≫ F.rightUnitor
  let cF := (Cocone.precompose α.inv).obj c
  have hcF : IsColimit cF := (IsColimit.precomposeHomEquiv α.symm c).symm hc
  exact ⟨nerveCoconeDiagram cF, (nerveCoconeDiagram_inl cF).trans hF,
    (isColimitDiagram_nerveCoconeDiagram_iff cF).2 ⟨hcF⟩⟩

private noncomputable def nerveShrinkPosetIso (A : Type 1) [PartialOrder A] [Small.{0} A] :
    nerve (AsSmall.{1} (Shrink.{0} A)) ≅ nerve A := by
  let o := orderIsoShrink.{0} A
  let e : AsSmall.{1} (Shrink.{0} A) ≌ A := AsSmall.equiv.symm.trans o.symm.equivalence
  refine nerveFunctor.mapIso (Cat.isoOfEquiv (C := Cat.of (AsSmall.{1} (Shrink.{0} A)))
    (D := Cat.of A) e ?_ ?_ ?_ ?_)
  · intro x
    change AsSmall.up.obj (o (o.symm (AsSmall.down.obj x))) = x
    rw [o.apply_symm_apply]
    rfl
  · intro x
    exact o.symm_apply_apply x
  · intro x
    exact ULift.ext (Subsingleton.elim _ _)
  · intro x
    exact Subsingleton.elim (α := (e.functor.obj (e.inverse.obj x) ⟶ x)) _ _

open AbelianGroupInfinityIndComparison in
/-- The actual density index of a printed Ind-object has a cofinal filtered
poset of lifted small shape. Its diagram of included generators in the
abelian-group nerve has a literal colimit cone. -/
theorem exists_colimitDiagram_of_printedInd_density
    {X : (printedPresheaves base) _⦋0⦌} (hX : IsIndObject base Cardinal.aleph0.{0} X) :
    ∃ (I : Type) (_ : PartialOrder I)
      (i : nerve (AsSmall.{1} I) ⟶ printedYonedaDensityIndex base X)
      (q : simplicialRightCone (nerve (AsSmall.{1} I)) ⟶ nerve FiniteLoopIndObstruction.Ab),
      IsKappaFiltered (nerve (AsSmall.{1} I)) Cardinal.aleph0.{0} ∧ IsCofinal i ∧
        simplicialRightConeDiagram.app _ ≫ q =
          i ≫ printedYonedaDensityProjection base X ≫ inclusionNerve ∧ IsColimitDiagram q := by
  let : FunctorToTypes.Small.{0} (printedYonedaDensityIndex base X) :=
    printedYonedaDensityIndex_degreewiseSmall base X
  obtain ⟨A, hA, hsmall, j, hfiltered, hj⟩ :=
    exists_small_cofinal_filteredPoset hX.isKappaFiltered_printedYonedaDensityIndex
  let e := nerveShrinkPosetIso A
  let i := e.hom ≫ j
  obtain ⟨q, hbase, hq⟩ := exists_colimitDiagram_of_small_shape
    (i ≫ printedYonedaDensityProjection base X ≫ inclusionNerve)
  exact ⟨Shrink.{0} A, inferInstance, i, q, (isKappaFiltered_iff_of_iso e _).2 hfiltered,
    IsCofinal.comp (isCofinal_of_isIso e.hom) hj, hbase, hq⟩

end HigherToposTheory.AbelianGroupIndEssentialImage
