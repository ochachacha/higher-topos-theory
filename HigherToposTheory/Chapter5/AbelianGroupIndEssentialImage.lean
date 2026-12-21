module

public import HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
public import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import HigherToposTheory.Chapter4.CofinalComposition
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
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

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AbelianGroupIndEssentialImage

/-- Transport a colimit cone to a homotopic base diagram, with an isomorphism
of the two apices in the homotopy category of the target. -/
theorem exists_colimitDiagram_of_areHomotopic_base {I C : SSet.{u}} [C.Quasicategory]
    {q : simplicialRightCone I ⟶ C} (hq : IsColimitDiagram q) {b : I ⟶ C}
    (h : AreHomotopic (simplicialRightConeDiagram.app I ≫ q) b) :
    ∃ r : simplicialRightCone I ⟶ C, simplicialRightConeDiagram.app I ≫ r = b ∧
      IsColimitDiagram r ∧ Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
        SSet.HomotopyCategory.mk (colimitConeApex r)) := by
  let i := simplicialRightConeDiagram.app I
  let p := simplicialRightConePoint.app I
  let face (K : SSet.{u}) (v : coherentIso.{u} _⦋0⦌) :=
    lift (𝟙 K) (SSet.const v)
  have natural {K L : SSet.{u}} (f : K ⟶ L) (v : coherentIso.{u} _⦋0⦌) :
      f ≫ face L v = face K v ≫ (f ▷ coherentIso.{u}) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [face, SSet.comp_const]
  let : Mono i := LeanFormalizations.Quasicategories.mono_inl _ _
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  obtain ⟨L, l₀, lI⟩ := exists_coherentCylinder_extension_of_mono i q H h₀
  let r := face (simplicialRightCone I) coherentIso.x₁ ≫ L
  have hb : i ≫ r = b := by
    rw [← Category.assoc, natural, Category.assoc, lI]
    exact h₁
  have hr : AreHomotopic q r := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder L l₀ rfl)
  refine ⟨r, hb, (isColimitDiagram_iff_of_areHomotopic hr).1 hq, ?_⟩
  let k := lift (SSet.const (simplicialRightConeVertex I)) (𝟙 coherentIso.{u}) ≫ L
  have endpoint (v : coherentIso.{u} _⦋0⦌) :
      k.app (op ⦋0⦌) v = SSet.yonedaEquiv (p ≫ face (simplicialRightCone I) v ≫ L) := by
    calc
      k.app (op ⦋0⦌) v = SSet.yonedaEquiv ((SSet.const v : Δ[0] ⟶ _) ≫ k) := by
        rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      _ = _ := ?_
    congr 1
    dsimp only [k]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [p, face, simplicialRightConeVertex, SSet.comp_const, ← SSet.yonedaEquiv_symm_zero]
  have hk₀ : k.app (op ⦋0⦌) coherentIso.x₀ = colimitConeApex q := by
    rw [endpoint, l₀]
    rfl
  have hk₁ : k.app (op ⦋0⦌) coherentIso.x₁ = colimitConeApex r := endpoint _
  let e := (coherentIso.hom.map k).ofEq hk₀ hk₁
  let : IsIso (SSet.HomotopyCategory.homMk e) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨(coherentIso.invStructHom.map k).ofEq rfl⟩
  exact ⟨asIso (SSet.HomotopyCategory.homMk e)⟩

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
