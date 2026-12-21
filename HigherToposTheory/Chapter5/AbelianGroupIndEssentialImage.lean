module

public import HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
public import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter5.AbelianGroupRestrictedYonedaColimit
import HigherToposTheory.Chapter5.FilteredStageUnion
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

/-- An actual nerve diagram of lifted small ordinary shape is represented by
an ordinary functor with an ordinary colimit cocone. -/
theorem exists_ordinaryColimit_of_small_shape {I : Type} [SmallCategory I]
    (d : nerve (AsSmall.{1} I) ⟶ nerve FiniteLoopIndObstruction.Ab) :
    ∃ (F : AsSmall.{1} I ⥤ FiniteLoopIndObstruction.Ab) (c : Cocone F),
      nerveMap F = d ∧ Nonempty (IsColimit c) := by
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
  exact ⟨F, cF, hF, ⟨hcF⟩⟩

/-- Every actual diagram of lifted small ordinary shape in the abelian-group
nerve has a colimit cone with exactly that base. -/
theorem exists_colimitDiagram_of_small_shape {I : Type} [SmallCategory I]
    (d : nerve (AsSmall.{1} I) ⟶ nerve FiniteLoopIndObstruction.Ab) :
    ∃ q : simplicialRightCone (nerve (AsSmall.{1} I)) ⟶ nerve FiniteLoopIndObstruction.Ab,
      simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q := by
  obtain ⟨F, cF, hF, ⟨hcF⟩⟩ := exists_ordinaryColimit_of_small_shape d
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

open AbelianGroupInfinityIndComparison

private theorem exists_small_poset_of_printedInd_density
    {X : (printedPresheaves base) _⦋0⦌} (hX : IsIndObject base Cardinal.aleph0.{0} X) :
    ∃ (I : Type) (_ : PartialOrder I)
      (i : nerve (AsSmall.{1} I) ⟶ printedYonedaDensityIndex base X),
      IsKappaFiltered (nerve (AsSmall.{1} I)) Cardinal.aleph0.{0} ∧ IsCofinal i := by
  let : FunctorToTypes.Small.{0} (printedYonedaDensityIndex base X) :=
    printedYonedaDensityIndex_degreewiseSmall base X
  obtain ⟨A, hA, hsmall, j, hfiltered, hj⟩ :=
    exists_small_cofinal_filteredPoset hX.isKappaFiltered_printedYonedaDensityIndex
  let e := nerveShrinkPosetIso A
  exact ⟨Shrink.{0} A, inferInstance, e.hom ≫ j, (isKappaFiltered_iff_of_iso e _).2 hfiltered,
    IsCofinal.comp (isCofinal_of_isIso e.hom) hj⟩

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
  obtain ⟨I, _, i, hI, hi⟩ := exists_small_poset_of_printedInd_density hX
  obtain ⟨q, hbase, hq⟩ := exists_colimitDiagram_of_small_shape
    (i ≫ printedYonedaDensityProjection base X ≫ inclusionNerve)
  exact ⟨I, inferInstance, i, q, hI, hi, hbase, hq⟩

set_option backward.isDefEq.respectTransparency false in
/-- Given the coherent comparison on generators, every printed Ind-object is
isomorphic in the ambient presheaf homotopy category to the actual restricted
Yoneda presheaf of a small abelian group. -/
theorem exists_discreteRestrictedYoneda_iso_of_isIndObject
    (hY : AreHomotopic (printedYonedaEmbedding base) (inclusionNerve ≫ discreteRestrictedYoneda))
    {X : (printedPresheaves base) _⦋0⦌} (hX : IsIndObject base Cardinal.aleph0.{1} X) :
    ∃ A : FiniteLoopIndObstruction.Ab, Nonempty
      (SSet.HomotopyCategory.mk (discreteRestrictedYoneda.app (op ⦋0⦌) (nerveEquiv.symm A)) ≅
        SSet.HomotopyCategory.mk X) := by
  have hX₀ : IsIndObject base Cardinal.aleph0.{0} X :=
    (isKappaFiltered_lift_iff.{1, 0, 1} _ _).1 (by simpa only [Cardinal.lift_aleph0] using hX)
  obtain ⟨I, _, i, hI, hi⟩ := exists_small_poset_of_printedInd_density hX₀
  have hI₀ : IsKappaFiltered (nerve I) Cardinal.aleph0.{0} :=
    (isKappaFiltered_iff_shared _ _).2 ((isKappaFiltered_ulift_iff (nerve I) _).1
      ((isKappaFiltered_iff_shared _ _).1
        ((isKappaFiltered_iff_of_iso (nerveAsSmallIso.{0, 0, 1} I) _).2 hI)))
  let : CategoryTheory.IsFiltered I := isFiltered_poset_of_isKappaFiltered_nerve hI₀
  let p := i ≫ printedYonedaDensityProjection base X
  obtain ⟨F, c, hF, ⟨hc⟩⟩ := exists_ordinaryColimit_of_small_shape (p ≫ inclusionNerve)
  let q := nerveCoconeDiagram c ≫ discreteRestrictedYoneda
  have hq : IsColimitDiagram q :=
    AbelianGroupRestrictedYonedaColimit.nerveCoconeDiagram_discreteRestrictedYoneda_isColimitDiagram hc
  have hqb : simplicialRightConeDiagram.app _ ≫ q = p ≫ (inclusionNerve ≫ discreteRestrictedYoneda) := by
    change simplicialJoinInl (nerve (AsSmall.{1} I)) Δ[0] ≫
      (nerveCoconeDiagram c ≫ discreteRestrictedYoneda) = _
    rw [← Category.assoc, nerveCoconeDiagram_inl, hF, Category.assoc]
  obtain ⟨r, hrb, hr, ⟨e⟩⟩ := exists_colimitDiagram_of_areHomotopic_base hq
    (by rw [hqb]; exact hY.symm.comp_left p)
  let t := simplicialRightConeFunctor.map i ≫ printedYonedaDensityCone base X
  have ht : IsColimitDiagram t :=
    (hi.isColimitDiagram_reindex_iff _).2 (isColimitDiagram_printedYonedaDensityCone base X)
  have htb : simplicialRightConeDiagram.app _ ≫ t = p ≫ printedYonedaEmbedding base := by
    dsimp only [t, p]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
      printedYonedaDensityCone_diagram]
    rfl
  obtain ⟨f⟩ := isomorphic_colimitConeApex_of_same_base hr ht (hrb.trans htb.symm)
  have hqApex : colimitConeApex q =
      discreteRestrictedYoneda.app (op ⦋0⦌) (nerveEquiv.symm c.pt) := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ (nerveCoconeDiagram c ≫ discreteRestrictedYoneda)) = _
    rw [← Category.assoc, nerveCoconeDiagram_inr, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have htApex : colimitConeApex t = X := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
      (simplicialRightConeFunctor.map i ≫ printedYonedaDensityCone base X)) = X
    have h := (simplicialRightConePoint.naturality i).symm
    change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map i =
      𝟙 (Δ[0] : SSet.{1}) ≫ simplicialRightConePoint.app _ at h
    rw [← Category.assoc, h, Category.id_comp, printedYonedaDensityCone_apex, SSet.yonedaEquiv_const]
  exact ⟨c.pt, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hqApex.symm) ≪≫ e ≪≫ f ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk htApex)⟩⟩

end HigherToposTheory.AbelianGroupIndEssentialImage
