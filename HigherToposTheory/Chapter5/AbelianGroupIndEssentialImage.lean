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

/-- The base and the cone point are disjoint: the join color sends them to
opposite endpoints of `Δ[1]`. -/
private theorem mono_coneBaseAndPoint (I : SSet.{u}) :
    Mono (coprod.desc (simplicialRightConeDiagram.app I) (simplicialRightConePoint.app I)) := by
  let P : SSet.{u} := Δ[0]
  let i : I ⟶ simplicialRightCone I := simplicialRightConeDiagram.app I
  let p : P ⟶ simplicialRightCone I := simplicialRightConePoint.app I
  let j := coprod.desc i p
  have hi : Mono i := LeanFormalizations.Quasicategories.mono_inl I P
  have hp : Mono p := LeanFormalizations.Quasicategories.mono_inr I P
  apply (NatTrans.mono_iff_mono_app j).2
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).2
  let d := op ⦋n⦌
  let l := (coprod.inl : I ⟶ I ⨿ P).app d
  let r := (coprod.inr : P ⟶ I ⨿ P).app d
  have hd : IsColimit (BinaryCofan.mk l r) :=
    mapIsColimitOfPreservesOfIsColimit ((evaluation _ (Type u)).obj d) _ _ (coprodIsCoprod I P)
  have hcover (x : (I ⨿ P).obj d) : (∃ a, l a = x) ∨ (∃ b, r b = x) := by
    change x ∈ Set.range l ∪ Set.range r
    rw [show Set.range l ∪ Set.range r = Set.univ from
      ((Types.binaryCofan_isColimit_iff _).1 ⟨hd⟩).2.2.sup_eq_top]
    trivial
  have hl (a : I.obj d) : j.app d (l a) = i.app d a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc i p) d) a
  have hr (b : P.obj d) : j.app d (r b) = p.app d b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc i p) d) b
  have hne (a : I.obj d) (b : P.obj d) : i.app d a ≠ p.app d b := by
    intro e
    change i.app (op ⦋n⦌) a = p.app (op ⦋n⦌) b at e
    have he : SSet.yonedaEquiv.symm a ≫ i = SSet.yonedaEquiv.symm b ≫ p := by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, e]
    have hcolor := congrArg (fun f ↦ f ≫ LeanFormalizations.Quasicategories.color I P) he
    change (SSet.yonedaEquiv.symm a ≫ LeanFormalizations.Quasicategories.simplicialJoinInl I P) ≫
      LeanFormalizations.Quasicategories.color I P =
        (SSet.yonedaEquiv.symm b ≫ LeanFormalizations.Quasicategories.simplicialJoinInr I P) ≫
          LeanFormalizations.Quasicategories.color I P at hcolor
    rw [Category.assoc, Category.assoc, LeanFormalizations.Quasicategories.inl_color,
      LeanFormalizations.Quasicategories.inr_color,
      LeanFormalizations.Quasicategories.pre_endpoint,
      LeanFormalizations.Quasicategories.pre_endpoint] at hcolor
    exact LeanFormalizations.Quasicategories.endpoints_ne n hcolor
  intro x y e
  rcases hcover x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcover y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [hl, hl] at e
    exact congrArg l ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hi d) e)
  · rw [hl, hr] at e
    exact (hne _ _ e).elim
  · rw [hr, hl] at e
    exact (hne _ _ e.symm).elim
  · rw [hr, hr] at e
    exact congrArg r ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hp d) e)

/-- Change the base of a colimit cone along a coherent homotopy while keeping
its apex map fixed. -/
private theorem exists_colimitDiagram_of_areHomotopic_base_fixed_apex {I C : SSet.{u}}
    [C.Quasicategory] {q : simplicialRightCone I ⟶ C} (hq : IsColimitDiagram q) {b : I ⟶ C}
    (h : AreHomotopic (simplicialRightConeDiagram.app I ≫ q) b) :
    ∃ r : simplicialRightCone I ⟶ C, simplicialRightConeDiagram.app I ≫ r = b ∧
      IsColimitDiagram r ∧ simplicialRightConePoint.app I ≫ r = simplicialRightConePoint.app I ≫ q := by
  let P : SSet.{u} := Δ[0]
  let i : I ⟶ simplicialRightCone I := simplicialRightConeDiagram.app I
  let p : P ⟶ simplicialRightCone I := simplicialRightConePoint.app I
  let j := coprod.desc i p
  let face (K : SSet.{u}) (v : coherentIso.{u} _⦋0⦌) := lift (𝟙 K) (SSet.const v)
  have natural {K L : SSet.{u}} (f : K ⟶ L) (v : coherentIso.{u} _⦋0⦌) :
      f ≫ face L v = face K v ≫ (f ▷ coherentIso.{u}) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [face, SSet.comp_const]
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  change face I coherentIso.x₀ ≫ H = i ≫ q at h₀
  change face I coherentIso.x₁ ≫ H = b at h₁
  -- The cylinder varies on the base and is constant on the cone point.
  let D := mapIsColimitOfPreservesOfIsColimit (tensorRight coherentIso.{u})
    (coprod.inl : I ⟶ I ⨿ P) (coprod.inr : P ⟶ I ⨿ P) (coprodIsCoprod I P)
  let K : (I ⨿ P) ⊗ coherentIso.{u} ⟶ C := D.desc (BinaryCofan.mk H (fst P _ ≫ p ≫ q))
  have hKi : (coprod.inl ▷ coherentIso.{u}) ≫ K = H := BinaryCofan.IsColimit.inl_desc D _ _
  have hKp : (coprod.inr ▷ coherentIso.{u}) ≫ K = fst P _ ≫ p ≫ q :=
    BinaryCofan.IsColimit.inr_desc D _ _
  have hK : face (I ⨿ P) coherentIso.x₀ ≫ K = j ≫ q := by
    apply coprod.hom_ext
    · rw [← Category.assoc, natural, Category.assoc, hKi, h₀]
      rw [coprod.inl_desc_assoc]
    · rw [← Category.assoc, natural, Category.assoc, hKp]
      rw [coprod.inr_desc_assoc]
      simp [face]
  let : Mono j := mono_coneBaseAndPoint I
  obtain ⟨L, l₀, lJ⟩ := exists_coherentCylinder_extension_of_mono j q K hK
  let r := face (simplicialRightCone I) coherentIso.x₁ ≫ L
  have restrict {T : SSet.{u}} (a : T ⟶ I ⨿ P) :
      (a ≫ j) ≫ r = face T coherentIso.x₁ ≫ (a ▷ coherentIso.{u}) ≫ K := by
    change (a ≫ j) ≫ face _ _ ≫ L = _
    rw [← Category.assoc, natural, Category.assoc, comp_whiskerRight_assoc, lJ]
  have hr : AreHomotopic q r := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder L l₀ rfl)
  refine ⟨r, ?_, (isColimitDiagram_iff_of_areHomotopic hr).1 hq, ?_⟩
  · have hi := restrict (coprod.inl : I ⟶ I ⨿ P)
    rw [show coprod.inl ≫ j = i from coprod.inl_desc _ _, hKi, h₁] at hi
    exact hi
  · have hp := restrict (coprod.inr : P ⟶ I ⨿ P)
    rw [show coprod.inr ≫ j = p from coprod.inr_desc _ _, hKp] at hp
    simpa only [face, lift_fst_assoc, Category.id_comp] using hp

open AbelianGroupSmallFilteredPresentation AbelianGroupRestrictedYonedaColimit in
set_option backward.isDefEq.respectTransparency false in
/-- Given the coherent comparison on generators, the actual restricted Yoneda
presheaf of every small abelian group is a printed Ind-object. -/
theorem isIndObject_discreteRestrictedYoneda
    (hY : AreHomotopic (printedYonedaEmbedding base) (inclusionNerve ≫ discreteRestrictedYoneda))
    (A : FiniteLoopIndObstruction.Ab) :
    IsIndObject base Cardinal.aleph0.{1}
      (discreteRestrictedYoneda.app (op ⦋0⦌) (nerveEquiv.symm A)) := by
  let M := AsSmall.down.obj A
  let p : nerve (Index M) ⟶ (SSet.uliftFunctor.{1, 0}).obj base :=
    (nerveAsSmallIso.{0, 0, 1} (Stages M)).inv ≫
      SSet.uliftFunctor.{1, 0}.map (nerveMap (representatives M))
  obtain ⟨r, hrb, hr, hra⟩ := exists_colimitDiagram_of_areHomotopic_base_fixed_apex
    (I := nerve (Index M)) (presentation_discreteRestrictedYoneda_isColimitDiagram M)
    (b := p ≫ printedYonedaEmbedding base)
    (by rw [presentation_discreteRestrictedYoneda_base]; exact hY.symm.comp_left p)
  apply HasFilteredYonedaPresentation.isIndObject
  refine ⟨nerve (Index M), index_degreewiseSmall M, index_isKappaFiltered M, p, r, hrb, hr, ?_⟩
  rw [hra, presentation_discreteRestrictedYoneda_apex, Equiv.apply_symm_apply]
  rfl

end HigherToposTheory.AbelianGroupIndEssentialImage
