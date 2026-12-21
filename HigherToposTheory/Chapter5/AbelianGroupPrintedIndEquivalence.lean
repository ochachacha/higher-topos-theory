module

public import HigherToposTheory.Chapter5.FiniteLoopIndTransport
import HigherToposTheory.Chapter5.AbelianGroupDiscretePresheafFaithfulness
import HigherToposTheory.Chapter5.AbelianGroupIndEssentialImage
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# The comparison with the printed Ind-subcategory for abelian groups

This is the comparison step for HTT Warning 5.3.5.16 (April 2017, printed
p. 410). The hypotheses concern the actual discrete restricted Yoneda map,
its image in the printed presheaf quasicategory, and the printed generators.
-/

public section

open CategoryTheory MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.AbelianGroupPrintedIndEquivalence

open AbelianGroupInfinityIndComparison (base discreteRestrictedYoneda inclusionNerve)
open FiniteLoopIndTransport (printedInd generatorMap liftedBase functionSpaceInd)
open FiniteLoopIndObstruction (loop)
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)

/-- The inclusion of the literal printed Ind-subcategory. -/
abbrev printedIndInclusion : printedInd ⟶ printedPresheaves base :=
  (indObjects base Cardinal.aleph0.{1}).ι

/-- Corestrict discrete restricted Yoneda to the literal printed Ind-subcategory. -/
noncomputable def restrictedYonedaToPrintedInd
    (hInd : ∀ x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌,
      IsIndObject base Cardinal.aleph0.{1} (discreteRestrictedYoneda.app (op ⦋0⦌) x)) :
    nerve FiniteLoopIndObstruction.Ab ⟶ printedInd :=
  Subcomplex.lift discreteRestrictedYoneda
    (range_le_fullSubcategory_of_vertices
      (fun F ↦ IsIndObject base Cardinal.aleph0.{1} (HomotopyCategory.objEquiv F))
      discreteRestrictedYoneda hInd)

@[reassoc (attr := simp)]
theorem restrictedYonedaToPrintedInd_ι
    (hInd : ∀ x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌,
      IsIndObject base Cardinal.aleph0.{1} (discreteRestrictedYoneda.app (op ⦋0⦌) x)) :
    restrictedYonedaToPrintedInd hInd ≫ printedIndInclusion = discreteRestrictedYoneda :=
  Subcomplex.lift_ι _ _

/-- The actual corestriction is a categorical equivalence if discrete restricted Yoneda
is fully faithful and every printed Ind-vertex is isomorphic in the ambient homotopy
category to a discrete restricted Yoneda vertex. -/
theorem restrictedYonedaToPrintedInd_isCategoricalEquivalence
    (hFF : SimplicialMap.IsFullyFaithful discreteRestrictedYoneda)
    (hInd : ∀ x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌,
      IsIndObject base Cardinal.aleph0.{1} (discreteRestrictedYoneda.app (op ⦋0⦌) x))
    (hEss : ∀ y : printedInd _⦋0⦌, ∃ x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌,
      Nonempty (HomotopyCategory.mk (discreteRestrictedYoneda.app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk (printedIndInclusion.app (op ⦋0⦌) y))) :
    SimplicialMap.IsCategoricalEquivalence (restrictedYonedaToPrintedInd hInd) := by
  let q := restrictedYonedaToPrintedInd hInd
  have : (printedPresheaves base).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : printedInd.Quasicategory := fullSubcategory_quasicategory _
  have hi : SimplicialMap.IsFullyFaithful printedIndInclusion := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hi.ordinary
  have hq : q ≫ printedIndInclusion = discreteRestrictedYoneda := restrictedYonedaToPrintedInd_ι hInd
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q).2
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse q).2
  constructor
  · constructor
    intro y
    obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨x, ⟨e⟩⟩ := hEss v
    refine ⟨HomotopyCategory.mk x, ⟨ff.preimageIso ?_⟩⟩
    have hx : printedIndInclusion.app (op ⦋0⦌) (q.app (op ⦋0⦌) x) =
        discreteRestrictedYoneda.app (op ⦋0⦌) x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋0⦌)) x
    change HomotopyCategory.mk (printedIndInclusion.app (op ⦋0⦌) (q.app (op ⦋0⦌) x)) ≅
      HomotopyCategory.mk (printedIndInclusion.app (op ⦋0⦌) v)
    exact eqToIso (congrArg HomotopyCategory.mk hx) ≪≫ e
  · intro x y
    let f := LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y
    let i := LeanFormalizations.Quasicategories.rightMappingSpaceMap printedIndInclusion (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
    let : IsIso i := by
      exact isIso_rightMappingSpaceMap_fullSubcategory_ι
        (C := printedPresheaves base)
        (fun F ↦ IsIndObject base Cardinal.aleph0.{1} (HomotopyCategory.objEquiv F))
        (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
    have hcomp : SimplicialMap.IsFullyFaithful (q ≫ printedIndInclusion) := hq.symm ▸ hFF
    have hm := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      (q ≫ printedIndInclusion)).1 hcomp x y
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hm
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (printedIndInclusion.app (op ⦋0⦌) (q.app (op ⦋0⦌) x))
      (printedIndInclusion.app (op ⦋0⦌) (q.app (op ⦋0⦌) y))
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1
      ((categoricalEquivalences.cancel_right_of_respectsIso f i).1
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan (f ≫ i)).2 hm))

/-- Homotopies between diagrams in the printed Ind-subcategory may be checked in
its ambient presheaf quasicategory. -/
private theorem areHomotopic_of_comp_printedIndInclusion {K : SSet.{1}}
    {f g : K ⟶ printedInd}
    (h : AreHomotopic (f ≫ printedIndInclusion) (g ≫ printedIndInclusion)) :
    AreHomotopic f g := by
  let j := (ihom K).map printedIndInclusion
  have : (printedPresheaves base).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : printedInd.Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom K).obj printedInd).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom K).obj (printedPresheaves base)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hjIso : IsIso (toFullVertexImage j) := by
    have hi := ihom_comp_fullSubcategory_toFullVertexImage_isIso (K := K)
      (fun F ↦ IsIndObject base Cardinal.aleph0.{1} (HomotopyCategory.objEquiv F)) (𝟙 printedInd)
    change IsIso (toFullVertexImage ((ihom K).map (𝟙 printedInd ≫ printedIndInclusion))) at hi
    rw [Category.id_comp] at hi
    exact hi
  have hj : SimplicialMap.IsFullyFaithful j :=
    (isCategoricalEquivalence_toFullVertexImage_iff j).1 (.of_isIso _)
  obtain ⟨ff⟩ := hj.ordinary
  obtain ⟨i⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  apply Quotient.sound
  refine ⟨ff.preimageIso ?_⟩
  change HomotopyCategory.mk (j.app (op ⦋0⦌) (functionSpaceVertexEquiv K printedInd f)) ≅
    HomotopyCategory.mk (j.app (op ⦋0⦌) (functionSpaceVertexEquiv K printedInd g))
  dsimp only [j]
  rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post]
  exact i

/-- An actual inverse to the corestriction, with the printed generators compared
as maps of simplicial sets. The generator comparison in the premise is ambient. -/
theorem exists_reverse_printedIndEquivalence
    (hFF : SimplicialMap.IsFullyFaithful discreteRestrictedYoneda)
    (hInd : ∀ x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌,
      IsIndObject base Cardinal.aleph0.{1} (discreteRestrictedYoneda.app (op ⦋0⦌) x))
    (hEss : ∀ y : printedInd _⦋0⦌, ∃ x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌,
      Nonempty (HomotopyCategory.mk (discreteRestrictedYoneda.app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk (printedIndInclusion.app (op ⦋0⦌) y)))
    (hGen : AreHomotopic (printedYonedaEmbedding base) (inclusionNerve ≫ discreteRestrictedYoneda)) :
    ∃ E : printedInd ⟶ nerve FiniteLoopIndObstruction.Ab,
      SimplicialMap.IsCategoricalEquivalence E ∧
      AreHomotopic (restrictedYonedaToPrintedInd hInd ≫ E) (𝟙 _) ∧
      AreHomotopic (E ≫ restrictedYonedaToPrintedInd hInd) (𝟙 _) ∧
      AreHomotopic (generatorMap ≫ E) inclusionNerve := by
  let q := restrictedYonedaToPrintedInd hInd
  have : (printedPresheaves base).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : printedInd.Quasicategory := fullSubcategory_quasicategory _
  have hq := restrictedYonedaToPrintedInd_isCategoricalEquivalence hFF hInd hEss
  obtain ⟨E, hqE, hEq⟩ := (categoricalEquivalences_iff_exists_inverse q).1 hq.categoricalEquivalences
  refine ⟨E, (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences E).2
    ((categoricalEquivalences_iff_exists_inverse E).2 ⟨q, hEq, hqE⟩),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hqE,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hEq, ?_⟩
  have hg : AreHomotopic generatorMap (inclusionNerve ≫ q) := by
    apply areHomotopic_of_comp_printedIndInclusion
    rw [Category.assoc, restrictedYonedaToPrintedInd_ι hInd]
    exact (printedIndYoneda_ι base Cardinal.isRegular_aleph0).symm ▸ hGen
  exact (hg.comp_right E).trans (by
    simpa only [Category.assoc, Category.comp_id] using
      (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hqE).comp_left inclusionNerve))

/-- Under the four comparison hypotheses, there is a loop in the printed Ind-subcategory
that is not a filtered colimit of loops in the image of the actual printed generator map. -/
theorem exists_loop_no_filteredColimit
    (hFF : SimplicialMap.IsFullyFaithful discreteRestrictedYoneda)
    (hInd : ∀ x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌,
      IsIndObject base Cardinal.aleph0.{1} (discreteRestrictedYoneda.app (op ⦋0⦌) x))
    (hEss : ∀ y : printedInd _⦋0⦌, ∃ x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌,
      Nonempty (HomotopyCategory.mk (discreteRestrictedYoneda.app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk (printedIndInclusion.app (op ⦋0⦌) y)))
    (hGen : AreHomotopic (printedYonedaEmbedding base) (inclusionNerve ≫ discreteRestrictedYoneda)) :
    ∃ b : loop ⟶ printedInd,
      ∀ {J : SSet.{1}}, IsKappaFiltered J Cardinal.aleph0.{1} →
        ∀ q : simplicialRightCone J ⟶ functionSpaceInd,
          q.app (op ⦋0⦌) (simplicialRightConeVertex J) = functionSpaceVertexEquiv loop printedInd b →
          (∀ v : J _⦋0⦌, ∃ a : loop ⟶ liftedBase,
            (simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v =
              functionSpaceVertexEquiv loop printedInd (a ≫ generatorMap)) →
          ¬ IsColimitDiagram q := by
  obtain ⟨E, hE, _, _, hgen⟩ := exists_reverse_printedIndEquivalence hFF hInd hEss hGen
  obtain ⟨b, _, hb⟩ := FiniteLoopIndTransport.exists_loop_no_filteredColimit E hE hgen (n := 2) (by decide)
  exact ⟨b, hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- The generator comparison gives the actual abelian-group model of printed
Ind, with the specified inclusion of finitely generated groups. -/
theorem exists_reverse_printedIndEquivalence_of_generatorComparison
    (hGen : AreHomotopic (printedYonedaEmbedding base) (inclusionNerve ≫ discreteRestrictedYoneda)) :
    ∃ E : printedInd ⟶ nerve FiniteLoopIndObstruction.Ab,
      SimplicialMap.IsCategoricalEquivalence E ∧
        AreHomotopic (generatorMap ≫ E) inclusionNerve := by
  have hInd (x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌) :
      IsIndObject base Cardinal.aleph0.{1} (discreteRestrictedYoneda.app (op ⦋0⦌) x) := by
    obtain ⟨A, rfl⟩ := (nerveEquiv (C := FiniteLoopIndObstruction.Ab)).symm.surjective x
    exact AbelianGroupIndEssentialImage.isIndObject_discreteRestrictedYoneda hGen A
  have hEss (y : printedInd _⦋0⦌) :
      ∃ x : (nerve FiniteLoopIndObstruction.Ab) _⦋0⦌,
        Nonempty (HomotopyCategory.mk (discreteRestrictedYoneda.app (op ⦋0⦌) x) ≅
          HomotopyCategory.mk (printedIndInclusion.app (op ⦋0⦌) y)) := by
    have hy : IsIndObject base Cardinal.aleph0.{1} (printedIndInclusion.app (op ⦋0⦌) y) :=
      (mem_fullSubcategory_obj_zero
        (fun F ↦ IsIndObject base Cardinal.aleph0.{1} (HomotopyCategory.objEquiv F))
        y.val).1 y.property
    obtain ⟨A, hA⟩ := AbelianGroupIndEssentialImage.exists_discreteRestrictedYoneda_iso_of_isIndObject hGen hy
    exact ⟨nerveEquiv.symm A, hA⟩
  obtain ⟨E, hE, _, _, hCompat⟩ := exists_reverse_printedIndEquivalence
    AbelianGroupInfinityIndComparison.discreteRestrictedYoneda_isFullyFaithful hInd hEss hGen
  exact ⟨E, hE, hCompat⟩

/-- For every divisor greater than one, the original finite loop gives the
failure of filtered generation once the two generator functors are compared. -/
theorem exists_rationalDivisionLoop_of_generatorComparison
    (hGen : AreHomotopic (printedYonedaEmbedding base) (inclusionNerve ≫ discreteRestrictedYoneda))
    {n : ℕ} (hn : 1 < n) :
    ∃ (E : printedInd ⟶ nerve FiniteLoopIndObstruction.Ab) (b : loop ⟶ printedInd),
      SimplicialMap.IsCategoricalEquivalence E ∧
      AreHomotopic (generatorMap ≫ E) inclusionNerve ∧
      Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv loop
        (nerve FiniteLoopIndObstruction.Ab) (b ≫ E)) ≅
        HomotopyCategory.mk (FiniteLoopIndObstruction.rationalLoopVertex n)) ∧
      ∀ {J : SSet.{1}}, IsKappaFiltered J Cardinal.aleph0.{1} →
        ∀ q : simplicialRightCone J ⟶ functionSpaceInd,
          q.app (op ⦋0⦌) (simplicialRightConeVertex J) = functionSpaceVertexEquiv loop printedInd b →
          (∀ v : J _⦋0⦌, ∃ a : loop ⟶ liftedBase,
            (simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v =
              functionSpaceVertexEquiv loop printedInd (a ≫ generatorMap)) →
          ¬ IsColimitDiagram q := by
  obtain ⟨E, hE, hCompat⟩ := exists_reverse_printedIndEquivalence_of_generatorComparison hGen
  obtain ⟨b, hb, hNoColimit⟩ := FiniteLoopIndTransport.exists_loop_no_filteredColimit E hE hCompat hn
  exact ⟨E, b, hE, hCompat, hb, hNoColimit⟩

end HigherToposTheory.AbelianGroupPrintedIndEquivalence
