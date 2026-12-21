module

public import HigherToposTheory.Chapter5.FiniteLoopIndTransport
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AbelianGroupDiscretePresheafFaithfulness
import HigherToposTheory.Chapter5.AbelianGroupGeneratorDiagramsCoherence
import HigherToposTheory.Chapter5.AbelianGroupIndEssentialImage
import all HigherToposTheory.Chapter5.IndDensityClassifierComparison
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

universe u

/-- An ordinary natural isomorphism gives a homotopy of nerve maps whose
components are equivalences, not just a simplicial cylinder. -/
private theorem areHomotopic_nerveMap_of_natIso {C D : Type u}
    [Category.{u} C] [Category.{u} D] {F G : C ⥤ D} (α : F ≅ G) :
    AreHomotopic (nerveMap F) (nerveMap G) := by
  refine IndDensityClassifierComparison.areHomotopic_of_pointwise_invertible_cylinder
    (nerveNatTransCylinder α.hom) (ι₀_nerveNatTransCylinder α.hom)
    (ι₁_nerveNatTransCylinder α.hom) ?_
  intro x
  obtain ⟨c, rfl⟩ := (nerveEquiv (C := C)).symm.surjective x
  let i := α.app c
  obtain ⟨h₀⟩ := (nerve.nonempty_compStruct_iff i.hom i.inv (𝟙 _)).2 i.hom_inv_id
  obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff i.inv i.hom (𝟙 _)).2 i.inv_hom_id
  rw [nerve.edgeMk_id] at h₀ h₁
  let invEdge : (nerve.edgeMk i.hom).InvStruct := ⟨nerve.edgeMk i.inv, h₀, h₁⟩
  refine ⟨invEdge.ofEq ?_⟩
  change ComposableArrows.mk₁ i.hom = SSet.yonedaEquiv
    (IntervalCorrespondence.intervalEdge (nerveEquiv.symm c) ≫ nerveNatTransCylinder α.hom)
  rw [nerveNatTransCylinder_eq]
  refine ComposableArrows.ext₁ (by rfl) (by rfl) ?_
  change i.hom = 𝟙 _ ≫ (F.map (𝟙 c) ≫ i.hom) ≫ 𝟙 _
  simp only [F.map_id, Category.id_comp, Category.comp_id]

/-- Naturality of the nerve counit identifies the ordinary functor with the
functor induced by its nerve, after composing with the two counit functors. -/
private theorem nerveCounit_naturality {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) :
    mapHomotopyCategory (nerveMap F) ⋙
        (nerveFunctorCompHoFunctorIso.hom.app (Cat.of D)).toFunctor =
      (nerveFunctorCompHoFunctorIso.hom.app (Cat.of C)).toFunctor ⋙ F :=
  congrArg Cat.Hom.toFunctor (nerveFunctorCompHoFunctorIso.hom.naturality F.toCatHom)

/-- Between maps from an ordinary nerve into a quasicategory categorically
equivalent to an ordinary nerve, a natural isomorphism on homotopy categories
lifts to a homotopy of the actual simplicial maps. -/
theorem areHomotopic_of_mapHomotopyCategory_iso_of_nerve_equivalence
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {Y : SSet.{u}} [Y.Quasicategory] (e : nerve D ⟶ Y)
    (he : SimplicialMap.IsCategoricalEquivalence e) {f g : nerve C ⟶ Y}
    (α : mapHomotopyCategory f ≅ mapHomotopyCategory g) : AreHomotopic f g := by
  obtain ⟨r, _, hre⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he.categoricalEquivalences
  let F : C ⥤ D :=
    (nerveFunctor.fullyfaithful.preimage (X := Cat.of C) (Y := Cat.of D) (f ≫ r)).toFunctor
  let G : C ⥤ D :=
    (nerveFunctor.fullyfaithful.preimage (X := Cat.of C) (Y := Cat.of D) (g ≫ r)).toFunctor
  have hF : nerveMap F = f ≫ r :=
    nerveFunctor.fullyfaithful.map_preimage (X := Cat.of C) (Y := Cat.of D) _
  have hG : nerveMap G = g ≫ r :=
    nerveFunctor.fullyfaithful.map_preimage (X := Cat.of C) (Y := Cat.of D) _
  have β : mapHomotopyCategory (nerveMap F) ≅ mapHomotopyCategory (nerveMap G) := by
    rw [hF, hG]
    have hcomp (k : nerve C ⟶ Y) :
        mapHomotopyCategory (k ≫ r) = mapHomotopyCategory k ⋙ mapHomotopyCategory r :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_comp k r)
    rw [hcomp f, hcomp g]
    exact Functor.isoWhiskerRight α (mapHomotopyCategory r)
  let counitC := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of C))
  let counitD := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of D))
  have γ : counitC.functor ⋙ F ≅ counitC.functor ⋙ G :=
    (eqToIso (nerveCounit_naturality F)).symm ≪≫
      Functor.isoWhiskerRight β counitD.functor ≪≫ eqToIso (nerveCounit_naturality G)
  have δ : F ≅ G := (counitC.congrLeft (E := D)).fullyFaithfulInverse.preimageIso γ
  have hfg : AreHomotopic (f ≫ r) (g ≫ r) := by
    rw [← hF, ← hG]
    exact areHomotopic_nerveMap_of_natIso δ
  have hr : AreHomotopic (r ≫ e) (𝟙 Y) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hre
  have hf : AreHomotopic ((f ≫ r) ≫ e) f := by
    simpa only [Category.assoc, Category.comp_id] using hr.comp_left f
  have hg : AreHomotopic ((g ≫ r) ≫ e) g := by
    simpa only [Category.assoc, Category.comp_id] using hr.comp_left g
  exact hf.symm.trans ((hfg.comp_right e).trans hg)

open AbelianGroupInfinityIndComparison in
set_option backward.isDefEq.respectTransparency false in
/-- A natural isomorphism on the homotopy categories of the evaluated
generator diagrams gives a coherent comparison of the original generators. -/
theorem generatorComparison_of_evaluated_homotopyCategory_iso
    (α : mapHomotopyCategory (uncurry (printedYonedaEmbedding base)) ≅
      mapHomotopyCategory (uncurry (inclusionNerve ≫ discreteRestrictedYoneda))) :
    AreHomotopic (printedYonedaEmbedding base) (inclusionNerve ≫ discreteRestrictedYoneda) := by
  let d : GeneratorDiagramDomain ≅ nerve (AsSmall.{1} FGᵒᵖ × AsSmall.{1} FG) :=
    MonoidalCategory.tensorIso (oppositeBaseIso ≪≫ nerveAsSmallIso.{0, 0, 1} FGᵒᵖ)
      (nerveAsSmallIso.{0, 0, 1} FG) ≪≫ (nerveProdIso _ _).symm
  let i : (zeroTruncatedSpaces.{0} : SSet.{1}) ⟶ spaces.{0} := zeroTruncatedSpaces.ι
  let e := typesNerveIso.hom ≫ discreteSpacesToZeroTruncated.{0}
  have he : SimplicialMap.IsCategoricalEquivalence e :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso typesNerveIso.hom).comp
      discreteSpacesToZeroTruncated_isCategoricalEquivalence
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hi.ordinary
  have hcomp {X Y Z : SSet.{1}} (p : X ⟶ Y) (q : Y ⟶ Z) :
      mapHomotopyCategory (p ≫ q) = mapHomotopyCategory p ⋙ mapHomotopyCategory q :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp p q)
  let f := d.inv ≫ printedGeneratorZeroTruncated
  let g := d.inv ≫ restrictedGeneratorZeroTruncated
  have β : mapHomotopyCategory f ≅ mapHomotopyCategory g := by
    apply (ff.whiskeringRight _).preimageIso
    change mapHomotopyCategory f ⋙ mapHomotopyCategory i ≅
      mapHomotopyCategory g ⋙ mapHomotopyCategory i
    rw [← hcomp f i, ← hcomp g i]
    dsimp only [f, g, i]
    rw [Category.assoc, Category.assoc, printedGeneratorZeroTruncated_ι,
      restrictedGeneratorZeroTruncated_ι, hcomp, hcomp]
    exact Functor.isoWhiskerLeft (mapHomotopyCategory d.inv) α
  have h := (areHomotopic_of_mapHomotopyCategory_iso_of_nerve_equivalence e he β).comp_left d.hom
  have hs : AreHomotopic printedGeneratorZeroTruncated restrictedGeneratorZeroTruncated := by
    simpa only [f, g, ← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h
  apply generatorComparison_of_uncurry
  simpa only [i, printedGeneratorZeroTruncated_ι, restrictedGeneratorZeroTruncated_ι] using
    hs.comp_right i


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
