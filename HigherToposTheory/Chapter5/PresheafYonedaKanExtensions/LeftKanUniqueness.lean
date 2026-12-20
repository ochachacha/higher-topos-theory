module

public import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.LeftKanExtension

open PointwiseKanExtension FullInclusionKanExtension

noncomputable section

private theorem fullyFaithfulOfTrivial {X Y : SSet.{u}}
    (r : X ⟶ Y) (hr : trivialKanFibrations r) :
    Nonempty (mapHomotopyCategory r).FullyFaithful := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  have he := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences r
    (categoricalEquivalence_of_rlp_monomorphisms hr)
  exact ((SimplicialMap.isGeometricEquivalence_iff r).1 he).1.ordinary

private theorem areHomotopic_iff_iso {A D : SSet.{u}} (F G : A ⟶ D) :
    AreHomotopic F G ↔
      Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G)) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  rfl

private theorem reflectsHomotopy_of_trivialPre {A B D : SSet.{u}} {i : A ⟶ B}
    (hi : trivialKanFibrations ((pre i).app D)) {F G : B ⟶ D}
    (h : AreHomotopic (i ≫ F) (i ≫ G)) : AreHomotopic F G := by
  obtain ⟨ff⟩ := fullyFaithfulOfTrivial _ hi
  obtain ⟨e⟩ := (areHomotopic_iff_iso _ _).1 h
  apply (areHomotopic_iff_iso _ _).2
  refine ⟨ff.preimageIso ?_⟩
  change HomotopyCategory.mk (((pre i).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)) ≅
    HomotopyCategory.mk (((pre i).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ G))
  simpa only [functionSpaceVertexEquiv_pre] using e

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_zeroFiber
    {Q D : SSet.{u}} [Q.Quasicategory] [D.Quasicategory]
    (p : Q ⟶ Δ[1]) {F G : Q ⟶ D}
    (hF : IsLeftKanFromZeroFiber p F) (hG : IsLeftKanFromZeroFiber p G)
    (h : AreHomotopic ((fullSubcategory Q (zeroVertices p)).ι ≫ F)
      ((fullSubcategory Q (zeroVertices p)).ι ≫ G)) : AreHomotopic F G := by
  let P := zeroVertices p
  let j := (fullSubcategory Q P).ι
  let d := terminal.from D
  let b := terminal.from Q
  let s := sectionSpaceRestriction j d b
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ b)
  let e := terminalSectionSpaceIso (D := D) b
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hd : categoricalFibrations d :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  let X := pointwiseExtensions P d b
  let Y := commaColimitDiagrams P d b
  let r := pointwiseRestriction P d b
  let form (K : Q ⟶ D) := e.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ K)
  have form_val (K : Q ⟶ D) : (strictSectionVertexEquiv d b (form K)).val = K := by
    apply (functionSpaceVertexEquiv Q D).injective
    rw [strictSectionVertex_projection]
    change (e.inv ≫ e.hom).app (op ⦋0⦌) (functionSpaceVertexEquiv Q D K) = _
    rw [Iso.inv_hom_id]
    rfl
  let lift (K : Q ⟶ D) (hK : IsLeftKanFromZeroFiber p K) : (X : SSet.{u}) _⦋0⦌ :=
    ⟨form K, (mem_pointwiseExtensions_vertex P d b _).2 (by
      rw [form_val]
      simpa only [terminal.comp_from] using (isLeftKanFromZeroFiber_iff_pointwise p K).1 hK)⟩
  let x := lift F hF
  let y := lift G hG
  let c := Y.ι ≫ e₀.hom
  have compare (K : Q ⟶ D) (hK : IsLeftKanFromZeroFiber p K) :
      ((r ≫ c).app (op ⦋0⦌) (lift K hK)) = functionSpaceVertexEquiv _ _ (j ≫ K) := by
    change (r ≫ Y.ι ≫ e₀.hom).app _ _ = _
    rw [pointwiseRestriction_ι_assoc]
    change (X.ι ≫ s ≫ e₀.hom).app _ _ = _
    rw [terminalSectionSpaceIso_restriction]
    rw [← Category.assoc X.ι e.hom, NatTrans.comp_app, types_comp_apply]
    change ((pre j).app D).app (op ⦋0⦌) ((e.inv ≫ e.hom).app _ (functionSpaceVertexEquiv _ _ K)) = _
    rw [e.inv_hom_id]
    exact functionSpaceVertexEquiv_pre j K
  obtain ⟨er⟩ := fullyFaithfulOfTrivial r (trivialKanFibrations_pointwiseRestriction P d b hd)
  let : InnerFibration d := ⟨mem_innerFibrations (terminal.from D)⟩
  let : (sectionSpace d (j ≫ b)).Quasicategory := quasicategory_sectionSpace_of_innerFibration d _
  obtain ⟨eY⟩ := (isFullyFaithful_fullSubcategory_ι (commaColimitObjects P d b)).ordinary
  obtain ⟨e₀F⟩ := fullyFaithfulOfTrivial e₀.hom (trivialKanFibrations.of_isIso _)
  obtain ⟨eh⟩ := (areHomotopic_iff_iso _ _).1 h
  have eh' : (mapHomotopyCategory c).obj ((mapHomotopyCategory r).obj (HomotopyCategory.mk x)) ≅
      (mapHomotopyCategory c).obj ((mapHomotopyCategory r).obj (HomotopyCategory.mk y)) := by
    change HomotopyCategory.mk ((r ≫ c).app _ x) ≅ HomotopyCategory.mk ((r ≫ c).app _ y)
    rw [compare F hF, compare G hG]
    exact eh
  let ex := er.preimageIso (eY.preimageIso (e₀F.preimageIso eh'))
  have ex' := (mapHomotopyCategory (X.ι ≫ e.hom)).mapIso ex
  apply (areHomotopic_iff_iso _ _).2
  refine ⟨?_⟩
  change HomotopyCategory.mk ((e.inv ≫ e.hom).app _ (functionSpaceVertexEquiv _ _ F)) ≅
    HomotopyCategory.mk ((e.inv ≫ e.hom).app _ (functionSpaceVertexEquiv _ _ G)) at ex'
  rw [e.inv_hom_id] at ex'
  exact ex'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Left Kan extension targets are naturally equivalent when the displayed
source diagrams are naturally equivalent and the attaching map is the same. -/
theorem areHomotopic_target_of_leftKan {A B D : SSet.{u}} [D.Quasicategory]
    {δ : A ⟶ B} {F G : A ⟶ D} (a : LeftExtension δ F) (b : LeftExtension δ G)
    (ha : a.IsLeftKan) (hb : b.IsLeftKan) (h : AreHomotopic F G) :
    AreHomotopic a.target b.target := by
  let i := quasicategoryReplacementUnit.app (LeftExtensionCylinder δ)
  have hi : innerAnodyneExtensions i := innerAnodyneExtensions_quasicategoryReplacementUnit _
  let : Mono i := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  obtain ⟨q⟩ := ((hi (terminal.from (Δ[1] : SSet.{u})) (mem_innerFibrations _)).sq_hasLift (show CommSq (LeftExtensionCylinder.projection δ) i
    (terminal.from (Δ[1] : SSet.{u})) (terminal.from _) from ⟨terminal.hom_ext _ _⟩)).exists_lift
  let p := q.l
  obtain ⟨F', hF', hKF'⟩ := ha.exists_factorization_diagram p i hi.categoricalEquivalence q.fac_left
  obtain ⟨G', hG', hKG'⟩ := hb.exists_factorization_diagram p i hi.categoricalEquivalence q.fac_left
  let j := (fullSubcategory _ (zeroVertices p)).ι
  have h₀ := reflectsHomotopy_of_trivialPre
    (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison i q.fac_left hi)) (F := j ≫ F') (G := j ≫ G') (by
      rw [sourceComparison_ι_assoc, sourceComparison_ι_assoc, hF', hG']
      change AreHomotopic (LeftExtensionCylinder.sourceIn δ ≫ a.toCylinder)
        (LeftExtensionCylinder.sourceIn δ ≫ b.toCylinder)
      simpa only [LeftExtension.sourceIn_toCylinder] using h)
  have h₁ := (areHomotopic_of_zeroFiber p hKF' hKG' h₀).comp_left (LeftExtensionCylinder.targetIn δ ≫ i)
  simpa only [Category.assoc, hF', hG', LeftExtension.targetIn_toCylinder] using h₁

end

end HigherToposTheory.LeftKanExtension
