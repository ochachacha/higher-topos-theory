module

public import AccessibleFunctorSmallGeneration
public import AccessibilityRankRecognition
public import HigherToposTheory.Chapter5.IndUniversalProperty
public import HigherToposTheory.Chapter5.IndObjectsCharacterization
import all HigherToposTheory.Chapter5.IndUniversalProperty
import all HigherToposTheory.Chapter5.IndEquivalenceCriterion
import all HigherToposTheory.Chapter5.FilteredSections
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# The Ind extension into the original functor category

The small model of the functor category of compact values gives the map to be
extended. The extension uses the original Yoneda corestriction and lands in
the original function space.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint IsKappaSmall)
open scoped Simplicial

universe u v

namespace HigherToposTheory.FunctorAccessibility

open IndUniversalProperty (OriginalCommaIndicesFiltered toRepresentables
  toRepresentables_ι categoricalEquivalences_toRepresentables)

/-- The generator category of the original functors with compact values
has a small model at the enlarged rank. -/
theorem exists_sharpRank_smallModel_compactGeneratorFunctors
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {κ τ : Cardinal.{u}} (h : IsKappaAccessibleQuasicategory C κ)
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ) (hsharp : HasSharpCardinalBound κ τ)
    (hDensity : ∀ (A : SSet.{u}) [A.Quasicategory], OriginalCommaIndicesFiltered A κ) :
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (b : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶
        (ihom K).obj (smallKappaCompactObjects.{u + 1, u, u} C τ : SSet.{u + 1})),
      categoricalEquivalences b := by
  obtain ⟨A, hA, a, ha⟩ := h.exists_small_model_sharpRank_compactObjects hκ hτ hlt hsharp hDensity
  let : A.Quasicategory := hA
  exact exists_smallModel_compactGeneratorFunctors a ha

set_option backward.isDefEq.respectTransparency false in
/-- Extend the original functor-category generator map from the full
essential image of the literal printed Yoneda map. Its restriction factors
through the original generator inclusion by a categorical equivalence. -/
theorem exists_indExtension_of_smallModel_compactGeneratorFunctors
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {A : SSet.{u}} [A.Quasicategory] {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, u} C τ)
    (hDensity : ∀ (B : SSet.{u}) [B.Quasicategory], OriginalCommaIndicesFiltered B τ)
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
      (smallKappaCompactObjects.{u + 1, v, u} C τ : SSet.{u + 1}))
    (hg : categoricalEquivalences g) :
    let i := (smallKappaCompactObjects.{u + 1, v, u} C τ).ι
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (E : (indObjects B τ : SSet.{u + 1}) ⟶ (ihom K).obj C)
      (q : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶
        (ihom K).obj (smallKappaCompactObjects.{u + 1, v, u} C τ : SSet.{u + 1})),
      PreservesSmallKappaFilteredColimits.{u + 1, v, u} E τ ∧
        categoricalEquivalences q ∧ printedIndYoneda B hτ ≫ E = q ≫ (ihom K).map i := by
  let i := (smallKappaCompactObjects.{u + 1, v, u} C τ).ι
  obtain ⟨B, hB, b, hb⟩ := exists_smallModel_compactGeneratorFunctors (K := K) g hg
  let : B.Quasicategory := hB
  let L := (SSet.uliftFunctor.{u + 1, u}).obj B
  let : L.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 hB
  let R := IndUniversalProperty.representables B hτ
  let : (R : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let y := toRepresentables (A := B) hτ
  have hy := categoricalEquivalences_toRepresentables (A := B) hτ
  obtain ⟨y', hyy', hy'y⟩ := (categoricalEquivalences_iff_exists_inverse y).1 hy
  have hy' := (categoricalEquivalences_iff_exists_inverse y').2 ⟨y, hy'y, hyy'⟩
  let q := y ≫ y' ≫ b
  let f := y' ≫ b ≫ (ihom K).map i
  obtain ⟨E, hE, hKan⟩ := IndUniversalProperty.exists_isPointwiseLeftKan_of_originalCommaIndicesFiltered
    hτ (hasSmallKappaFilteredColimits_functor K hC) (hDensity B) f
  refine ⟨B, hB, E, q, ?_, categoricalEquivalences.comp_mem _ _ hy
    (categoricalEquivalences.comp_mem _ _ hy' hb), ?_⟩
  · intro J _ hJ c hc
    exact IndUniversalProperty.preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan hτ hKan hJ c hc
  · rw [← toRepresentables_ι (A := B) hτ, Category.assoc, hE]
    simp only [f, q, Category.assoc]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 5.4.4.3 on the original functor category, given
filteredness of the original Ind-Yoneda comma indices. The chosen regular
rank is sharply above the input rank in the universe of the small shapes. -/
theorem exists_sharpRank_indEquivalence_functor_of_densityFiltered
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h : IsKappaAccessibleQuasicategory C κ)
    (hDensity : ∀ {τ : Cardinal.{u}}, τ.IsRegular →
      ∀ (B : SSet.{u}) [B.Quasicategory], OriginalCommaIndicesFiltered B τ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ HasSharpCardinalBound κ τ ∧ IsKappaSmall K τ ∧
      IsKappaAccessibleQuasicategory ((ihom K).obj C) τ := by
  obtain ⟨τ, hτ, hlt, hsharp, hK⟩ := exists_sharpCardinalForSmallShape K hκ
  obtain ⟨A, hA, a, ha⟩ := h
  let : A.Quasicategory := hA
  let E := (indObjects A κ : SSet.{u + 1})
  let O := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let : E.Quasicategory := fullSubcategory_quasicategory _
  let : FunctorToTypes.Small.{u} O := fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (A.op.obj d)))
  obtain ⟨e, hae, hea⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
  have he : categoricalEquivalences e := (categoricalEquivalences_iff_exists_inverse e).2 ⟨a, hea, hae⟩
  have hκC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ := by
    intro J _ hJ d
    exact exists_colimitDiagram_of_categoricalEquivalences ha
      (hasSmallKappaFilteredColimits_indObjects A κ hJ) d
  have hC := (show IsKappaAccessibleQuasicategory C κ from ⟨A, hA, a, ha⟩)
  obtain ⟨G, hG, g, hg⟩ := hC.exists_small_model_sharpRank_compactObjects hκ hτ hlt hsharp (hDensity hκ)
  let : G.Quasicategory := hG
  obtain ⟨hτC, hgen⟩ := hC.sharpRank_generates_original hκ hτ hlt hsharp (hDensity hκ)
  let P : ObjectProperty C.HomotopyCategory := fun y ↦
    IsSmallKappaCompact.{u + 1, u, u} (SSet.const (SSet.HomotopyCategory.objEquiv y)) τ
  let D := (fullSubcategory C P : SSet.{u + 1})
  let i := (fullSubcategory C P).ι
  let i' := (ihom K).map i
  let X := (ihom K).obj C
  let : D.Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨B, hB, F, q, hF, hq, hrestriction⟩ :=
    exists_indExtension_of_smallModel_compactGeneratorFunctors (K := K) hτ hτC (hDensity hτ) g hg
  let : B.Quasicategory := hB
  let L := (SSet.uliftFunctor.{u + 1, u}).obj B
  let : L.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 hB
  let f := printedIndYoneda B hτ ≫ F
  have hf : f = q ≫ i' := hrestriction
  have hff : SimplicialMap.IsFullyFaithful f := by
    apply (fullyFaithful_iff_geometric f).2
    intro x y
    rw [hf, rightMappingSpaceMap_comp_book]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((fullyFaithful_iff_geometric q).1
        ((isCategoricalEquivalence_iff_ff_essSurj q).1
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hq)).1 x y)
      ((fullyFaithful_iff_geometric i').1 (isFullyFaithful_ihom_map_fullSubcategory K C P) _ _)
  have hcompact (x : L _⦋0⦌) :
      IsKappaCompactVertex.{u, u, u + 1} τ (f.app (op ⦋0⦌) x) := by
    rw [hf]
    let z := q.app (op ⦋0⦌) x
    let diagram := (functionSpaceVertexEquiv K D).symm z
    have hz : SSet.const ((q ≫ i').app (op ⦋0⦌) x) = diagramPoint (diagram ≫ i) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      change i'.app (op ⦋0⦌) z = functionSpaceVertexEquiv K C (diagram ≫ i)
      rw [← functionSpaceVertexEquiv_post, show functionSpaceVertexEquiv K D diagram = z from
        Equiv.apply_symm_apply _ _]
    have hc : IsSmallKappaCompact.{u + 1, u, u} (SSet.const ((q ≫ i').app (op ⦋0⦌) x)) τ := by
      rw [hz]
      exact isSmallKappaCompact_compactGeneratorDiagram hτ hK hτC diagram
    intro J _ hJ c hc'
    let : J.Quasicategory := hJ.1
    exact (isColimitDiagram_corepresentingSpaces_iff _ _).1 (hc hJ c hc')
  have hgenerate : GeneratesUnderSmallKappaFilteredColimits.{u, u, u + 1} f τ := by
    intro S hreplete hclosed himage x
    let H := (functionSpaceVertexEquiv K C).symm x
    obtain ⟨_, _, _, T, hT, r, hFilter, _, hc, hbase, htip⟩ :=
      smallGeneration_of_sharpRank (indObjects A κ).ι e he hκ hτ hlt hsharp hK hκC g hg H
        (fun w ↦ by simpa only [SSet.const_comp] using hgen (H.app (op ⦋0⦌) w))
    let p := functionSpaceDiagramPoint H
    let c := simplicialRightConeFunctor.map r ≫ joinCommaCone i' p
    have hx : colimitConeApex c = x := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app T ≫ c) = x
      rw [htip]
      exact Equiv.apply_symm_apply _ _ |>.trans (Equiv.apply_symm_apply _ _)
    rw [← hx]
    let : FunctorToTypes.Small.{u} T := hT
    apply hclosed hFilter c hc
    intro z
    rw [hbase]
    let d := (r ≫ pullback.snd (simplicialOvercategoryProjection p) i').app (op ⦋0⦌) z
    let : (SSet.mapHomotopyCategory q).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hq
    obtain ⟨v, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory q)
      (SSet.HomotopyCategory.mk d)
    let y := SSet.HomotopyCategory.objEquiv v
    exact hreplete ⟨(eqToIso (congrArg (fun k : L ⟶ X ↦
      SSet.HomotopyCategory.mk (k.app (op ⦋0⦌) y)) hf)) ≪≫
        (SSet.mapHomotopyCategory i').mapIso iso⟩ (himage y)
  have hPres (z : (indObjects B τ : SSet.{u + 1}) _⦋0⦌) : HasIndYonedaPresentation hτ z :=
    hasIndYonedaPresentation_of_filteredDensity hτ z ((hDensity hτ B) z.val
      ((mem_indObjects_obj_zero _ _ _).1 z.property))
  have hcont : IndCriterionPreservesSmallKappaFilteredColimits.{u, u, u + 1} F τ := by
    intro J _ hJ c hc
    exact hF hJ c hc
  have hEq := (printedInd_equivalenceCriterion_of_presentations hτ F
    (hasSmallKappaFilteredColimits_functor K hτC) hcont hPres).2.2
    ⟨hff, fun x ↦ hcompact (ULift.up x), hgenerate⟩
  exact ⟨τ, hτ, hlt, hsharp, hK, B, hB, F, hEq.categoricalEquivalences⟩

/-- The comparison between the opposite of the original density index
and the original pointed classifier suffices for the printed functor
category proposition. -/
theorem exists_sharpRank_indEquivalence_functor_of_classifierComparison
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h : IsKappaAccessibleQuasicategory C κ)
    (compare : ∀ (A : SSet.{u}) [A.Quasicategory] (X : (printedPresheaves A) _⦋0⦌),
      LeftFibrationCovariantZigzag (Over.mk (SSet.opFunctor.map (printedYonedaDensityProjection A X)))
        (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap A X)))) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ HasSharpCardinalBound κ τ ∧ IsKappaSmall K τ ∧
      IsKappaAccessibleQuasicategory ((ihom K).obj C) τ :=
  exists_sharpRank_indEquivalence_functor_of_densityFiltered hκ h
    (fun _ A _ x hx ↦ (isKappaFiltered_densityIndex_iff_of_classifierComparison (compare A x)).2 hx)

end HigherToposTheory.FunctorAccessibility
