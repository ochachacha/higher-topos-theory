module

public import AccessibilityRankChangeCover
public import HigherToposTheory.Chapter5.IndUniversalProperty
import all HigherToposTheory.Chapter5.IndUniversalProperty
public import HigherToposTheory.Chapter5.IndEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndEquivalenceCriterion
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.CompactPresheaves
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import all HigherToposTheory.Chapter5.FilteredSections
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open IndUniversalProperty (OriginalCommaIndicesFiltered representativeVertices representables)

set_option backward.isDefEq.respectTransparency false in
/-- The recognition direction of HTT 5.4.2.2 on the original category,
using filteredness of the literal printed Ind density slices. It constructs
the extension and proves that the resulting map from Ind is an equivalence. -/
theorem exists_printedInd_equivalence_of_small_compact_model
    {A : SSet.{u}} [A.Quasicategory] {C : SSet.{u + 1}} [C.Quasicategory]
    {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, u} C τ)
    (hDensity : OriginalCommaIndicesFiltered A τ)
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ (smallKappaCompactObjects.{u + 1, v, u} C τ : SSet.{u + 1}))
    (hg : categoricalEquivalences g)
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (d : K ⟶ (smallKappaCompactObjects.{u + 1, v, u} C τ : SSet.{u + 1})) (c : simplicialRightCone K ⟶ C),
      IsKappaFiltered K τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app K ≫ c = d ≫ (smallKappaCompactObjects.{u + 1, v, u} C τ).ι ∧
      simplicialRightConePoint.app K ≫ c = SSet.const x) :
    ∃ F : (indObjects A τ : SSet.{u + 1}) ⟶ C,
      PreservesSmallKappaFilteredColimits.{u + 1, v, u} F τ ∧ categoricalEquivalences F := by
  let B := (SSet.uliftFunctor.{u + 1, u}).obj A
  let P : ObjectProperty C.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{u + 1, v, u} (SSet.const (SSet.HomotopyCategory.objEquiv x)) τ
  let Q := fullSubcategory C P
  let R := representables A hτ
  let D := (indObjects A τ : SSet.{u + 1})
  let : B.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let : (Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (R : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let j := IndUniversalProperty.toRepresentables (A := A) hτ
  have hj : categoricalEquivalences j := IndUniversalProperty.categoricalEquivalences_toRepresentables hτ
  have hj' : j ≫ R.ι = printedIndYoneda A hτ := IndUniversalProperty.toRepresentables_ι hτ
  obtain ⟨k, hkj, hjk⟩ := (SSet.categoricalEquivalences_iff_exists_inverse j).1 hj
  have hk := (SSet.categoricalEquivalences_iff_exists_inverse k).2 ⟨j, hjk, hkj⟩
  let f₀ := k ≫ g ≫ Q.ι
  obtain ⟨F, hF, hKan⟩ := IndUniversalProperty.exists_isPointwiseLeftKan_of_originalCommaIndicesFiltered
    hτ hC hDensity f₀
  have hcont : PreservesSmallKappaFilteredColimits.{u + 1, v, u} F τ := by
    intro K _ hK c hc
    exact IndUniversalProperty.preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan hτ hKan hK c hc
  let f := printedIndYoneda A hτ ≫ F
  let q := j ≫ k ≫ g
  have hq : categoricalEquivalences q :=
    categoricalEquivalences.comp_mem _ _ hj (categoricalEquivalences.comp_mem _ _ hk hg)
  have hf : f = q ≫ Q.ι := by
    dsimp only [f, q, f₀]
    rw [← hj', Category.assoc, hF]
    simp only [f₀, Category.assoc]
  have hff : SimplicialMap.IsFullyFaithful f := by
    apply (fullyFaithful_iff_geometric f).2
    intro x y
    rw [hf, rightMappingSpaceMap_comp_book]
    have h := (isCategoricalEquivalence_iff_ff_essSurj q).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hq) |>.1
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ ((fullyFaithful_iff_geometric q).1 h x y)
      ((fullyFaithful_iff_geometric Q.ι).1 (isFullyFaithful_fullSubcategory_ι P) _ _)
  have hvertices (x : B _⦋0⦌) :
      IsKappaCompactVertex.{u, v, u + 1} τ (f.app (op ⦋0⦌) x) := by
    rw [hf]
    let y := q.app (op ⦋0⦌) x
    have hsmall : IsSmallKappaCompact.{u + 1, v, u} (SSet.const y.val : Δ[0] ⟶ C) τ :=
      (mem_fullSubcategory_obj_zero P y.val).1 y.property
    intro K _ hK c hc
    let : K.Quasicategory := hK.1
    exact (isColimitDiagram_corepresentingSpaces_iff (SSet.const y.val) c).1 (hsmall hK c hc)
  have hgenerate : GeneratesUnderSmallKappaFilteredColimits.{u, v, u + 1} f τ := by
    intro S hreplete hclosed himage x
    obtain ⟨K, _, d, c, hK, hc, hd, htip⟩ := hgen x
    have hx : colimitConeApex c = x := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) = x
      rw [htip, SSet.yonedaEquiv_const]
    rw [← hx]
    apply hclosed hK c hc
    intro z
    rw [hd]
    let y := d.app (op ⦋0⦌) z
    let : (SSet.mapHomotopyCategory q).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hq
    obtain ⟨w, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory q)
      (SSet.HomotopyCategory.mk y)
    let z' := SSet.HomotopyCategory.objEquiv w
    have h := (SSet.mapHomotopyCategory Q.ι).mapIso e
    exact hreplete ⟨(eqToIso (congrArg (fun t : B ⟶ C ↦
      SSet.HomotopyCategory.mk (t.app (op ⦋0⦌) z')) hf)) ≪≫ h⟩ (himage z')
  have hPres (x : D _⦋0⦌) : HasIndYonedaPresentation hτ x :=
    hasIndYonedaPresentation_of_filteredDensity hτ x (hDensity _ ((mem_indObjects_obj_zero _ _ _).1 x.property))
  have he := (printedInd_equivalenceCriterion_of_presentations hτ F hC hcont hPres).2.2
    ⟨hff, fun x ↦ hvertices (ULift.up x), hgenerate⟩
  exact ⟨F, hcont, he.categoricalEquivalences⟩

/-- HTT Definition 5.4.2.1, with the small generator and the literal
printed Ind-category in its mapping-space universe. -/
@[expose] def IsKappaAccessibleQuasicategory (C : SSet.{u + 1}) (κ : Cardinal.{v}) : Prop :=
  ∃ (A : SSet.{u}) (_ : A.Quasicategory) (e : (indObjects A κ : SSet.{u + 1}) ⟶ C),
    categoricalEquivalences e

/-- The actual right mapping space in the original accessible category
has a model in the value universe. The comparison uses postcomposition
with a categorical inverse of the supplied Ind-equivalence. -/
theorem IsKappaAccessibleQuasicategory.exists_small_rightMappingSpace
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{v}}
    (h : IsKappaAccessibleQuasicategory C κ) (x y : C _⦋0⦌) :
    ∃ (M : SSet.{u}) (f : rightMappingSpace x y ⟶ (SSet.uliftFunctor.{u + 1, u}).obj M),
      simplicialGeometricWeakEquivalences f := by
  obtain ⟨A, _, original, he⟩ := h
  let D := (indObjects A κ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨g, hog, hgo⟩ := (SSet.categoricalEquivalences_iff_exists_inverse original).1 he
  have hg := (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨original, hgo, hog⟩
  have hff := (isCategoricalEquivalence_iff_ff_essSurj g).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hg) |>.1
  let O := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let : FunctorToTypes.Small.{u} O := fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (A.op.obj d)))
  have hsmall := hasSmallFixedVertexSimplices_of_monoToPresheaves (O := O) (indObjects A κ).ι
  let a := g.app (op ⦋0⦌) x
  let b := g.app (op ⦋0⦌) y
  let M := HigherToposTheory.rightMappingSpace a b
  let : FunctorToTypes.Small.{u} M := hsmall.small_rightMappingSpace a b
  let e := (simplicialShrinkLiftIso M).symm
  exact ⟨FunctorToTypes.shrink.{u} M, rightMappingSpaceMap g x y ≫ e.hom,
    simplicialGeometricWeakEquivalences.comp_mem _ _
      ((fullyFaithful_iff_geometric g).1 hff x y) (simplicialGeometricWeakEquivalences.of_isIso _)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sharpRank_compact_presentation_in_ind {A : SSet.{u}} [A.Quasicategory]
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) (hDensity : OriginalCommaIndicesFiltered A κ) :
    let D := (indObjects A κ : SSet.{u + 1})
    let Q := smallKappaCompactObjects.{u + 1, u, u} D τ
    HasSmallKappaFilteredColimits.{u + 1, u, u} D τ ∧
    (∀ x : D _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (Q : SSet.{u + 1})) (e : simplicialRightCone J ⟶ D),
      IsKappaFiltered J τ ∧ IsColimitDiagram e ∧
      simplicialRightConeDiagram.app J ≫ e = d ≫ Q.ι ∧
      simplicialRightConePoint.app J ≫ e = SSet.const x) ∧
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (g : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ (Q : SSet.{u + 1})), categoricalEquivalences g := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let G := U.obj A
  let D := (indObjects A κ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let : FunctorToTypes.Small.{u} G := fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (A.obj d)))
  let : FunctorToTypes.Small.{u} (U.obj A.op) := fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (A.op.obj d)))
  let i := printedIndYoneda A hκ
  have hC : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ :=
    IndUniversalProperty.admitsSmallKappaFilteredColimits_indObjects A κ
  have hsmall : HasSmallFixedVertexSimplices D :=
    hasSmallFixedVertexSimplices_of_monoToPresheaves (O := U.obj A.op) (indObjects A κ).ι
  have hi (x : G _⦋0⦌) : IsSmallKappaCompact.{u + 1, u, u} (SSet.const x ≫ i) κ := by
    rw [SSet.const_comp]
    intro L _ hL c hc
    let : L.Quasicategory := hL.1
    apply (isColimitDiagram_corepresentingSpaces_iff _ _).2
    exact printedIndYoneda_compactVertex hκ x.down hL c hc
  have hgen (x : D _⦋0⦌) : ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (p : K ⟶ G) (c : simplicialRightCone K ⟶ D),
      IsKappaFiltered K κ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app K ≫ c = p ≫ i ∧
      simplicialRightConePoint.app K ≫ c = SSet.const x := by
    have hd := hDensity x.val ((mem_indObjects_obj_zero A κ _).1 x.property)
    obtain ⟨K, hK, hF, p, c, hbase, hc, hx⟩ := hasIndYonedaPresentation_of_filteredDensity hκ x hd
    refine ⟨K, hK, p, c, hF, hc, hbase, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact hx
  obtain ⟨B, g, hB, hg⟩ :=
    exists_small_model_smallKappaCompactObjects_of_sharpRank hκ hτ hsharp hsmall hC i hi hgen
  let : B.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).1 hB
  have hCτ : HasSmallKappaFilteredColimits.{u + 1, u, u} D τ :=
    fun hL d ↦ hC (hL.of_le hκ hlt.le) d
  let Q := smallKappaCompactObjects.{u + 1, u, u} D τ
  have hgenτ (x : D _⦋0⦌) : ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (Q : SSet.{u + 1})) (e : simplicialRightCone J ⟶ D),
      IsKappaFiltered J τ ∧ IsColimitDiagram e ∧
      simplicialRightConeDiagram.app J ≫ e = d ≫ Q.ι ∧
      simplicialRightConePoint.app J ≫ e = SSet.const x := by
    obtain ⟨K, _, p, c, hK, hc, hb, ht⟩ := hgen x
    obtain ⟨J, _, d, e, hJ, he, hb', ht', _⟩ :=
      exists_sharpRankCompactPresentation hτ hsharp hC hK i hi p c hc hb
    exact ⟨J, ‹FunctorToTypes.Small.{u} J›, d, e, hJ, he, hb', ht'.trans ht⟩
  exact ⟨hCτ, hgenτ, B, inferInstance, g, hg⟩

private theorem isKappaCompactVertex_iff_isSmallKappaCompact
    {C : SSet.{u + 1}} [C.Quasicategory] (x : C _⦋0⦌) (τ : Cardinal.{v}) :
    IsKappaCompactVertex.{u, v, u + 1} τ x ↔
      IsSmallKappaCompact.{u + 1, v, u} (SSet.const x) τ := by
  constructor
  · intro h K _ hK c hc
    let : K.Quasicategory := hK.1
    exact (isColimitDiagram_corepresentingSpaces_iff _ _).2 (h hK c hc)
  · intro h K _ hK c hc
    let : K.Quasicategory := hK.1
    exact (isColimitDiagram_corepresentingSpaces_iff _ _).1 (h hK c hc)

private theorem compactVertex_iff_of_equivalence
    {D C : SSet.{u + 1}} [D.Quasicategory] [C.Quasicategory]
    {τ : Cardinal.{v}} {e : D ⟶ C} (he : SimplicialMap.IsCategoricalEquivalence e) (x : D _⦋0⦌) :
    IsKappaCompactVertex.{u, v, u + 1} τ x ↔
      IsKappaCompactVertex.{u, v, u + 1} τ (e.app (op ⦋0⦌) x) := by
  refine ⟨IsKappaCompactVertex.of_equivalence he, ?_⟩
  intro h K _ hK c hc
  have hec := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence he c).2 hc
  exact (geometric_restriction_iff _ _ _).1
    ((compact_test_iff_of_fullyFaithful e ((isCategoricalEquivalence_iff_ff_essSurj e).1 he).1 x c).2
      ((geometric_restriction_iff _ _ _).2 (h hK (c ≫ e) hec)))

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the given equivalence to the full subcategory of compact
objects. Both inclusions are the original full subcategory maps. -/
theorem exists_equivalence_smallKappaCompactObjects
    {D C : SSet.{u + 1}} [D.Quasicategory] [C.Quasicategory] {τ : Cardinal.{v}}
    (e : D ⟶ C) (he : categoricalEquivalences e) :
    let P := smallKappaCompactObjects.{u + 1, v, u} D τ
    let Q := smallKappaCompactObjects.{u + 1, v, u} C τ
    ∃ m : (P : SSet.{u + 1}) ⟶ (Q : SSet.{u + 1}),
      categoricalEquivalences m ∧ m ≫ Q.ι = P.ι ≫ e := by
  let P₀ : ObjectProperty D.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{u + 1, v, u} (SSet.const (SSet.HomotopyCategory.objEquiv x)) τ
  let Q₀ : ObjectProperty C.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{u + 1, v, u} (SSet.const (SSet.HomotopyCategory.objEquiv x)) τ
  let P := fullSubcategory D P₀
  let Q := fullSubcategory C Q₀
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P₀
  let : (Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory Q₀
  let he' := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he
  have hcompact (x : D _⦋0⦌) :
      P₀ (SSet.HomotopyCategory.mk x) ↔ Q₀ (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) x)) :=
    (isKappaCompactVertex_iff_isSmallKappaCompact x τ).symm.trans
      ((compactVertex_iff_of_equivalence he' x).trans (isKappaCompactVertex_iff_isSmallKappaCompact _ τ))
  have hrange : Subcomplex.range (P.ι ≫ e) ≤ Q := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact (hcompact x.val).1 ((mem_fullSubcategory_obj_zero P₀ _).1 x.property)
  let m := Subcomplex.lift (P.ι ≫ e) hrange
  have hm : m ≫ Q.ι = P.ι ≫ e := Subcomplex.lift_ι _ _
  have hcomp (x y : (P : SSet.{u + 1}) _⦋0⦌) :
      simplicialGeometricWeakEquivalences (rightMappingSpaceMap (P.ι ≫ e) x y) := by
    rw [rightMappingSpaceMap_comp_book]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((fullyFaithful_iff_geometric P.ι).1 (isFullyFaithful_fullSubcategory_ι P₀) x y)
      ((fullyFaithful_iff_geometric e).1 ((isCategoricalEquivalence_iff_ff_essSurj e).1 he').1
        (P.ι.app (op ⦋0⦌) x) (P.ι.app (op ⦋0⦌) y))
  have hcomp' : ∀ x y, simplicialGeometricWeakEquivalences (rightMappingSpaceMap (m ≫ Q.ι) x y) :=
    hm.symm ▸ hcomp
  have hff : SimplicialMap.IsFullyFaithful m := by
    apply (fullyFaithful_iff_geometric m).2
    intro x y
    have h := hcomp' x y
    rw [rightMappingSpaceMap_comp_book] at h
    let : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _
      ((fullyFaithful_iff_geometric Q.ι).1 (isFullyFaithful_fullSubcategory_ι Q₀) _ _) h
  have hEss : (SSet.mapHomotopyCategory m).EssSurj := ⟨fun z ↦ by
    let y := SSet.HomotopyCategory.objEquiv z
    let : (SSet.mapHomotopyCategory e).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
    obtain ⟨t, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory e)
      (SSet.HomotopyCategory.mk y.val)
    let x := SSet.HomotopyCategory.objEquiv t
    have hY : IsSmallKappaCompact.{u + 1, v, u} (SSet.const y.val : Δ[0] ⟶ C) τ :=
      (mem_fullSubcategory_obj_zero Q₀ y.val).1 y.property
    have hp : P₀ (SSet.HomotopyCategory.mk x) :=
      (hcompact x).2 (isSmallKappaCompact_of_retract iso.retract hY)
    let a : (P : SSet.{u + 1}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero P₀ x).2 hp⟩
    have ha : (m.app (op ⦋0⦌) a).val = e.app (op ⦋0⦌) x := rfl
    exact ⟨SSet.HomotopyCategory.mk a,
      nonempty_iso_fullSubcategory_of_iso Q₀ (m.app (op ⦋0⦌) a) y
        (eqToIso (congrArg SSet.HomotopyCategory.mk ha) ≪≫ iso)⟩⟩
  refine ⟨m, ?_, hm⟩
  rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
  exact ⟨hEss, (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hff⟩

/-- The larger compact subcategory in the arbitrary original accessible
category has a small model. The supplied Ind-equivalence restricts to
the actual compact objects of that category. -/
theorem IsKappaAccessibleQuasicategory.exists_small_model_sharpRank_compactObjects
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (h : IsKappaAccessibleQuasicategory C κ) (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hDensity : ∀ (A : SSet.{u}) [A.Quasicategory], OriginalCommaIndicesFiltered A κ) :
    let Q := smallKappaCompactObjects.{u + 1, u, u} C τ
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (f : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ (Q : SSet.{u + 1})), categoricalEquivalences f := by
  obtain ⟨A, _, e, he⟩ := h
  let : (indObjects A κ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨_, _, B, hB, g, hg⟩ :=
    sharpRank_compact_presentation_in_ind hκ hτ hlt hsharp (hDensity A)
  obtain ⟨m, hm, _⟩ := exists_equivalence_smallKappaCompactObjects (τ := τ) e he
  exact ⟨B, hB, g ≫ m, categoricalEquivalences.comp_mem _ _ hg hm⟩

private theorem exists_colimit_with_apex_of_iso {K C : SSet.{u + 1}} [C.Quasicategory]
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) (x : C _⦋0⦌)
    (iso : SSet.HomotopyCategory.mk (colimitConeApex c) ≅ SSet.HomotopyCategory.mk x) :
    ∃ d : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ d = simplicialRightConeDiagram.app K ≫ c ∧
      simplicialRightConePoint.app K ≫ d = SSet.const x ∧ IsColimitDiagram d := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let v := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let π := simplicialUndercategoryProjection p
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have hv : (simplicialUndercategoryVertexEquiv p v).val = c :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨c, rfl⟩)
  have hπ : π.app (op ⦋0⦌) v = colimitConeApex c := by
    rw [← colimit_apex_eq_projection, hv]
  obtain ⟨b, hb₀, hb₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
    (x := π.app (op ⦋0⦌) v) (hπ.symm ▸ iso)
  have hSq : CommSq (SSet.const v) coherentIso.sourceInclusion π b := ⟨by
    rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, hb₀]⟩
  have hi := quasicategoryIsofibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryProjection p)
  obtain ⟨l⟩ := (((quasicategoryIsofibrations_iff π).1 hi).2.sq_hasLift hSq).exists_lift
  let w := l.l.app (op ⦋0⦌) coherentIso.x₁
  have hwπ : π.app (op ⦋0⦌) w = x :=
    (congrArg (fun k : coherentIso.{u + 1} ⟶ C ↦ k.app (op ⦋0⦌) coherentIso.x₁)
      l.fac_right).trans hb₁
  have hv₀ : l.l.app (op ⦋0⦌) coherentIso.x₀ = v := by
    calc
      _ = SSet.yonedaEquiv (SSet.const coherentIso.x₀ ≫ l.l) := by
        rw [SSet.const_comp, SSet.yonedaEquiv_const]
      _ = SSet.yonedaEquiv (SSet.const v) := congrArg SSet.yonedaEquiv
        ((congrArg (· ≫ l.l) coherentIso.sourceInclusion_eq_const.symm).trans l.fac_left)
      _ = _ := SSet.yonedaEquiv_const _
  let edge := (coherentIso.hom.map l.l).ofEq hv₀ (rfl : l.l.app (op ⦋0⦌) coherentIso.x₁ = w)
  let : IsIso (SSet.HomotopyCategory.homMk edge) :=
    (isIso_homMk_iff_nonempty_invStruct edge).2 ⟨(coherentIso.invStructHom.map l.l).ofEq rfl⟩
  have hvc : IsInfinityColimit p v := (isInfinityColimit_iff_isColimitDiagram _ _).2 (hv ▸ hc)
  have hwc : IsInfinityColimit p w := (isInfinityColimit_iff_isHInitial _ _).2
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (SSet.HomotopyCategory.homMk edge))).1
      ((isInfinityColimit_iff_isHInitial _ _).1 hvc))
  let d := (simplicialUndercategoryVertexEquiv p w).val
  refine ⟨d, (simplicialUndercategoryVertexEquiv p w).property, ?_,
    (isInfinityColimit_iff_isColimitDiagram _ _).1 hwc⟩
  apply SSet.yonedaEquiv.injective
  change colimitConeApex d = SSet.yonedaEquiv (SSet.const x)
  rw [SSet.yonedaEquiv_const, colimit_apex_eq_projection]
  exact hwπ

/-- Larger-rank generation and colimit existence in the original accessible
quasicategory. The new presentation over a specified vertex ends at that
vertex itself, by transport in the original undercategory. -/
theorem IsKappaAccessibleQuasicategory.sharpRank_generates_original
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (h : IsKappaAccessibleQuasicategory C κ) (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hDensity : ∀ (A : SSet.{u}) [A.Quasicategory], OriginalCommaIndicesFiltered A κ) :
    let Q := smallKappaCompactObjects.{u + 1, u, u} C τ
    HasSmallKappaFilteredColimits.{u + 1, u, u} C τ ∧
    ∀ x : C _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (Q : SSet.{u + 1})) (c : simplicialRightCone J ⟶ C),
      IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app J ≫ c = d ≫ Q.ι ∧
      simplicialRightConePoint.app J ≫ c = SSet.const x := by
  obtain ⟨A, _, e, he⟩ := h
  let D := (indObjects A κ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hD, hgen, _⟩ :=
    sharpRank_compact_presentation_in_ind hκ hτ hlt hsharp (hDensity A)
  obtain ⟨m, _, hm⟩ := exists_equivalence_smallKappaCompactObjects (τ := τ) e he
  refine ⟨?_, ?_⟩
  · intro J _ hJ d
    exact exists_colimitDiagram_of_categoricalEquivalences he (hD hJ) d
  · intro x
    let : (SSet.mapHomotopyCategory e).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
    obtain ⟨z, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory e)
      (SSet.HomotopyCategory.mk x)
    let y := SSet.HomotopyCategory.objEquiv z
    obtain ⟨J, hJ, d, c, hJτ, hc, hbase, htip⟩ := hgen y
    have hc' := (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc
    have hx : colimitConeApex (c ≫ e) = e.app (op ⦋0⦌) y := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ (c ≫ e)) = _
      rw [← Category.assoc, htip, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    obtain ⟨b, hbBase, hbTip, hb⟩ := exists_colimit_with_apex_of_iso (c ≫ e) hc' x (hx.symm ▸ iso)
    refine ⟨J, hJ, d ≫ m, b, hJτ, hb, ?_, hbTip⟩
    rw [hbBase, ← Category.assoc, hbase, Category.assoc, ← hm, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Change of accessibility rank on a supplied original Ind-equivalence.
The density hypothesis isolates the comparison between the two literal
models of the density index, at each of the two ranks. -/
theorem isKappaAccessibleQuasicategory_of_sharpRank_of_densityFiltered
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) (h : IsKappaAccessibleQuasicategory C κ)
    (hDensity : ∀ (A : SSet.{u}) [A.Quasicategory],
      OriginalCommaIndicesFiltered A κ ∧ OriginalCommaIndicesFiltered A τ) :
    IsKappaAccessibleQuasicategory C τ := by
  obtain ⟨A, _, original, horiginal⟩ := h
  let : (indObjects A κ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hCτ, hgenτ, B, _, g, hg⟩ :=
    sharpRank_compact_presentation_in_ind hκ hτ hlt hsharp (hDensity A).1
  obtain ⟨F, _, hF⟩ :=
    exists_printedInd_equivalence_of_small_compact_model hτ hCτ (hDensity B).2 g hg hgenτ
  exact ⟨B, inferInstance, F ≫ original, categoricalEquivalences.comp_mem _ _ hF horiginal⟩

end

end HigherToposTheory
