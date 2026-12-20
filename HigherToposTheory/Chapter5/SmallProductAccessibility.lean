module

public import HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
public import HigherToposTheory.Chapter5.CorepresentingProduct
public import HigherToposTheory.Chapter5.SmallFilteredPosets
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import all HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Accessibility of small simplicial products

The filtered presentations of the factors give a filtered presentation in
the literal simplicial product. The size of the family controls compactness
at the common rank. The universe of the presenting shapes is kept fixed.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

variable {ι : Type w} {C : ι → SSet.{w}}

/-- Colimit cones on the original projected diagrams assemble to a colimit
cone with those exact projections. -/
theorem exists_colimitDiagram_pi {K : SSet.{w}} (p : K ⟶ ∏ᶜ C)
    (h : ∀ i, ∃ c : simplicialRightCone K ⟶ C i,
      simplicialRightConeDiagram.app K ≫ c = p ≫ Pi.π C i ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ ∏ᶜ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c := by
  choose c hc hcol using h
  refine ⟨Pi.lift c, ?_, (isColimitDiagram_pi_iff (Pi.lift c)).2 ?_⟩
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, hc]
  · intro i
    exact (Pi.lift_comp_π c i).symm ▸ hcol i

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise colimits on the literal product with its original small index
type, even when the simplicial universe is larger. -/
theorem isColimitDiagram_pi_iff_of_small_index
    {J : Type u} {D : J → SSet.{max u w}} [∀ j, (D j).Quasicategory]
    {K : SSet.{max u w}} (c : simplicialRightCone K ⟶ ∏ᶜ D) :
    IsColimitDiagram c ↔ ∀ j, IsColimitDiagram (c ≫ Pi.π D j) := by
  let e : ULift.{w} J ≃ J := Equiv.ulift
  let p := Pi.reindex e D
  let : (∏ᶜ (D ∘ e)).Quasicategory :=
    quasicategory_pi_of_factors (C := D ∘ e) fun j ↦ inferInstanceAs (D (e j)).Quasicategory
  let : InnerFibration p.inv := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  let : (∏ᶜ D).Quasicategory := quasicategory_of_innerFibration p.inv
  refine ((isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso p.inv) c).symm.trans (isColimitDiagram_pi_iff _)).trans ?_
  have h (j : ULift.{w} J) : (c ≫ p.inv) ≫ Pi.π (D ∘ e) j = c ≫ Pi.π D (e j) := by
    rw [Category.assoc, Pi.reindex_inv_π]
  rw [Equiv.forall_congr_left e]
  apply forall_congr'
  intro j
  rw [h (e.symm j)]
  exact (congrArg (fun i : J ↦ IsColimitDiagram (c ≫ Pi.π D i)) (e.apply_symm_apply j)).to_iff

/-- Products retain the fixed smallness bound when both the family
and every factor are degreewise small. -/
theorem degreewiseSmall_pi [Small.{u} ι] (hC : ∀ i, FunctorToTypes.Small.{u} (C i)) :
    FunctorToTypes.Small.{u} (∏ᶜ C) := by
  intro d
  let : ∀ i, Small.{u} ((C i).obj d) := fun i ↦ hC i d
  let e := PreservesProduct.iso ((evaluation _ (Type w)).obj d) C
  let h : Small.{u} (∀ i, (C i).obj d) := small_Pi _
  exact @small_of_injective.{u, w, w} _ _ h _
    (e.toEquiv.trans (Types.productIso _).toEquiv).injective

/-- The literal product of `κ`-filtered shapes is `κ`-filtered, including the
empty product. -/
theorem isKappaFiltered_pi {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : ∀ i, IsKappaFiltered (C i) κ) : IsKappaFiltered (∏ᶜ C) κ := by
  refine ⟨quasicategory_pi_of_factors (fun i ↦ (hC i).1), hκ, ?_⟩
  intro K hK p
  choose c hc using fun i ↦ (hC i).2.2 hK (p ≫ Pi.π C i)
  refine ⟨Pi.lift c, Pi.hom_ext _ _ fun i ↦ ?_⟩
  rw [Category.assoc, Pi.lift_comp_π, hc]

/-- Each actual projection of a product of filtered shapes is cofinal. -/
theorem isCofinal_pi_π {κ : Cardinal.{v}} (hC : ∀ i, IsKappaFiltered (C i) κ) (i : ι) :
    IsCofinal (Pi.π C i) := by
  classical
  let : (C i).Quasicategory := (hC i).1
  apply (isCofinal_iff_isWeaklyContractible_pullback _).2
  intro x
  let q := simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C i)
  have hκ := (hC i).2.1
  have hq := (hC i).simplicialUndercategory
    (hasCardinalLT_of_finite (Δ[0] : SSet.{w}).N κ hκ.aleph0_le) (SSet.const x)
  apply isWeaklyContractible_of_extend_simplicialRightCone
  intro K hK f
  have hk := hasCardinalLT_of_finite K.N κ hκ.aleph0_le
  obtain ⟨g, hg⟩ := hq.2.2 hk (f ≫ pullback.snd (Pi.π C i) q)
  choose c hc using fun j ↦ (hC j).2.2 hk (f ≫ pullback.fst (Pi.π C i) q ≫ Pi.π C j)
  let d (j : ι) : simplicialRightCone K ⟶ C j :=
    if e : i = j then g ≫ q ≫ eqToHom (congrArg C e) else c j
  have hd : d i = g ≫ q := by simp [d]
  let b := Pi.lift d
  have hb : b ≫ Pi.π C i = g ≫ q := (Pi.lift_comp_π d i).trans hd
  refine ⟨pullback.lift b g hb, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, Pi.lift_comp_π]
    by_cases e : i = j
    · subst j
      rw [hd, ← Category.assoc, hg, Category.assoc, ← pullback.condition, Category.assoc]
    · rw [show d j = c j by simp [d, e], hc]
      rfl
  · rw [Category.assoc, pullback.lift_snd, hg]

/-- At a rank strictly above the size of the family, the original product
vertex is compact whenever every coordinate is compact. All comparisons
use the same small indexing shapes. -/
theorem isSmallKappaCompact_pi [∀ i, (C i).Quasicategory] {κ : Cardinal.{v}}
    (hι : HasCardinalLT ι κ) (x : (Δ[0] : SSet.{w}) ⟶ ∏ᶜ C)
    (hx : ∀ i, IsSmallKappaCompact.{w, v, u} (x ≫ Pi.π C i) κ) :
    IsSmallKappaCompact.{w, v, u} x κ := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors (C := C) inferInstance
  intro K _ hK c hc
  let : K.Quasicategory := hK.1
  apply (isColimitDiagram_corepresentingSpaces_iff x c).2
  exact geometric_corepresentingProduct C x hι hK c (fun i ↦
    (isColimitDiagram_corepresentingSpaces_iff _ _).1
      (hx i hK (c ≫ Pi.π C i) ((isColimitDiagram_pi_iff c).1 hc i)))

set_option backward.isDefEq.respectTransparency false in
/-- Products of prescribed filtered presentations retain the original apex.
Each coordinate cone is the cofinal restriction of the supplied coordinate
presentation along the actual projection of the product index. -/
theorem HasSmallKappaFilteredPresentation.pi [Small.{u} ι] [∀ i, (C i).Quasicategory]
    {A : ι → SSet.{w}} {κ : Cardinal.{v}} (hκ : κ.IsRegular) (j : ∀ i, A i ⟶ C i)
    (x : (∏ᶜ C) _⦋0⦌)
    (h : ∀ i, HasSmallKappaFilteredPresentation.{u, v, w} (j i) κ
      ((Pi.π C i).app (op ⦋0⦌) x)) :
    HasSmallKappaFilteredPresentation.{u, v, w} (Limits.Pi.map j) κ x := by
  choose K hsmall hf d c hd hc hx using h
  let L := ∏ᶜ K
  let r (i : ι) := simplicialRightConeFunctor.map (Pi.π K i)
  let b := Pi.lift (fun i ↦ r i ≫ c i)
  refine ⟨L, degreewiseSmall_pi hsmall, isKappaFiltered_pi hκ hf, Limits.Pi.map d, b, ?_, ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc,
      ← simplicialRightConeDiagram.naturality, Category.assoc, hd]
    simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, Functor.id_map]
  · apply (isColimitDiagram_pi_iff _).2
    intro i
    rw [show b ≫ Pi.π C i = r i ≫ c i from Pi.lift_comp_π _ _]
    exact (isColimitDiagram_restrict_iff (isCofinal_pi_π hf i) (c i)).1 (hc i)
  · apply SSet.yonedaEquiv.symm.injective
    apply Pi.hom_ext
    intro i
    rw [SSet.yonedaEquiv_symm_comp x, ← hx i]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ b)) ≫
      Pi.π C i = SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (simplicialRightConePoint.app (K i) ≫ c i))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.assoc, Pi.lift_comp_π,
      ← Category.assoc, ← simplicialRightConePoint.naturality]
    simp


private theorem areHomotopic_pi {B : SSet.{w}} [∀ i, (C i).Quasicategory]
    {f g : B ⟶ ∏ᶜ C} (h : ∀ i, AreHomotopic (f ≫ Pi.π C i) (g ≫ Pi.π C i)) :
    AreHomotopic f g := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors (C := C) inferInstance
  let : SSet.coherentIso.{w}.KanComplex := coherentIso_kanComplex
  choose H h₀ h₁ using fun i ↦
    (areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
      coherentIso_x₀_ne_x₁ _ _).1 (h i)
  apply (areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
    coherentIso_x₀_ne_x₁ _ _).2
  exact ⟨Pi.lift H, Pi.hom_ext _ _ (fun i ↦ by rw [Category.assoc, Pi.lift_comp_π, h₀]),
    Pi.hom_ext _ _ (fun i ↦ by rw [Category.assoc, Pi.lift_comp_π, h₁])⟩

/-- Coordinate categorical equivalences induce a categorical equivalence of
the literal products. -/
theorem categoricalEquivalences_piMap {A : ι → SSet.{w}}
    [∀ i, (A i).Quasicategory] [∀ i, (C i).Quasicategory]
    (f : ∀ i, A i ⟶ C i) (hf : ∀ i, categoricalEquivalences (f i)) :
    categoricalEquivalences (Limits.Pi.map f) := by
  let : (∏ᶜ A).Quasicategory := quasicategory_pi_of_factors (C := A) inferInstance
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors (C := C) inferInstance
  choose g h₁ h₂ using fun i ↦ (categoricalEquivalences_iff_exists_inverse (f i)).1 (hf i)
  refine (categoricalEquivalences_iff_exists_inverse _).2 ⟨Limits.Pi.map g, ?_, ?_⟩
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply areHomotopic_pi
    intro i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π, Category.assoc,
      Category.id_comp]
    simpa only [Category.comp_id] using
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (h₁ i)).comp_left (Pi.π A i)
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply areHomotopic_pi
    intro i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π, Category.assoc,
      Category.id_comp]
    simpa only [Category.comp_id] using
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (h₂ i)).comp_left (Pi.π C i)


private abbrev productObjectProperty (P : ∀ i, ObjectProperty (C i).HomotopyCategory) :
    ObjectProperty (∏ᶜ C).HomotopyCategory :=
  fun x ↦ ∀ i, P i ((mapHomotopyCategory (Pi.π C i)).obj x)

set_option backward.isDefEq.respectTransparency false in
private def fullSubcategoryPiIso (P : ∀ i, ObjectProperty (C i).HomotopyCategory) :
    (fullSubcategory (∏ᶜ C) (productObjectProperty P) : SSet.{w}) ≅
      ∏ᶜ (fun i ↦ (fullSubcategory (C i) (P i) : SSet.{w})) := by
  let Q := fullSubcategory (∏ᶜ C) (productObjectProperty P)
  let R := fun i ↦ fullSubcategory (C i) (P i)
  let δ : Q.toSSet ⟶ ∏ᶜ C := Q.ι
  let F : (∏ᶜ (fun i ↦ (R i).toSSet)) ⟶ ∏ᶜ C := Limits.Pi.map (fun i ↦ (R i).ι)
  have hQ (x : Q.toSSet _⦋0⦌) (i : ι) :
      P i (HomotopyCategory.mk ((δ ≫ Pi.π C i).app (op ⦋0⦌) x)) :=
    (mem_fullSubcategory_obj_zero _ _).1 x.property i
  have hR (x : (∏ᶜ (fun i ↦ (R i).toSSet)) _⦋0⦌) :
      productObjectProperty P (HomotopyCategory.mk (F.app (op ⦋0⦌) x)) := by
    intro i
    change P i (HomotopyCategory.mk ((F ≫ Pi.π C i).app (op ⦋0⦌) x))
    rw [Limits.Pi.map_π]
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((Pi.π (fun j ↦ (R j).toSSet) i).app (op ⦋0⦌) x).property
  let f (i : ι) := Subcomplex.lift (δ ≫ Pi.π C i)
    (range_le_fullSubcategory_of_vertices (P i) _ (fun x ↦ hQ x i))
  have hf (i : ι) : f i ≫ (R i).ι = δ ≫ Pi.π C i := Subcomplex.lift_ι _ _
  let g := Subcomplex.lift F (range_le_fullSubcategory_of_vertices _ F hR)
  have hg : g ≫ δ = F := Subcomplex.lift_ι _ _
  refine ⟨Pi.lift f, g, ?_, ?_⟩
  · apply (cancel_mono δ).1
    rw [Category.assoc, hg, Category.id_comp]
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Pi.lift_comp_π, hf]
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    apply (cancel_mono (R i).ι).1
    rw [Category.assoc, hf, ← Category.assoc g, hg, Limits.Pi.map_π]

private theorem essentiallySmall_fullSubcategory_pi [Small.{u} ι] [∀ i, (C i).Quasicategory]
    (P : ∀ i, ObjectProperty (C i).HomotopyCategory)
    (h : ∀ i, IsEssentiallySmallQuasicategory.{u} (fullSubcategory (C i) (P i) : SSet.{w})) :
    IsEssentiallySmallQuasicategory.{u} (fullSubcategory (∏ᶜ C) (productObjectProperty P) :
      SSet.{w}) := by
  choose M hsmall hquasi f hf using h
  let : ∀ i, (M i).Quasicategory := hquasi
  let : ∀ i, (fullSubcategory (C i) (P i) : SSet.{w}).Quasicategory :=
    fun i ↦ fullSubcategory_quasicategory _
  let e := fullSubcategoryPiIso P
  exact ⟨_, degreewiseSmall_pi hsmall, quasicategory_pi_of_factors hquasi,
    Limits.Pi.map f ≫ e.inv, categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_piMap f hf) (categoricalEquivalences.of_isIso _)⟩


open IndAmbient in
set_option backward.isDefEq.respectTransparency false in
private theorem ambientInd_compactPresentation {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : (ambientInd.{u, v, w} A κ) _⦋0⦌) :
    HasSmallKappaFilteredPresentation.{u, v, max (u + 1) w}
      (smallKappaCompactObjects.{max (u + 1) w, v, u} (ambientInd.{u, v, w} A κ) κ).ι κ x := by
  let D := ambientInd.{u, v, w} A κ
  let : D.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_ulift_iff _ |>.2 inferInstance
  let j := ambientYoneda.{u, v, w} (A := A) hκ
  let P : ObjectProperty D.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{max (u + 1) w, v, u} (SSet.const (HomotopyCategory.objEquiv x)) κ
  have hj : Subcomplex.range j ≤ fullSubcategory D P := by
    apply range_le_fullSubcategory_of_vertices
    intro z
    exact (isSmallKappaCompact_const_iff_isKappaCompactVertex _ _).2
      (ambientIndYoneda_compactVertex.{u, v, w} hκ z.down.down)
  obtain ⟨K, hK, hf, d, c, hd, hc, ha⟩ :=
    ambientInd_hasSmallKappaFilteredPresentation.{u, v, w} hκ x
  exact ⟨K, hK, hf, d ≫ Subcomplex.lift j hj, c,
    by rw [Category.assoc, Subcomplex.lift_ι, hd], hc, ha⟩

set_option linter.checkUnivs false in
set_option backward.isDefEq.respectTransparency false in
/-- A small product of quasicategories at a common rank above the size of
the family is accessible at that rank. The proof uses the actual filtered
presentations of the Ind models and the full subcategory of vertices with
compact coordinates. -/
theorem isKappaAccessibleQuasicategoryInAmbient_pi
    {ι : Type (max (u + 1) w)} [Small.{u} ι]
    {C : ι → SSet.{max (u + 1) w}} [∀ i, (C i).Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hι : HasCardinalLT ι κ)
    (hC : ∀ i, IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} (C i) κ) :
    IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} (∏ᶜ C) κ := by
  choose A hA f hf using hC
  let : ∀ i, (A i).Quasicategory := hA
  let D (i : ι) := IndAmbient.ambientInd.{u, v, w} (A i) κ
  let : ∀ i, (D i).Quasicategory := fun i ↦
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : (∏ᶜ D).Quasicategory := quasicategory_pi_of_factors (C := D) inferInstance
  let P (i : ι) : ObjectProperty (D i).HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{max (u + 1) w, v, u} (SSet.const (HomotopyCategory.objEquiv x)) κ
  let Q := fullSubcategory (∏ᶜ D) (productObjectProperty P)
  let R (i : ι) := fullSubcategory (D i) (P i)
  have hD (i : ι) : IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} (D i) κ :=
    ⟨A i, hA i, 𝟙 _, categoricalEquivalences.id_mem _⟩
  have hModel (i : ι) : HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} (D i) κ ∧
      IsEssentiallySmallQuasicategory.{u} (R i : SSet.{max (u + 1) w}) := by
    have h : (∀ x y : (D i) _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) ∧
        HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} (D i) κ ∧
        IsEssentiallySmallQuasicategory.{u} (R i : SSet.{max (u + 1) w}) ∧
        GeneratesUnderSmallKappaFilteredColimits.{u, v, max (u + 1) w} (R i).ι κ :=
      ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u, v, w} (D i) hκ).out 1 2).1 (hD i)
    exact ⟨h.2.1, h.2.2.1⟩
  have hProd : HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} (∏ᶜ D) κ :=
    fun hK p ↦ exists_colimitDiagram_pi p (fun i ↦ (hModel i).1 hK (p ≫ Pi.π D i))
  let F : (∏ᶜ (fun i ↦ (R i).toSSet)) ⟶ ∏ᶜ D := Limits.Pi.map (fun i ↦ (R i).ι)
  have hF : Subcomplex.range F ≤ Q := by
    apply range_le_fullSubcategory_of_vertices
    intro x i
    change P i (HomotopyCategory.mk ((F ≫ Pi.π D i).app (op ⦋0⦌) x))
    rw [Limits.Pi.map_π]
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((Pi.π (fun j ↦ (R j).toSSet) i).app (op ⦋0⦌) x).property
  have hQsmall := essentiallySmall_fullSubcategory_pi (C := D) P (fun i ↦ (hModel i).2)
  have hQcompact (x : Q.toSSet _⦋0⦌) :
      IsSmallKappaCompact.{max (u + 1) w, v, u} (SSet.const x.val) κ := by
    apply isSmallKappaCompact_pi hι
    intro i
    rw [SSet.const_comp]
    exact (mem_fullSubcategory_obj_zero _ _).1 x.property i
  have hQgen : GeneratesUnderSmallKappaFilteredColimits.{u, v, max (u + 1) w} Q.ι κ := by
    intro S _ hclosed hbase x
    obtain ⟨K, hK, hfilt, d, c, hd, hc, rfl⟩ :=
      HasSmallKappaFilteredPresentation.pi hκ (fun i ↦ (R i).ι) x
        (fun i ↦ ambientInd_compactPresentation.{u, v, w} hκ ((Pi.π D i).app (op ⦋0⦌) x))
    let : FunctorToTypes.Small.{u} K := hK
    apply hclosed hfilt c hc
    intro y
    rw [hd]
    change S ((d ≫ F).app (op ⦋0⦌) y)
    rw [← Subcomplex.lift_ι F hF, ← Category.assoc]
    exact hbase ((d ≫ Subcomplex.lift F hF).app (op ⦋0⦌) y)
  have hGenerator : HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} (∏ᶜ D) κ ∧
      ∃ P : ObjectProperty (∏ᶜ D).HomotopyCategory,
        IsEssentiallySmallQuasicategory.{u} (fullSubcategory (∏ᶜ D) P : SSet.{max (u + 1) w}) ∧
        (∀ x : (fullSubcategory (∏ᶜ D) P : SSet.{max (u + 1) w}) _⦋0⦌,
          IsSmallKappaCompact.{max (u + 1) w, v, u} (SSet.const x.val) κ) ∧
        GeneratesUnderSmallKappaFilteredColimits.{u, v, max (u + 1) w}
          (fullSubcategory (∏ᶜ D) P).ι κ :=
    ⟨hProd, _, hQsmall, hQcompact, hQgen⟩
  have hAccessible : IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} (∏ᶜ D) κ :=
    ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u, v, w} (∏ᶜ D) hκ).out 3 1).1 hGenerator
  obtain ⟨B, hB, e, he⟩ := hAccessible
  exact ⟨B, hB, e ≫ Limits.Pi.map f, categoricalEquivalences.comp_mem _ _ he
    (categoricalEquivalences_piMap f hf)⟩


/-- A small family of ranks has a common larger regular rank, also above the
size of the family, with the sharp cardinal bound for each original rank. -/
theorem exists_commonSharpRank [Small.{u} ι] (κ : ι → Cardinal.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ HasCardinalLT ι τ ∧
      ∀ i, κ i < τ ∧ HasSharpCardinalBound (κ i) τ := by
  let I := Shrink.{u} ι
  let e := equivShrink ι
  let μ := max Cardinal.aleph0 (max (Cardinal.mk I)
    (Cardinal.mk (Σ i : I, (κ (e.symm i)).out)))
  have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hI : Cardinal.mk I ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hb (i : ι) : κ i ≤ μ := by
    let a := e i
    have ha : Cardinal.mk (κ (e.symm a)).out ≤ Cardinal.mk (Σ i : I, (κ (e.symm i)).out) :=
      Cardinal.mk_le_of_injective (@sigma_mk_injective I (fun i ↦ (κ (e.symm i)).out) a)
    rw [Cardinal.mk_out, show e.symm a = i from e.symm_apply_apply i] at ha
    exact ha.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpow := (Cardinal.cantor μ).le
  refine ⟨Order.succ (2 ^ μ), Cardinal.isRegular_succ (hμ.trans hpow), ?_, ?_⟩
  · exact (hasCardinalLT_iff_of_equiv e _).2
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 (Order.lt_succ_iff.2 (hI.trans hpow)))
  · intro i
    refine ⟨Order.lt_succ_iff.2 ((hb i).trans hpow), ?_⟩
    intro a ha b hb'
    rw [Order.lt_succ_iff] at ha ⊢
    refine (Cardinal.power_le_power_right ha).trans ?_
    rw [← Cardinal.power_mul]
    apply Cardinal.power_le_power_left (by simp)
    exact (mul_le_mul_right (hb'.le.trans (hb i)) μ).trans_eq (Cardinal.mul_eq_self hμ)


end

end HigherToposTheory
