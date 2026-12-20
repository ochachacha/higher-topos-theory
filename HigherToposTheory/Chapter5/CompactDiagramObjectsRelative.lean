module

public import HigherToposTheory.Chapter5.CompactDiagramObjects
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks

/-!
# Relative compactness in diagram quasicategories

[HTT Proposition 5.3.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=417)
with an independent bound on the degrees of the filtered indexing shapes.
The geometric comparisons act on each supplied cone and its original
restrictions, using the space-valued corepresentable comparison of HTT 5.4.5.7.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v shape

namespace HigherToposTheory

noncomputable section

/-- Small filtered colimits assemble pointwise on the original functor quasicategory. -/
theorem HasSmallKappaFilteredColimits.diagramCategory {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (K : SSet.{u}) : HasSmallKappaFilteredColimits.{u, v, shape} ((ihom K).obj C) κ := by
  intro I _ hI p
  exact exists_colimitDiagram_functorSimplicialSet p (fun x ↦ hC hI _)

/-- Restriction preserves the supplied small filtered colimit cone. -/
theorem HasSmallKappaFilteredColimits.preserves_diagramRestriction {A B C : SSet.{u}}
    [C.Quasicategory] {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (i : A ⟶ B) : PreservesSmallKappaFilteredColimits.{u, v, shape} ((pre i).app C) κ := by
  intro I _ hI c hc
  exact isColimitDiagram_diagramRestriction i c hc (hC hI)

/-- A categorical equivalence detects small compactness at the given point. -/
theorem isSmallKappaCompact_of_equivalence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} {e : C ⟶ D} (he : categoricalEquivalences e) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : IsSmallKappaCompact.{u, v, shape} (x ≫ e) κ) : IsSmallKappaCompact.{u, v, shape} x κ := by
  intro I _ hI c hc
  let : I.Quasicategory := hI.1
  let : (simplicialRightCone I).Quasicategory :=
    quasicategory_simplicialJoin I (Δ[0] : SSet.{u})
  have h := (isColimitDiagram_corepresentingSpaces_iff _ _).1
    (hx hI _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc))
  obtain ⟨J, _, _, i, hi⟩ := exists_cofinal_poset_for_corepresenting_comparison hI
  let r := simplicialRightConeFunctor.map i
  apply (isColimitDiagram_corepresentingSpaces_iff x c).2
  apply (geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c).2
  have h' := (geometric_corepresentingConeComparison_iff_cofinal_restriction hi (x ≫ e) (c ≫ e)).1 h
  rw [← Category.assoc] at h'
  let : (simplicialRightCone (nerve J)).Quasicategory :=
    quasicategory_simplicialJoin (nerve J) (Δ[0] : SSet.{u})
  let m := corepresentingLeftFibrationMap e (x := x) (c := r ≫ c) rfl rfl
  exact (filteredFamilyComparison_iff_of_categoricalEquivalence m
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration x (r ≫ c)))
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_corepresentingLeftFibration (x ≫ e) ((r ≫ c) ≫ e)))
    (categoricalEquivalences_corepresentingLeftFibrationMap he rfl rfl)).2 h'

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}

private abbrev SmallDiagramCompactnessOn (C : SSet.{u}) (κ : Cardinal.{v}) (K : SSet.{u}) : Prop :=
  ∀ p : K ⟶ C, (∀ x : K _⦋0⦌,
    IsSmallKappaCompact.{u, v, shape} (SSet.const x ≫ p) κ) →
      IsSmallKappaCompact.{u, v, shape} (diagramPoint p) κ

omit [C.Quasicategory] in
private theorem compactnessOn_restrict {A B : SSet.{u}} (i : A ⟶ B)
    (hA : SmallDiagramCompactnessOn.{u, v, shape} C κ A) (p : B ⟶ C)
    (hp : ∀ x : B _⦋0⦌, IsSmallKappaCompact.{u, v, shape} (SSet.const x ≫ p) κ) :
    IsSmallKappaCompact.{u, v, shape} (diagramPoint p ≫ (pre i).app C) κ := by
  rw [diagramPoint_pre]
  exact hA (i ≫ p) fun x ↦ by
    rw [← Category.assoc, SSet.const_comp]
    exact hp (i.app _ x)

private theorem compactnessOn_pushout
    (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ) (hκ : κ.IsRegular)
    {A B E X : SSet.{u}} {f : A ⟶ B} {g : A ⟶ E} {i : B ⟶ X} {j : E ⟶ X}
    (sq : IsPushout f g i j) (hg : Mono g)
    (hA : SmallDiagramCompactnessOn.{u, v, shape} C κ A)
    (hB : SmallDiagramCompactnessOn.{u, v, shape} C κ B)
    (hE : SmallDiagramCompactnessOn.{u, v, shape} C κ E) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ X := by
  let : ((ihom X).obj C).Quasicategory := quasicategory_ihom X C
  let : ((ihom B).obj C).Quasicategory := quasicategory_ihom B C
  let : ((ihom E).obj C).Quasicategory := quasicategory_ihom E C
  let : ((ihom A).obj C).Quasicategory := quasicategory_ihom A C
  intro p hp
  let pb := (LeanFormalizations.Quasicategories.isPullback_pre_of_isPushout sq C).flip
  have hpb := IsJoyalHomotopyCartesian.of_isPullback pb (categoricalFibrations_diagramRestriction g)
  apply (hpb.smallKappaFilteredColimits_and_compactObjects hκ
    (hC.diagramCategory E) (hC.diagramCategory B)
    (hC.preserves_diagramRestriction g) (hC.preserves_diagramRestriction f)).2
  · exact compactnessOn_restrict j hE p hp
  · exact compactnessOn_restrict i hB p hp
  · rw [diagramPoint_pre, diagramPoint_pre, ← Category.assoc f i p,
      ← diagramPoint_pre]
    exact compactnessOn_restrict (f ≫ i) hA p hp

private theorem compactnessOn_of_categoricalEquivalence {A B : SSet.{u}} {i : A ⟶ B}
    (hi : categoricalEquivalences i) (hA : SmallDiagramCompactnessOn.{u, v, shape} C κ A) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ B := by
  let : ((ihom A).obj C).Quasicategory := quasicategory_ihom A C
  let : ((ihom B).obj C).Quasicategory := quasicategory_ihom B C
  intro p hp
  exact isSmallKappaCompact_of_equivalence ((SSet.categoricalEquivalences_iff_pre i).1 hi C)
    (diagramPoint p) (compactnessOn_restrict i hA p hp)

private theorem compactnessOn_point : SmallDiagramCompactnessOn.{u, v, shape} C κ Δ[0] := by
  let : ((ihom (Δ[0] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom Δ[0] C
  intro p hp
  let e : (ihom (Δ[0] : SSet.{u})).obj C ≅ C :=
    LeanFormalizations.Quasicategories.pointCotensorNatIso.app C
  apply isSmallKappaCompact_of_equivalence (x := diagramPoint p) (e := e.hom)
    (categoricalEquivalences.of_isIso _)
  have h := diagramPoint_eval p (𝟙 (Δ[0] : SSet.{u}))
  rw [pre_id, NatTrans.id_app, Category.id_comp, Category.id_comp] at h
  change IsSmallKappaCompact.{u, v, shape}
    (diagramPoint p ≫ LeanFormalizations.Quasicategories.pointCotensorNatIso.hom.app C) κ
  rw [h]
  let x := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have hx : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPoint : IsSmallKappaCompact.{u, v, shape} (SSet.const x ≫ p) κ := hp x
  rw [hx, Category.id_comp] at hPoint
  exact @hPoint

private theorem compactnessOn_arrow (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ Δ[1] := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ C
  intro p hp L _ hL c hc
  let : L.Quasicategory := hL.1
  apply (isColimitDiagram_corepresentingSpaces_iff (diagramPoint p) c).2
  apply geometric_corepresentingArrow hL (diagramPoint p) c
  intro i j
  apply (isColimitDiagram_corepresentingSpaces_iff _ _).1
  rw [diagramPoint_arrowEndpoint_vertex]
  apply hp _ hL
  exact (isColimitDiagram_functorSimplicialSet_iff c (fun _ ↦ hC hL _)).1 hc
    (stdSimplex.obj₀Equiv.symm j)

private theorem compactnessOn_simplex (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (hκ : κ.IsRegular) (n : ℕ) : SmallDiagramCompactnessOn.{u, v, shape} C κ Δ[n] := by
  exact diagramShape_induction_of_spine (SmallDiagramCompactnessOn.{u, v, shape} C κ)
    compactnessOn_of_categoricalEquivalence (compactnessOn_pushout hC hκ)
    compactnessOn_point (compactnessOn_arrow hC) n

private theorem compactnessOn_coproduct {I : Type u} {K : I → SSet.{u}} (hI : HasCardinalLT I κ)
    (hK : ∀ i, SmallDiagramCompactnessOn.{u, v, shape} C κ (K i)) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ (∐ K) := by
  let : ((ihom (∐ K)).obj C).Quasicategory := quasicategory_ihom _ C
  let : ∀ i, ((ihom (K i)).obj C).Quasicategory := fun i ↦ quasicategory_ihom _ C
  let : (∏ᶜ fun i ↦ (ihom (K i)).obj C).Quasicategory := quasicategory_pi_of_factors inferInstance
  let e := diagramCoproductIso (K := K) C
  intro p hp
  apply isSmallKappaCompact_of_equivalence (e := e.hom) (categoricalEquivalences.of_isIso _)
  intro L _ hL c hc
  let : L.Quasicategory := hL.1
  apply (isColimitDiagram_corepresentingSpaces_iff _ c).2
  apply geometric_corepresentingProduct _ _ hI hL c
  intro i
  apply (isColimitDiagram_corepresentingSpaces_iff _ _).1
  rw [Category.assoc, diagramCoproductIso_hom_π]
  exact compactnessOn_restrict (Sigma.ι K i) (hK i) p hp hL _
    ((isColimitDiagram_pi_iff c).1 hc i)

private theorem compactnessOn_initial (hκ : κ.IsRegular) {A : SSet.{u}} (hA : IsInitial A) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ A := by
  let K : PEmpty.{u + 1} → SSet.{u} := fun i ↦ i.elim
  have hInit : IsInitial (∐ K) := IsInitial.ofUniqueHom
    (fun Y : SSet.{u} ↦ Sigma.desc (f := K) (fun i ↦ i.elim : ∀ i, K i ⟶ Y))
    (fun Y m ↦ Sigma.hom_ext (f := K) _ _ (fun i ↦ i.elim))
  exact compactnessOn_of_categoricalEquivalence
    (categoricalEquivalences.of_isIso (hInit.uniqueUpToIso hA).hom)
    (compactnessOn_coproduct (hasCardinalLT_of_finite PEmpty.{u + 1} κ hκ.aleph0_le)
      (K := K) (fun i ↦ i.elim))

private theorem compactnessOn_tower
    (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ) (hκ : Cardinal.aleph0 < κ)
    (K : SSet.{u})
    (hStage : ∀ n, SmallDiagramCompactnessOn.{u, v, shape} C κ ((diagramSkeletons K).obj n)) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ K := by
  let : ((ihom K).obj C).Quasicategory := quasicategory_ihom _ _
  intro p hp L _ hL c hc
  let : L.Quasicategory := hL.1
  apply (isColimitDiagram_corepresentingSpaces_iff (diagramPoint p) c).2
  apply geometric_corepresentingDiagramSkeleton hκ p hL c
  intro n
  let i := (relativeCellComplex K).incl.app n
  let : ((ihom ((diagramSkeletons K).obj n)).obj C).Quasicategory := quasicategory_ihom _ _
  apply (isColimitDiagram_corepresentingSpaces_iff _ _).1
  exact compactnessOn_restrict i (hStage n) p hp hL _
    (hC.preserves_diagramRestriction i hL c hc)

/-- **HTT Proposition 5.3.4.13.** With small `κ`-filtered colimits, the original
diagram on a `κ`-small simplicial set is compact whenever its original vertex values
are compact. The indexing bound for the colimits and the cardinal universe are
independent of the ambient simplicial universe. -/
theorem isSmallKappaCompact_diagramPoint_of_vertexwise (hκ : κ.IsRegular)
    (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    {K : SSet.{u}} (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ) (p : K ⟶ C)
    (hp : ∀ x : K _⦋0⦌, IsSmallKappaCompact.{u, v, shape} (SSet.const x ≫ p) κ) :
    IsSmallKappaCompact.{u, v, shape} (diagramPoint p) κ := by
  have h := diagramShape_induction_of_skeleton hκ.aleph0_le
    (SmallDiagramCompactnessOn.{u, v, shape} C κ)
    (fun e ↦ compactnessOn_of_categoricalEquivalence (categoricalEquivalences.of_isIso e.hom))
    (compactnessOn_initial hκ) (compactnessOn_simplex hC hκ)
    (fun hI F hF ↦ compactnessOn_coproduct (K := F) hI hF)
    (compactnessOn_pushout hC hκ) (fun h K _ ↦ compactnessOn_tower hC h K) K hK
  exact @h p hp

end

end HigherToposTheory
