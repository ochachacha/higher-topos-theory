module

import HigherToposTheory.Chapter5.CompactColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
A cone on the actual walking arrow in the walking isomorphism. Its
underlying diagram distinguishes the two vertices and its original apex is
the target vertex. The test uses indexing shapes small in universe zero,
a simplicial universe of one, and a filtering cardinal in universe two.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactColimits

noncomputable section

private abbrev Point := (Δ[0] : SSet.{1})

private abbrev I := coherentIso.{1}

private abbrev Arrow := (Δ[1] : SSet.{1})

private def originalEdge : Arrow ⟶ I := SSet.yonedaEquiv.symm coherentIso.hom.edge

/-- The same edge with its target repeated as the cone point. -/
private def originalCone : simplicialRightCone Arrow ⟶ I :=
  (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2) ≫ originalEdge

private theorem diagram_restriction :
    simplicialRightConeDiagram.app Arrow ≫ originalCone = originalEdge := by
  change simplicialJoinInl Arrow Δ[0] ≫ ((simplicialJoinStdIso 1 0).hom ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ originalEdge) = _
  rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inl]
  rw [← Functor.map_comp]
  change stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫
    SimplexCategory.σ (1 : Fin 2)) ≫ originalEdge = _
  rw [show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫
      SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by decide]
  exact (congrArg (fun f : Arrow ⟶ Arrow ↦ f ≫ originalEdge) (stdSimplex.map_id _)).trans
    (Category.id_comp _)

private theorem apex_eq :
    simplicialRightConePoint.app Arrow ≫ originalCone = (SSet.const coherentIso.x₁ : Point ⟶ I) := by
  change simplicialJoinInr Arrow Δ[0] ≫ ((simplicialJoinStdIso 1 0).hom ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ originalEdge) = _
  rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp]
  rw [show AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫
      SimplexCategory.σ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) by decide]
  exact coherentIso.hom.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)

private theorem distinct_endpoints :
    stdSimplex.δ (1 : Fin 2) ≫ simplicialRightConeDiagram.app Arrow ≫ originalCone ≠
      stdSimplex.δ (0 : Fin 2) ≫ simplicialRightConeDiagram.app Arrow ≫ originalCone := by
  rw [diagram_restriction]
  intro h
  have hv : coherentIso.x₀.{1} = coherentIso.x₁.{1} := by
    apply SSet.yonedaEquiv.symm.injective
    exact coherentIso.hom.δ_one_yonedaEquiv_symm.symm.trans
      (h.trans coherentIso.hom.δ_zero_yonedaEquiv_symm)
  have hw := congrArg (fun z : I _⦋0⦌ ↦ WalkingIso.equivBool (z.obj 0)) hv
  exact Bool.false_ne_true hw

private abbrev collapse : I ⟶ Point := stdSimplex.isTerminalObj₀.from _

private theorem collapse_equivalence : categoricalEquivalences collapse := by
  apply categoricalEquivalences.of_precomp coherentIso.sourceInclusion collapse
    coherentIso.categoricalEquivalence_sourceInclusion
  rw [stdSimplex.isTerminalObj₀.hom_ext (coherentIso.sourceInclusion ≫ collapse) (𝟙 _)]
  exact categoricalEquivalences.id_mem _

private def terminalUndercategory {L : SSet.{1}} (p : L ⟶ Point) :
    IsTerminal (simplicialUndercategory p) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ (simplicialUndercategoryHomEquiv p T).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun T _ ↦ (simplicialUndercategoryHomEquiv p T).injective
      (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))

private theorem pointCone_colimit {L : SSet.{1}} (c : simplicialRightCone L ⟶ Point) :
    IsColimitDiagram c := by
  apply (isColimitDiagram_iff_trivialKanFibrations_coneRestriction c).2
  let e := simplicialUndercategoryChange (r := colimitConeDiagram c) c
    (simplicialJoinInl L Δ[0]) (𝟙 Point) (congrArg (simplicialJoinInl L Δ[0] ≫ ·) (Category.comp_id c))
  change trivialKanFibrations e
  let : IsIso e := isIso_of_isTerminal (terminalUndercategory c) (terminalUndercategory (colimitConeDiagram c)) e
  exact trivialKanFibrations.of_isIso e

private theorem givenCone_colimit {L : SSet.{1}} (c : simplicialRightCone L ⟶ I) :
    IsColimitDiagram c :=
  (isColimitDiagram_comp_iff_of_categoricalEquivalences collapse_equivalence c).1 (pointCone_colimit _)

private theorem walkingIso_filteredColimits : HasKappaFilteredColimits I Cardinal.aleph0.{2} where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit {L} _ p := by
    let j := simplicialRightConeDiagram.app L
    let t : CommSq p j (terminal.from I) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    have hj : Mono j := (isPullback_simplicialJoinInl_color L Point).mono_fst_of_mono
    let : HasLiftingProperty j (terminal.from I) := coherentIso.rlp_terminal_from j hj
    exact ⟨t.lift, t.fac_left, givenCone_colimit t.lift⟩

private theorem walkingIso_vertex_compact (z : Point ⟶ I) :
    IsKappaCompact z Cardinal.aleph0.{2} := by
  let y : WalkingIso.{1} := (SSet.yonedaEquiv z).obj 0
  have hv : SSet.yonedaEquiv z = nerveVertex y := ComposableArrows.ext₀ rfl
  have hz : z = SSet.const (nerveVertex y) :=
    (SSet.yonedaEquiv.symm_apply_apply z).symm.trans
      ((congrArg SSet.yonedaEquiv.symm hv).trans (SSet.yonedaEquiv_symm_zero _))
  have hp : IsIso (simplicialUndercategoryProjection z) := by
    rw [hz]
    exact isIso_simplicialUndercategoryProjection_nerve_of_isInitial
      (IsInitial.ofUniqueHom (fun y' : WalkingIso.{1} ↦ (Codiscrete.iso y y').hom)
        (fun _ _ ↦ Subsingleton.elim _ _))
  intro L hL c _
  let a := simplicialRightConeDiagram.app L
  let E := corepresentingLeftFibration z c
  let : IsIso E.hom := (IsPullback.of_hasPullback (simplicialUndercategoryProjection z) c).isIso_snd_of_isIso
  let : IsIso (pullback.snd E.hom a) := (IsPullback.of_hasPullback E.hom a).isIso_snd_of_isIso
  let W := simplicialGeometricWeakEquivalences.{1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  change W (pullback.fst E.hom a)
  apply (W.postcomp_iff _ _ (W.of_isIso E.hom)).1
  rw [pullback.condition]
  exact W.comp_mem _ _ (W.of_isIso _) (simplicialGeometricWeakEquivalences_of_isWeaklyContractible a
    hL.isWeaklyContractible (isWeaklyContractible_simplicialRightCone L))

example : IsColimitDiagram originalCone ∧
    (stdSimplex.δ (1 : Fin 2) ≫ simplicialRightConeDiagram.app Arrow ≫ originalCone ≠
      stdSimplex.δ (0 : Fin 2) ≫ simplicialRightConeDiagram.app Arrow ≫ originalCone) ∧
    simplicialRightConePoint.app Arrow ≫ originalCone = (SSet.const coherentIso.x₁ : Point ⟶ I) ∧
    IsSmallKappaCompact.{1, 2, 0}
      (simplicialRightConePoint.app Arrow ≫ originalCone) Cardinal.aleph0.{2} ∧
    SSet.Subcomplex.range originalCone ≤ smallKappaCompactObjects.{1, 2, 0} I Cardinal.aleph0.{2} := by
  have hc := givenCone_colimit originalCone
  have hsize : IsKappaSmall Arrow Cardinal.aleph0.{2} :=
    hasCardinalLT_of_finite Arrow.N _ le_rfl
  let p := simplicialRightConeDiagram.app Arrow ≫ originalCone
  have hVertices (x : Arrow _⦋0⦌) :
      IsSmallKappaCompact.{1, 2, 0} (SSet.const x ≫ p) Cardinal.aleph0.{2} := by
    intro L _ hL c hcolimit
    let : L.Quasicategory := hL.1
    exact (isColimitDiagram_corepresentingSpaces_iff _ _).2
      (walkingIso_vertex_compact (SSet.const x ≫ p) hL c hcolimit)
  have hSmall : HasSmallKappaFilteredColimits.{1, 2, 0} I Cardinal.aleph0.{2} :=
    fun hL f ↦ walkingIso_filteredColimits.exists_colimit hL f
  have hApex : IsSmallKappaCompact.{1, 2, 0}
      (simplicialRightConePoint.app Arrow ≫ originalCone) Cardinal.aleph0.{2} :=
    isSmallKappaCompact_colimitConePoint Cardinal.isRegular_aleph0 hSmall hsize originalCone hc hVertices
  have hRange : SSet.Subcomplex.range p ≤ smallKappaCompactObjects.{1, 2, 0} I Cardinal.aleph0.{2} := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change IsSmallKappaCompact.{1, 2, 0} (SSet.const (p.app (op ⦋0⦌) x)) Cardinal.aleph0.{2}
    rw [← SSet.const_comp]
    exact @hVertices x
  exact ⟨hc, distinct_endpoints, apex_eq, @hApex,
    hc.range_le_smallKappaCompactObjects Cardinal.isRegular_aleph0 hSmall hsize hRange⟩

end

end HigherToposTheory.Examples.CompactColimits
