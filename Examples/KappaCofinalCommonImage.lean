module

import HigherToposTheory.Chapter5.KappaCofinalCommonImage
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FilteredCategoricalEquivalences
import HigherToposTheory.Chapter2.OvercategoryEssentialImage
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
The two maps from a point into the walking isomorphism choose its distinct
vertices. Their comparison lies in the original walking isomorphism.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.KappaCofinalCommonImage

noncomputable section

private abbrev Point := (Δ[0] : SSet.{0})
private abbrev Interval := coherentIso.{0}
private abbrev κ : Cardinal.{0} := Cardinal.aleph0
private abbrev τ : Cardinal.{0} := Cardinal.aleph 1

local instance : Point.Quasicategory :=
  have : Point.KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  inferInstance

local instance : Interval.Quasicategory :=
  have : Interval.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ f hf ↦ coherentIso.rlp_terminal_from f
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hf))
  inferInstance

private abbrev collapse : Interval ⟶ Point := stdSimplex.isTerminalObj₀.from _

private theorem collapse_equivalence : categoricalEquivalences collapse := by
  apply categoricalEquivalences.of_precomp coherentIso.sourceInclusion collapse
    coherentIso.categoricalEquivalence_sourceInclusion
  rw [stdSimplex.isTerminalObj₀.hom_ext (coherentIso.sourceInclusion ≫ collapse) (𝟙 _)]
  exact categoricalEquivalences.id_mem _

private theorem pointMap_equivalence (f : Point ⟶ Interval) :
    SimplicialMap.IsCategoricalEquivalence f := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences.of_postcomp f collapse collapse_equivalence
  rw [stdSimplex.isTerminalObj₀.hom_ext (f ≫ collapse) (𝟙 _)]
  exact categoricalEquivalences.id_mem _

private theorem point_filtered : IsKappaFiltered Point κ := by
  apply isKappaFiltered_of_retraction Cardinal.isRegular_aleph0 (stdSimplex.isTerminalObj₀.from _)
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem interval_filtered : IsKappaFiltered Interval κ :=
  (isKappaFiltered_iff_of_categoricalEquivalence collapse_equivalence).2 point_filtered

private def terminalUndercategory {K : SSet.{0}} (q : K ⟶ Point) :
    IsTerminal (simplicialUndercategory q) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ (simplicialUndercategoryHomEquiv q T).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun T _ ↦ (simplicialUndercategoryHomEquiv q T).injective
      (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))

private theorem point_cones_colimiting {K : SSet.{0}} (c : simplicialRightCone K ⟶ Point) :
    IsColimitDiagram c := by
  apply (isColimitDiagram_iff_trivialKanFibrations_restrict c).2
  let e := simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ c) c
    (simplicialJoinInl K Δ[0]) (𝟙 Point) (congrArg (simplicialJoinInl K Δ[0] ≫ ·) (Category.comp_id c))
  change trivialKanFibrations e
  let : IsIso e := isIso_of_isTerminal (terminalUndercategory c)
    (terminalUndercategory (simplicialJoinInl K Δ[0] ≫ c)) e
  exact trivialKanFibrations.of_isIso e

private theorem point_colimits : HasKappaFilteredColimitsBelow Point κ τ := by
  intro K _ _ p
  exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, point_cones_colimiting _⟩

private theorem interval_colimits : HasKappaFilteredColimitsBelow Interval κ τ := by
  intro K _ _ q
  let i := simplicialRightConeDiagram.app K
  let : Mono i := by
    change Mono (simplicialJoinInl K (Δ[0] : SSet.{0}))
    let e := simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{0})) K
    let j : (⊥_ SSet.{0}) ⟶ Point := initial.to _
    let : Mono j := inferInstanceAs (Mono (initial.to Point))
    let : Mono (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) := simplicialJoin_map_mono _ _
    have h : e.hom ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ j) = simplicialJoinInl K Point := by
      rw [simplicialJoinRightUnitIso_hom, simplicialJoinInl_naturality, Category.id_comp]
    rw [← h]
    infer_instance
  let : HasLiftingProperty i (terminal.from Interval) :=
    coherentIso.rlp_terminal_from _ (MorphismProperty.monomorphisms.infer_property _)
  have s : CommSq q i (terminal.from Interval) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨s.lift, s.fac_left, (isColimitDiagram_comp_iff_of_categoricalEquivalences
      collapse_equivalence s.lift).1 (point_cones_colimiting _)⟩

private theorem maps_preserve (f : Point ⟶ Interval) : PreservesKappaFilteredColimitsBelow f κ τ := by
  intro K _ _ c hc
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence (pointMap_equivalence f) c).2 hc

private theorem maps_kappaCofinal (f : Point ⟶ Interval) : IsKappaCofinal f κ := by
  intro K _ _ q y
  let F := simplicialUndercategoryPostcomp q f
  have : (simplicialUndercategory q).Quasicategory := quasicategory_simplicialUndercategory q
  have : (simplicialUndercategory (q ≫ f)).Quasicategory := quasicategory_simplicialUndercategory _
  let : (mapHomotopyCategory F).IsEquivalence :=
    ((pointMap_equivalence f).simplicialUndercategoryPostcomp q).isEquivalence_mapHomotopyCategory
  obtain ⟨w, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F) (HomotopyCategory.mk y)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective w
  obtain ⟨J, hJ₀, hJ₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
    (x := y) (y := F.app (op ⦋0⦌) x) e.symm
  exact ⟨x, ⟨(coherentIso.hom.map J).ofEq hJ₀ hJ₁⟩⟩

/-- The images are distinct vertices of the original target and the output
of the theorem compares them in that target. -/
example : coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} ∧ Nonempty
    (HomotopyCategory.mk coherentIso.x₀.{0} ≅ HomotopyCategory.mk coherentIso.x₁.{0}) := by
  let p : Point ⟶ Interval := SSet.const coherentIso.x₀
  let p' : Point ⟶ Interval := SSet.const coherentIso.x₁
  have hτ : τ.IsRegular := Cardinal.isRegular_aleph_one
  have hκτ : Cardinal.lift.{0} κ < Cardinal.lift.{0} τ := by
    exact Cardinal.lift_lt.2 Cardinal.aleph0_lt_aleph_one
  obtain ⟨x, x', h⟩ := exists_equivalent_images_of_isKappaCofinal
    (p := p) (p' := p') Cardinal.isRegular_aleph0 hτ hκτ point_filtered point_filtered interval_filtered
    point_colimits point_colimits interval_colimits (maps_preserve p) (maps_preserve p')
    (maps_kappaCofinal p) (maps_kappaCofinal p')
  refine ⟨?_, h⟩
  intro e
  exact Bool.false_ne_true (congrArg (fun v : Interval _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) e)

end

end HigherToposTheory.Examples.KappaCofinalCommonImage
