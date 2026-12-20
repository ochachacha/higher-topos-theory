module

import HigherToposTheory.Chapter4.CocartesianLeftKanExtension
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Extending from the source of the walking arrow

The projection from the coherent cylinder has colimits in every strict fiber.
The chosen full subcategory contains only the source, and the prescribed base
map is the identity of the walking arrow.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace CocartesianLeftKanExtensionExample

noncomputable section

private abbrev Interval := (Δ[1] : SSet.{u})
private abbrev Total := Interval.{u} ⊗ SSet.coherentIso
private abbrev projection : Total.{u} ⟶ Interval.{u} := CartesianMonoidalCategory.fst _ _
private abbrev start : Interval.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev finish : Interval.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def sourceOnly : ObjectProperty Interval.{u}.HomotopyCategory :=
  fun x ↦ x = vertexAt start 0

private abbrev inclusion := (fullSubcategory Interval.{u} sourceOnly).ι

private def original : (fullSubcategory Interval.{u} sourceOnly : SSet.{u}) ⟶ Total.{u} :=
  CartesianMonoidalCategory.lift inclusion (SSet.const SSet.coherentIso.x₀)

private theorem projection_lifts : (monomorphisms SSet.{u}).rlp projection.{u} :=
  SSet.coherentIso.rlp_cylinder_fst Interval

private theorem projection_cocartesian : IsCocartesianFibration projection.{u} := by
  apply (isCocartesianFibration_iff_shared _).2
  apply LeanFormalizations.Quasicategories.cocartesianFibrations_of_leftFibrations
  rintro _ _ _ ⟨i, _⟩
  exact projection_lifts _ inferInstance

private theorem fiber_lifts (s : (Δ[0] : SSet.{u}) ⟶ Interval.{u}) :
    (monomorphisms SSet.{u}).rlp (pullback.snd projection s) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _) projection_lifts

private theorem fiber_cone_isColimit (s : (Δ[0] : SSet.{u}) ⟶ Interval.{u})
    {K : SSet.{u}} (c : simplicialJoin K Δ[0] ⟶ pullback projection s) : IsColimitDiagram c := by
  apply (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀
    (pullback.snd projection s) c).1
  apply isRelativeColimitDiagram_of_trivialKanFibrations
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact fiber_lifts s

private theorem fiber_has_colimits (s : (Δ[0] : SSet.{u}) ⟶ Interval.{u}) (K : SSet.{u})
    (a : K ⟶ pullback projection s) :
    ∃ c : simplicialJoin K Δ[0] ⟶ pullback projection s,
      simplicialJoinInl K Δ[0] ≫ c = a ∧ IsColimitDiagram c := by
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let hi : Mono i := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  let sq : CommSq a i (pullback.snd projection s) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨l⟩ := ((fiber_lifts s i hi).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, fiber_cone_isColimit s l.l⟩

/-- The missing vertex has a relative colimit cone with apex over the target
of the prescribed base arrow. The prescribed map distinguishes the two vertices. -/
example : sourceOnly.{u} (vertexAt start 0) ∧ ¬ sourceOnly.{u} (vertexAt finish 0) ∧
    SSet.yonedaEquiv.symm start ≫ 𝟙 Interval ≠ SSet.yonedaEquiv.symm finish ≫ 𝟙 Interval ∧
    ∃ F : Interval.{u} ⟶ Total.{u},
      inclusion ≫ F = original ∧ F ≫ projection = 𝟙 Interval ∧
      HigherToposTheory.IsRelativeColimitDiagram projection (inducedCommaCone sourceOnly F finish) ∧
      simplicialJoinInr (commaLink sourceOnly finish) Δ[0] ≫ inducedCommaCone sourceOnly F finish ≫
        projection = SSet.yonedaEquiv.symm finish := by
  have hvertices : start.{u} ≠ finish.{u} := fun h ↦
    Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective h)
  have hmissing : ¬ sourceOnly.{u} (vertexAt finish 0) := by
    intro h
    have he : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
    apply hvertices.symm
    apply (SSet.HomotopyCategory.objEquiv (X := Interval)).symm.injective
    simpa [sourceOnly, vertexAt, he] using h
  let : Interval.{u}.Quasicategory := quasicategory_stdSimplex 1
  have hlocal : IsLocallyCocartesianFibration projection.{u} := by
    have hp := (isCocartesianFibration_iff_shared _).1 projection_cocartesian.{u}
    exact ⟨(innerFibration_iff _).2 hp.1, fun e ↦ (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback projection e) hp)⟩
  have w : original.{u} ≫ projection = inclusion ≫ 𝟙 Interval := by
    rw [Category.comp_id]
    exact CartesianMonoidalCategory.lift_fst _ _
  obtain ⟨F, hF⟩ := exists_pointwiseRelativeLeftKanExtension_of_isCocartesianFibration
    sourceOnly original (𝟙 Interval) w projection_cocartesian fiber_has_colimits (fun e ↦ by
      obtain ⟨t⟩ := RelativeColimitEdgeTransport.nonempty_transport hlocal e (𝟙 _)
      exact ⟨t, fun _ c _ ↦ fiber_cone_isColimit (stdSimplex.δ (0 : Fin 2) ≫ e) (c ≫ t.diagram)⟩)
  refine ⟨rfl, hmissing, ?_, F, hF.prefix_eq, hF.base_eq,
    (HigherToposTheory.isRelativeColimitDiagram_iff_shared _ _).2
      ((isRelativeColimitDiagram_iff_rlp _ _).1 (hF.pointwise finish)), ?_⟩
  · simpa only [Category.comp_id, ne_eq, Equiv.apply_eq_iff_eq] using hvertices
  · rw [inducedCommaCone, Category.assoc, hF.base_eq, Category.comp_id, linkEvaluation_inr]

end

end CocartesianLeftKanExtensionExample
