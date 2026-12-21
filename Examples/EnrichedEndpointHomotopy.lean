module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedEndpointHomotopy
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment

/-!
# A relative homotopy between distinct enriched endpoints

The collapse from the two-object enriched walking isomorphism to the enriched
point is an actual fibration in the generated enriched model. Its distinct
endpoint maps are homotopic over the point.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace EnrichedEndpointHomotopyExamples

attribute [local instance] enrichedCategory

open scoped SSet.modelCategoryQuillen

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev V := SSet.{0}
local instance : ModelCategory V := kanQuillenModelCategory

local instance : (weakEquivalences V).IsMonoidal := by
  change simplicialGeometricWeakEquivalences.IsMonoidal
  infer_instance

private abbrev Enr := EnrichedCat.{0,1,0} V
private abbrev W := walkingIsomorphism V
private abbrev P := point.{0,0,1} V
private abbrev chosen := walkingArrowToIsomorphism V
private abbrev F : W ⟶ P := walkingIsomorphismCollapse

private theorem collapse_lifts_addObject : HasLiftingProperty (addObject V) F := by
  refine ⟨?_⟩
  intro a b sq
  let k : P ⟶ W := selectObject V WalkingIsomorphismObject.source
  refine CommSq.HasLift.mk' { l := k, fac_left := ?_, fac_right := point_ext' rfl }
  apply EnrichedFunctor.ext V (F := addObject V ≫ k) (G := a) (fun x ↦ x.elim)
  intro x _
  exact x.elim

private theorem collapse_lifts_walkingArrow {K L : V} (m : K ⟶ L) :
    HasLiftingProperty (walkingArrowMap m) F := by
  refine ⟨?_⟩
  intro a b sq
  let x := a.obj WalkingArrow.Obj.source
  let y := a.obj WalkingArrow.Obj.target
  let k : walkingArrow L ⟶ W := WalkingArrow.desc L x y
    (CartesianMonoidalCategory.isTerminalTensorUnit.from _)
  refine CommSq.HasLift.mk' { l := k, fac_left := ?_, fac_right := ?_ }
  · apply WalkingArrow.ext K (F := walkingArrowMap m ≫ k) (G := a) rfl rfl
    exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  · apply WalkingArrow.ext L (F := k ≫ F) (G := b)
      (Subsingleton.elim (α := PUnit) _ _) (Subsingleton.elim (α := PUnit) _ _)
    exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

private theorem collapse_fibration (M : ModelCategory Enr)
    {I : Type} {S T : I → V} {g : ∀ i, S i ⟶ T i}
    (hE : letI := M; weakSaturation.{0} (ofHoms (enrichedGenerator.{0,0,1} S T g)) =
      cofibrations Enr) :
    letI := M; Fibration F := by
  let := M
  have h : (ofHoms (enrichedGenerator.{0,0,1} S T g)).rlp F := by
    intro X Y i hi
    obtain ⟨k, hk⟩ := (ofHoms_iff _ i).mp hi
    have hl : HasLiftingProperty (enrichedGenerator.{0,0,1} S T g k) F := by
      cases k with
      | none => exact collapse_lifts_addObject
      | some k => exact collapse_lifts_walkingArrow (g k)
    exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso hk.symm) _).1 hl
  rw [← rlp_weakSaturation.{0}, hE, cofibrations_rlp, mem_trivialFibrations_iff] at h
  exact h.1

private theorem sendsToIdentity : chosen ≫ F = identityArrowClassifier PUnit.unit := by
  have h : selectObject V (C := P) PUnit.unit = 𝟙 P := point_ext' rfl
  change chosen ≫ F = chosen ≫ F ≫ selectObject V (C := P) PUnit.unit
  rw [h, Category.comp_id]

example (M : ModelCategory Enr) {I : Type} {S T : I → V} {g : ∀ i, S i ⟶ T i}
    (hE : letI := M; weakSaturation.{0} (ofHoms (enrichedGenerator.{0,0,1} S T g)) =
      cofibrations Enr)
    (hW : letI := M; weakEquivalences Enr = enrichedWeakEquivalences V)
    (hProper : letI := M; IsLeftProper Enr) (hInv : letI := M; EnrichedInvertibility (V := V)) :
    letI := M
    relativeEndpoint F chosen PUnit.unit sendsToIdentity WalkingArrow.Obj.source ≠
      relativeEndpoint F chosen PUnit.unit sendsToIdentity WalkingArrow.Obj.target ∧
    LeftHomotopyRel (relativeEndpoint F chosen PUnit.unit sendsToIdentity WalkingArrow.Obj.source)
      (relativeEndpoint F chosen PUnit.unit sendsToIdentity WalkingArrow.Obj.target) := by
  let := M
  let d := factorizationData (cofibrations Enr) (trivialFibrations Enr) chosen
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  let : IsIso (localizedClassifiedEdge chosen) := isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
  let : Fibration F := collapse_fibration M hE
  obtain ⟨H⟩ := enrichedEndpointHomotopy_over hW hProper hInv d.i d.p d.fac chosen F _ sendsToIdentity
  refine ⟨?_, H.leftHomotopyRel⟩
  intro he
  have h := congrArg (fun m : Over.mk (selectObject V (C := P) PUnit.unit) ⟶ Over.mk F ↦
    m.left.obj PUnit.unit) he
  cases h

end

end EnrichedEndpointHomotopyExamples
