module

-- The Kan reversal model setup is shared with EnrichedChangeOfBaseQuillen.

import HigherToposTheory.Chapter3.EnrichedModel.InvertibilityTransfer
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel SSet
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)
open scoped Simplicial SSet.modelCategoryQuillen

attribute [local instance] enrichedCategory

namespace HigherToposTheoryExamples.EnrichedInvertibilityTransfer

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  inferInstanceAs simplicialGeometricWeakEquivalences.{0}.IsMonoidal

private def oppositeAdjunction : opFunctor.{0} ⊣ opFunctor.{0} :=
  opEquivalence.toAdjunction

private theorem oppositeIsQuillen : IsQuillenAdjunction oppositeAdjunction := by
  have hC ⦃X Y : SSet.{0}⦄ (f : X ⟶ Y) (hf : cofibrations SSet f) :
      cofibrations SSet (opFunctor.map f) := by
    rw [modelCategoryQuillen.cofibrations_eq] at hf ⊢
    let : opFunctor.{0}.IsEquivalence := opEquivalence.isEquivalence_functor
    exact (opFunctor.mono_map_iff_mono f).2 hf
  refine ⟨hC, fun _ _ f hf ↦ ?_⟩
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff _).1 hf
  refine (mem_trivialCofibrations_iff _).2
    ⟨(cofibration_iff _).2 (hC _ (mem_cofibrations f)), (weakEquivalence_iff _).2 ?_⟩
  exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff f).2 (mem_weakEquivalences f)


private theorem allCofibrant (X : SSet.{0}) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, modelCategoryQuillen.cofibrations_eq]
  infer_instance

private abbrev E := EnrichedCat.{0,1,0} SSet.{0}
private abbrev arrow : E := walkingArrow (𝟙_ SSet.{0})
private abbrev forward : arrow ⟶ walkingIsomorphism SSet.{0} :=
  walkingArrowToIsomorphism _

/-- Use the transferred hypothesis on the actual cofibrant replacement of
the nonidentity walking-isomorphism edge. Its original endpoints remain
distinct, as seen by the trivial fibration to the walking isomorphism. -/
example [ModelCategory E]
    {I : Type} {A B : I → SSet.{0}} {i : ∀ k, A k ⟶ B k}
    (hI : weakSaturation.{0} (ofHoms i) = cofibrations SSet.{0})
    (hC : cofibrations E = weakSaturation.{0} (ofHoms (enrichedGenerator.{0,0,1} A B i)))
    (hW : weakEquivalences E = enrichedWeakEquivalences SSet.{0})
    (hProper : IsLeftProper E) (hInvert : EnrichedInvertibility (V := SSet.{0})) :
    ∃ (D : E) (f : arrow ⟶ D), Cofibration f ∧
      IsIso (localizedClassifiedEdge f) ∧ WeakEquivalence (pushout.inr forward f) ∧
      f.obj Obj.source ≠ f.obj Obj.target := by
  let d := factorizationData (cofibrations E) (trivialFibrations E) forward
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  have hf : IsIso (localizedClassifiedEdge (d.i ≫ d.p)) :=
    d.fac.symm ▸ isIso_localizedClassifiedEdge_walkingArrowToIsomorphism (V := SSet.{0})
  let : IsIso (localizedClassifiedEdge d.i) :=
    (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW d.i d.p).1 hf
  have hTarget : EnrichedInvertibility (V := SSet.{0}) :=
    enrichedInvertibility_of_changeBase oppositeAdjunction hI hI hC hC hW hW
      oppositeIsQuillen allCofibrant hProper hProper hInvert
  refine ⟨d.Z, d.i, inferInstance, inferInstance, hTarget d.i, ?_⟩
  intro hh
  have hu := congrArg (fun f : arrow ⟶ walkingIsomorphism SSet.{0} ↦ f.obj Obj.source) d.fac
  have hv := congrArg (fun f : arrow ⟶ walkingIsomorphism SSet.{0} ↦ f.obj Obj.target) d.fac
  change d.p.obj (d.i.obj Obj.source) = WalkingIsomorphismObject.source at hu
  change d.p.obj (d.i.obj Obj.target) = WalkingIsomorphismObject.target at hv
  rw [hh, hv] at hu
  cases hu

end

end HigherToposTheoryExamples.EnrichedInvertibilityTransfer
