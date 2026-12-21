module

import HigherToposTheory.Chapter3.EnrichedModel.InvertibilityReflection
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory HomotopicalAlgebra MorphismProperty
open Functor.LaxMonoidal
open HigherToposTheory HigherToposTheory.EnrichedModel SSet
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)
open scoped Simplicial SSet.modelCategoryQuillen

namespace EnrichedInvertibilityReflectionExamples

attribute [local instance] enrichedCategory
set_option backward.isDefEq.respectTransparency false

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  inferInstanceAs simplicialGeometricWeakEquivalences.{0}.IsMonoidal

private abbrev E := EnrichedCat.{0,1,0} SSet.{0}
private abbrev arrow : E := walkingArrow (𝟙_ SSet.{0})
private abbrev interval : E := walkingArrow (Δ[1] : SSet.{0})
private abbrev forward : arrow ⟶ walkingIsomorphism SSet.{0} :=
  walkingArrowToIsomorphism _

private def unitToPoint : (𝟙_ SSet.{0}) ≅ (Δ[0] : SSet.{0}) :=
  isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀

private def vertex (k : Fin 2) : (𝟙_ SSet.{0}) ⟶ (Δ[1] : SSet.{0}) :=
  unitToPoint.hom ≫ stdSimplex.map (SimplexCategory.δ k)

private def classifier (k : Fin 2) : arrow ⟶ interval :=
  WalkingArrow.desc (𝟙_ SSet.{0}) Obj.source Obj.target (vertex k)

private abbrev reversed (k : Fin 2) :=
  changeBaseClassifyingArrow (F := opFunctor.{0}) (classifier k)

private theorem reversed_map (k : Fin 2) :
    (reversed k).map Obj.source Obj.target = ε opFunctor.{0} ≫ opFunctor.map (vertex k) := by
  change (ε opFunctor.{0} ≫ opFunctor.map (vertex k)) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- In the Kan–Quillen base, all simplicial sets are cofibrant. Here simplicial
reversal preserves the two labels and distinguishes two maps on the same forward
Hom. The pushout isomorphism checks both legs of the strict inversion square. -/
example [HasPushouts E] (k : Fin 2) :
    (reversed k).obj Obj.source = Obj.source ∧
    (reversed k).obj Obj.target = Obj.target ∧
    (reversed 0).map Obj.source Obj.target ≠ (reversed 1).map Obj.source Obj.target ∧
    ∃ e : (changeBase opFunctor).obj (pushout forward (classifier k)) ≅
        pushout forward (reversed k),
      walkingIsomorphismChangeBaseHom ≫ (changeBase opFunctor).map (pushout.inl forward (classifier k)) ≫
        e.hom = pushout.inl forward (reversed k) ∧
      (changeBase opFunctor).map (pushout.inr forward (classifier k)) ≫
        e.hom = pushout.inr forward (reversed k) := by
  let s := isPushout_changeBaseInversion (show opFunctor.{0} ⊣ opFunctor.{0} from opEquivalence.toAdjunction) (classifier k)
  refine ⟨rfl, rfl, ?_, s.isoPushout, ?_, s.inr_isoPushout_hom⟩
  · rw [reversed_map, reversed_map]
    intro he
    have he' := (cancel_epi (ε opFunctor.{0})).1 he
    let : opFunctor.{0}.IsEquivalence := opEquivalence.isEquivalence_functor
    have hv := stdSimplex.map_injective ((cancel_epi unitToPoint.hom).1 (opFunctor.map_injective he'))
    have hzero := congrArg (fun f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 ↦ f.toOrderHom 0) hv
    exact (by decide : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 ≠
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) hzero
  · rw [← Category.assoc]
    exact s.inl_isoPushout_hom

end

end EnrichedInvertibilityReflectionExamples
