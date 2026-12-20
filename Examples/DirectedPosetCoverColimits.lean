module

import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.DirectedPosetCoverColimits

/-! The initial segments of a three-element chain form a proper cover with
a strict transition from the two-element stage to the full stage. -/

open CategoryTheory Limits Opposite
open HigherToposTheory HigherToposTheory.DiagramDecomposition HigherToposTheory.DirectedPosetCover
open scoped Simplicial CategoryTheory.Prod

namespace DirectedPosetCoverColimitExamples

noncomputable section

private abbrev P := Fin 3
private abbrev U : P →o Set P := ⟨Set.Iic, fun _ _ h _ ha ↦ ha.trans h⟩
private abbrev f : (1 : P) ⟶ 2 := homOfLE (by decide)

private theorem cover (a : P) : ∃ j, a ∈ U j := ⟨a, Set.mem_Iic.mpr le_rfl⟩

example : ¬ Function.Surjective (transition U f).obj := by
  intro h
  obtain ⟨a, ha⟩ := h ⟨2, Set.mem_Iic.mpr le_rfl⟩
  have he : a.val = (2 : P) := congrArg Subtype.val ha
  exact (by decide : ¬ (2 : P) ≤ 1) (he ▸ a.property)

private def stageCocone (j : P) : Cocone (inclusion U j) where
  pt := j
  ι.app a := homOfLE a.property

private def stageCoconeIsColimit (j : P) : IsColimit (stageCocone j) where
  desc s := s.ι.app ⟨j, Set.mem_Iic.mpr le_rfl⟩
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private def originalCocone : Cocone (𝟭 P) where
  pt := 2
  ι.app a := homOfLE (Fin.le_last a)

private def originalCoconeIsColimit : IsColimit originalCocone where
  desc s := s.ι.app 2
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private abbrev p := nerveMap (𝟭 P)
private abbrev originalVertex : (simplicialUndercategory p) _⦋0⦌ :=
  (nerveCoconeIso (𝟭 P)).hom.app (op ⦋0⦌) (nerveEquiv.symm originalCocone)

private theorem originalVertex_isColimit : IsInfinityColimit p originalVertex := by
  rw [isInfinityColimit_iff_isColimitDiagram, ← nerveCoconeDiagram_eq_vertexEquiv]
  exact (isColimitDiagram_nerveCoconeDiagram_iff originalCocone).2 ⟨originalCoconeIsColimit⟩

private theorem originalVertex_apex :
    (simplicialUndercategoryProjection p).app (op ⦋0⦌) originalVertex = ComposableArrows.mk₀ 2 := by
  change ((nerveCoconeIso (𝟭 P)).hom ≫ simplicialUndercategoryProjection p).app (op ⦋0⦌)
    (nerveEquiv.symm originalCocone) = _
  rw [nerveCoconeIso_hom, nerveCoconeComparison_projection]
  exact nerveMap_app_mk₀ (Cocone.forget (𝟭 P)) originalCocone

private theorem stageCone_apex (j : P) :
    (nerveCoconeDiagram (stageCocone j)).app (op ⦋0⦌) (simplicialRightConeVertex (nerve (U j))) =
      ComposableArrows.mk₀ j := by
  change (nerveCoconeDiagram (stageCocone j)).app (op ⦋0⦌)
    (SSet.yonedaEquiv (simplicialJoinInr (nerve (U j)) Δ[0])) = _
  rw [← SSet.yonedaEquiv_comp]
  exact (congrArg SSet.yonedaEquiv (nerveCoconeDiagram_inr (stageCocone j))).trans
    (Equiv.apply_symm_apply _ _)

private theorem transition_edge
    (q : decompositionSSet (nerveStages U) ⟶ nerve P)
    (hq : ∀ j, coneMap (nerveStages U) j ≫ q = nerveCoconeDiagram (stageCocone j)) :
    (coherentStageDiagram U q).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ f := by
  have hv (j : P) : (coherentStageDiagram U q).app (op ⦋0⦌) (ComposableArrows.mk₀ j) =
      ComposableArrows.mk₀ j := by
    rw [coherentStageDiagram_vertex, hq j]
    exact stageCone_apex j
  let chain : (nerve P) _⦋1⦌ := ComposableArrows.mk₁ f
  let s := coherentStageDiagram U q
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro k
  let v := (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
  have hvChain : (nerve P).map v chain = ComposableArrows.mk₀ (chain.obj k) :=
    ComposableArrows.ext₀ rfl
  have hn := s.naturality_apply v chain
  rw [hvChain] at hn
  exact congrArg nerveEquiv (hn.symm.trans (hv (chain.obj k)))

-- Both cocones come from the same simplex of the common undercategory. The transition
-- lies over the genuine edge 1 → 2 and restricts the target cone along the proper inclusion.
example :
    ∃ (q : decompositionSSet (nerveStages U) ⟶ nerve P)
      (hp : prefixInclusion (nerveStages U) ≫ q = p)
      (d : (simplicialUndercategory q) _⦋0⦌),
      (prefixUndercategoryRestriction (nerveStages U) p q hp).app (op ⦋0⦌) d = originalVertex ∧
      IsInfinityColimit (coherentStageDiagram U q)
        ((nerveUndercategoryRestriction (nerveStages U) q).app (op ⦋0⦌) d) ∧
      (simplicialUndercategoryProjection (coherentStageDiagram U q)).app (op ⦋0⦌)
        ((nerveUndercategoryRestriction (nerveStages U) q).app (op ⦋0⦌) d) =
          ComposableArrows.mk₀ 2 ∧
      simplicialJoinInr (nerve (U 1)) Δ[1] ≫ stageTransitionCell U q f =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve P) _⦋1⦌) ∧
      simplicialJoinBifunctor.map (𝟙 (nerve (U 1)) ×ₘ
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ stageTransitionCell U q f =
          simplicialRightConeFunctor.map (nerveMap (transition U f)) ≫
            nerveCoconeDiagram (stageCocone 2) := by
  obtain ⟨q, hp, hq, _, _, hπ, d, hd, _, hd'⟩ :=
    exists_coherentStageColimitComparison U cover p (fun j ↦ nerveCoconeDiagram (stageCocone j))
      (fun j ↦ (nerveCoconeDiagram_inl (stageCocone j)).trans (Category.comp_id _).symm)
      (fun j ↦ (isColimitDiagram_nerveCoconeDiagram_iff (stageCocone j)).2 ⟨stageCoconeIsColimit j⟩)
      originalVertex originalVertex_isColimit
  refine ⟨q, hp, d, hd, hd', ?_, ?_, ?_⟩
  · have h := congrArg (fun g ↦ g.app (op ⦋0⦌) d) hπ.symm
    exact h.trans ((congrArg (fun x ↦ (simplicialUndercategoryProjection p).app (op ⦋0⦌) x)
      hd).trans originalVertex_apex)
  · rw [stageTransitionCell_inr]
    exact (SSet.yonedaEquiv_symm_comp (X := nerve P) (n := ⦋1⦌) _ _).trans
      (congrArg SSet.yonedaEquiv.symm (transition_edge q hq))
  · rw [stageTransitionCell_target, hq 2]

end

end DirectedPosetCoverColimitExamples
