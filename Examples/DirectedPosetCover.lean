module

import HigherToposTheory.Chapter5.DirectedPosetCover
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Order.Interval.Set.Monotone

/-! The cover of `ℕ` by its finite initial segments, with its strict stage transitions. -/

open CategoryTheory Limits Limits.CompleteLattice HigherToposTheory
  HigherToposTheory.DirectedPosetCover

namespace DirectedPosetCoverExamples

private abbrev initialSegments : ℕ →o Set ℕ := ⟨Set.Iic, monotone_Iic⟩

private theorem initialSegments_cover (a : ℕ) : ∃ j : ℕ, a ∈ initialSegments j :=
  ⟨a, by change a ≤ a; exact le_rfl⟩

example (j : ℕ) : (initialSegments j).Finite :=
  Set.finite_Iic j

example : IsCofinal (nerveMap (projection initialSegments)) :=
  isCofinal_nerveMap_projection initialSegments initialSegments_cover

private abbrev pointAtOne : initialSegments 1 := ⟨1, by change (1 : ℕ) ≤ 1; exact le_rfl⟩
private abbrev pointAtThree : initialSegments 3 := ⟨3, by change (3 : ℕ) ≤ 3; exact le_rfl⟩
private abbrev oneToThree : (1 : ℕ) ⟶ 3 := homOfLE (by decide)

-- The inclusion from stage 1 to stage 3 keeps each element and misses the new top element.
example : ((transition initialSegments oneToThree).obj pointAtOne : ℕ) = 1 := by
  rfl

example : ¬ Function.Surjective (transition initialSegments oneToThree).obj := by
  intro h
  obtain ⟨a, ha⟩ := h pointAtThree
  have he := congrArg Subtype.val ha
  change a.1 = 3 at he
  have hle : a.1 ≤ 1 := a.2
  omega

-- The strict fiber over 3 contains the actual point (3, 3).
example : (stageFiberIso initialSegments 3 pointAtThree).1.1 = ((3, 3) : ℕ × ℕ) := by
  rfl

private abbrev intervalDiagram : ℕ ⥤ Set ℕ :=
  initialSegments.monotone.functor

private theorem stageObject (j : ℕ) :
    (stageColimitDiagram initialSegments intervalDiagram).obj j = Set.Iic j := by
  rw [stageColimitDiagram_obj, colimit_eq_iSup]
  ext a
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion]
  change (∃ i : initialSegments j, a ≤ i.1) ↔ a ≤ j
  exact ⟨fun ⟨i, hi⟩ => hi.trans i.2, fun h => ⟨⟨j, by change j ≤ j; exact le_rfl⟩, h⟩⟩

example : (stageColimitDiagram initialSegments intervalDiagram).obj 1 <
    (stageColimitDiagram initialSegments intervalDiagram).obj 3 := by
  rw [stageObject, stageObject]
  exact Set.Iic_ssubset_Iic.mpr (by decide : (1 : ℕ) < 3)

example : colimit (stageColimitDiagram initialSegments intervalDiagram) = Set.univ := by
  rw [colimit_eq_iSup]
  ext a
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨a, ?_⟩
  change a ∈ (stageColimitDiagram initialSegments intervalDiagram).obj a
  rw [stageObject]
  exact Set.mem_Iic.mpr le_rfl

-- The comparison respects the genuine map between two distinct stage colimits and the
-- iterated leg indexed by stage 3.
example :
    colimit.ι (inclusion initialSegments 1 ⋙ intervalDiagram) pointAtOne ≫
      (stageColimitDiagram initialSegments intervalDiagram).map oneToThree ≫
      colimit.ι (stageColimitDiagram initialSegments intervalDiagram) 3 ≫
      (colimitStageIso initialSegments intervalDiagram initialSegments_cover).hom =
        colimit.ι intervalDiagram (1 : ℕ) := by
  erw [← Category.assoc, ι_stageColimitDiagram_map]
  exact ι_colimitStageIso_hom initialSegments intervalDiagram initialSegments_cover 3
    ((transition initialSegments oneToThree).obj pointAtOne)

end DirectedPosetCoverExamples
