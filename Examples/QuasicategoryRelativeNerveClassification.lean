module

import HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification
import all HigherToposTheory.Chapter3.RelativeNerve
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.MarkedSimplicialSets

open CategoryTheory Limits SSet HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

/-! A varying quasicategory diagram on the walking arrow. The two original
edges over its nonidentity arrow have different coCartesian behavior. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]
private abbrev F : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (stdSimplex.δ (1 : Fin 2))

private theorem valuesQuasicategory (c : Fin 2) : (F.obj c).Quasicategory := by
  fin_cases c
  · exact quasicategory_stdSimplex 0
  · exact quasicategory_stdSimplex 1

private abbrev baseChain : ComposableArrows (Fin 2) 1 := 𝟭 (Fin 2)

private def edgeValue (e : I ⟶ I) (j : Fin 2) : (Δ[j.val] : SSet.{0}) ⟶ F.obj j :=
  Fin.cases (motive := fun j ↦ (Δ[j.val] : SSet.{0}) ⟶ F.obj j) (𝟙 P)
    (fun k ↦ by
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact e) j

private def overIndexArrow (e : I ⟶ I) (he : stdSimplex.δ (1 : Fin 2) ≫ e =
    stdSimplex.δ (1 : Fin 2)) : Simplex F 1 where
  base := baseChain
  value := edgeValue e
  compatible {i j} h := by
    by_cases hij : i = j
    · subst j
      have hin : prefixInclusion (show i.val ≤ i.val from h) = 𝟙 ⦋i.val⦌ := by
        apply SimplexCategory.Hom.ext _ _
        apply OrderHom.ext
        funext k
        rfl
      have hId : (𝟭 (Fin 2)).map (homOfLE h) = 𝟙 i := Subsingleton.elim _ _
      have hm : stdSimplex.map (𝟙 ⦋i.val⦌) = 𝟙 (Δ[i.val] : SSet.{0}) :=
        stdSimplex.map_id _
      have hF : F.map (𝟙 i) = 𝟙 (F.obj i) := F.map_id i
      rw [hin, hm, Category.id_comp, hId, hF]
      exact (Category.comp_id (edgeValue e i)).symm
    · have hlt := lt_of_le_of_ne h hij
      have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        change i.val < j.val at hlt
        have := j.isLt
        omega
      have hj : j = 1 := by
        apply Fin.ext
        change j.val = 1
        change i.val < j.val at hlt
        have := i.isLt
        omega
      subst i j
      change stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫ e =
        𝟙 P ≫ stdSimplex.δ 1
      rw [Category.id_comp, ← he]
      congr 1
      decide

private def originalEdge (e : I ⟶ I) (he : stdSimplex.δ (1 : Fin 2) ≫ e =
    stdSimplex.δ (1 : Fin 2)) : I ⟶ relativeNerve F :=
  SSet.yonedaEquiv.symm (overIndexArrow e he)

private theorem originalEdge_projection (e : I ⟶ I) (he : stdSimplex.δ (1 : Fin 2) ≫ e =
    stdSimplex.δ (1 : Fin 2)) :
    originalEdge e he ≫ relativeNerveProjection F = SSet.yonedaEquiv.symm baseChain := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, projection_comp, originalEdge, Equiv.apply_symm_apply]
  rfl

private theorem originalEdge_target_test (e : I ⟶ I) (he : stdSimplex.δ (1 : Fin 2) ≫ e =
    stdSimplex.δ (1 : Fin 2)) :
    IsEquivalenceInTarget (originalEdge e he) ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  unfold IsEquivalenceInTarget edgeTargetValue originalEdge
  rw [Equiv.apply_symm_apply]
  rfl

private theorem identityEdge_not_equivalence :
    ¬ Nonempty (Edge.mk' (SSet.yonedaEquiv (𝟙 I))).InvStruct := by
  rintro ⟨J⟩
  have hs : J.inv.edge 0 = 1 := congrArg (fun z : I _⦋0⦌ ↦ z 0) J.inv.src_eq
  have ht : J.inv.edge 1 = 0 := congrArg (fun z : I _⦋0⦌ ↦ z 0) J.inv.tgt_eq
  have hle := stdSimplex.monotone_apply J.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  change J.inv.edge 0 ≤ J.inv.edge 1 at hle
  rw [hs, ht] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

/-- Both original edges lie over the same nonidentity indexing arrow.
Only the edge with degenerate terminal value is coCartesian. -/
example : ∃ e g : I ⟶ relativeNerve F,
    e ≫ relativeNerveProjection F = SSet.yonedaEquiv.symm baseChain ∧
    g ≫ relativeNerveProjection F = SSet.yonedaEquiv.symm baseChain ∧
    IsCocartesianEdge (relativeNerveProjection F) e ∧
    ¬ IsCocartesianEdge (relativeNerveProjection F) g ∧
    IsClassifiedByStrictQuasicategoryDiagramNerve (relativeNerveProjection F) F valuesQuasicategory
      (strictQuasicategoryDiagramNerve F valuesQuasicategory) := by
  let c := stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2)
  have hc : stdSimplex.δ (1 : Fin 2) ≫ c = stdSimplex.δ (1 : Fin 2) := by
    rw [← Category.assoc,
      CosimplicialObject.δ_comp_σ_succ' stdSimplex (show (0 : Fin 1).succ = 1 from rfl),
      Category.id_comp]
  let x := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : P ⟶ I)
  have hx : SSet.yonedaEquiv c = I.σ (0 : Fin 1) x := by
    exact stdSimplex.yonedaEquiv_σ_comp _ _
  have hi : Nonempty (Edge.mk' (SSet.yonedaEquiv c)).InvStruct := by
    refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
    rw [Edge.mk'_edge, hx]
    rfl
  let e := originalEdge c hc
  let g := originalEdge (𝟙 I) (Category.comp_id _)
  obtain ⟨_, hEdge, hClassifies⟩ := relativeNerve_quasicategoryDiagram F valuesQuasicategory
  refine ⟨e, g, originalEdge_projection _ _, originalEdge_projection _ _, ?_, ?_, hClassifies⟩
  · exact (hEdge e).2 ((originalEdge_target_test _ _).2 hi)
  · intro h
    exact identityEdge_not_equivalence ((originalEdge_target_test _ _).1 ((hEdge g).1 h))
