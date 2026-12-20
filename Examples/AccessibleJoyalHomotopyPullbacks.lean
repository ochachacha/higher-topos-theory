module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.FilteredUniverse
import HigherToposTheory.Chapter5.IndAmbientUniversalProperty
import HigherToposTheory.Chapter5.CompactYonedaInInd
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

/-!
The actual pullback projections over the Ind-category of the walking arrow
are accessible. A colimit of the Yoneda edge in the pullback projects to
the original Yoneda edge in both copies of the Ind-category.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private instance : I.Quasicategory := quasicategory_stdSimplex 1
private abbrev X : SSet.{1} := IndAmbient.ambientInd.{0,0,0} I Cardinal.aleph0
private instance : X.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
private abbrev p : X ⟶ X := 𝟙 X
private abbrev P : SSet.{1} := pullback p p
private abbrev a : P ⟶ X := pullback.fst _ _
private abbrev b : P ⟶ X := pullback.snd _ _

private theorem fixtureSquare : IsJoyalHomotopyCartesian a b p p :=
  IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback p p) (categoricalFibrations.id_mem X)

private instance : P.Quasicategory :=
  (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback p p)
    (categoricalFibrations_le_quasicategoryIsofibrations p (categoricalFibrations.id_mem X))).1

private abbrev edge : (Δ[1] : SSet.{1}) ⟶ X :=
  (LeanFormalizations.Quasicategories.uliftStdIso.{1,0} ⦋1⦌).inv ≫
    IndAmbient.lift.{1,0}.map ((LeanFormalizations.Quasicategories.uliftStdIso.{0,1} ⦋1⦌).inv ≫
      printedIndYoneda I Cardinal.isRegular_aleph0)

private abbrev pullbackDiagonal : X ⟶ P := pullback.lift p p rfl

private abbrev diag : (Δ[1] : SSet.{1}) ⟶ P :=
  pullback.lift edge edge rfl

example :
    IsAccessibleQuasicategoryInAmbient.{0,0} P ∧
      IsAccessibleFunctorInAmbient.{0,0} a ∧ IsAccessibleFunctorInAmbient.{0,0} b ∧
      IsAccessibleFunctorInAmbient.{0,0} pullbackDiagonal ∧
        ∃ c : simplicialRightCone (Δ[1] : SSet.{1}) ⟶ P,
          simplicialRightConeDiagram.app _ ≫ c = diag ∧
            IsColimitDiagram c ∧ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) ∧
              diag ≫ a = edge ∧ diag ≫ b = edge := by
  have hX : IsAccessibleQuasicategoryInAmbient.{0,0} X :=
    ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, I, inferInstance, 𝟙 X, categoricalEquivalences.id_mem _⟩
  have hp : IsAccessibleFunctorInAmbient.{0,0} p := by
    refine ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, ?_⟩
    intro K _ _ c hc
    change IsColimitDiagram (c ≫ 𝟙 X)
    exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc
  obtain ⟨hP, hBoth, ha, hb⟩ := fixtureSquare.accessibility hX hX hX hp hp
  have hDiag : IsAccessibleFunctorInAmbient.{0,0} pullbackDiagonal := by
    apply (hBoth hX pullbackDiagonal).2
    change IsAccessibleFunctorInAmbient.{0,0} (pullback.lift p p rfl ≫ pullback.fst p p) ∧
      IsAccessibleFunctorInAmbient.{0,0} (pullback.lift p p rfl ≫ pullback.snd p p)
    rw [pullback.lift_fst, pullback.lift_snd]
    exact ⟨hp, hp⟩
  refine ⟨hP, ha, hb, hDiag, ?_⟩
  have h := fixtureSquare.colimitDiagrams
    (exists_isColimitDiagram_stdSimplex 1) (exists_isColimitDiagram_stdSimplex 1)
    (isColimitDiagram_postcomp_stdSimplex p 1) (isColimitDiagram_postcomp_stdSimplex p 1) diag
  obtain ⟨c, hc, hCol⟩ := h.2
  obtain ⟨hA, hB⟩ := (h.1 c hc).1 hCol
  exact ⟨c, hc, hCol, hA, hB, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

private theorem yonedaVertices_distinct :
    (IndAmbient.ambientYoneda.{0,0,0} (A := I) Cardinal.isRegular_aleph0).app (op ⦋0⦌)
        (ULift.up (ULift.up (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≠
      (IndAmbient.ambientYoneda.{0,0,0} (A := I) Cardinal.isRegular_aleph0).app (op ⦋0⦌)
        (ULift.up (ULift.up (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) := by
  let J := (SSet.uliftFunctor.{1,0}).obj I
  let : J.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff I).2 inferInstance
  let x : J _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
  let y : J _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 1)
  let j := printedIndYoneda I Cardinal.isRegular_aleph0
  obtain ⟨hj⟩ := (printedIndYoneda_isFullyFaithful I Cardinal.isRegular_aleph0).ordinary
  intro h
  have hxy : j.app (op ⦋0⦌) y = j.app (op ⦋0⦌) x :=
    (congrArg ULift.down h).symm
  let e : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x :=
    hj.preimage (eqToHom (congrArg HomotopyCategory.mk hxy))
  obtain ⟨v, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e
  have h₁ : I.δ 1 v.edge.down = stdSimplex.obj₀Equiv.symm 1 := congrArg ULift.down v.src_eq
  have h₀ : I.δ 0 v.edge.down = stdSimplex.obj₀Equiv.symm 0 := congrArg ULift.down v.tgt_eq
  have ht : stdSimplex.obj₀Equiv (I.δ 1 v.edge.down) ≤ stdSimplex.obj₀Equiv (I.δ 0 v.edge.down) :=
    (stdSimplex.objEquiv v.edge.down).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [h₁, h₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at ht
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) ht

example : ∃ s t : P _⦋0⦌, a.app (op ⦋0⦌) s ≠ a.app (op ⦋0⦌) t := by
  let j := IndAmbient.ambientYoneda.{0,0,0} (A := I) Cardinal.isRegular_aleph0
  let x := j.app (op ⦋0⦌) (ULift.up (ULift.up (stdSimplex.obj₀Equiv.symm (0 : Fin 2))))
  let y := j.app (op ⦋0⦌) (ULift.up (ULift.up (stdSimplex.obj₀Equiv.symm (1 : Fin 2))))
  let k (z : X _⦋0⦌) : (Δ[0] : SSet.{1}) ⟶ P :=
    pullback.lift (SSet.const z) (SSet.const z) rfl
  have hk (z : X _⦋0⦌) : a.app (op ⦋0⦌) (SSet.yonedaEquiv (k z)) = z := by
    rw [← SSet.yonedaEquiv_comp, show k z ≫ a = SSet.const z from pullback.lift_fst _ _ _,
      SSet.yonedaEquiv_const]
  refine ⟨SSet.yonedaEquiv (k x), SSet.yonedaEquiv (k y), ?_⟩
  rw [hk, hk]
  exact yonedaVertices_distinct
