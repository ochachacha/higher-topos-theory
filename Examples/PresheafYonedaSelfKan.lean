module

import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions
import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.LiteralRestrictedYonedaValues
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

open CategoryTheory Limits MonoidalClosed Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

private abbrev A := (Δ[1] : SSet.{0})
private abbrev a₀ : A _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev a₁ : A _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

private def sameUniverseIso (P : SSet.{1}) : (SSet.uliftFunctor.{1,1}).obj P ≅ P :=
  NatIso.ofComponents (fun d ↦ (Equiv.ulift.{1} : ULift.{1} (P.obj d) ≃ P.obj d).toIso) (by intros; rfl)

private def evaluation : PresheafAmbient.presheaves.{0,1} A ⟶ spaces.{0} :=
  (sameUniverseIso (printedPresheaves A)).hom ≫ evalAtVertex (printedYonedaEvaluationVertex a₁) spaces.{0}

private theorem locallySmallTinySpaces :
    ∀ x y : spaces.{0} _⦋0⦌, IsEssentiallySmallSpace.{0} (HigherToposTheory.rightMappingSpace x y) := by
  intro x y
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  let H := (ihom X.obj).obj Y.obj
  let : H.KanComplex := KanCat.kanComplex_sHom X Y
  let K := (SSet.uliftFunctor.{1,0}).obj H
  let : K.KanComplex := (kanComplex_ulift_iff H).2 inferInstance
  refine ⟨K, IndAmbient.small_lift.{0,1,0} H, inferInstance, ?_⟩
  exact ⟨spacesInternalHomToRightMapping X Y,
    simplicialGeometricWeakEquivalences_of_homotopyInverse (spacesInternalHomToRightMapping_homotopyInverse X Y)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem noBackwardEnrichedEdge :
    IsEmpty ((printedYonedaObject a₁ ⟶[SSet.{0}] printedYonedaObject a₀) _⦋0⦌) := by
  constructor
  intro m
  let C := realizationSingularCategory A
  let N := simplicialNerveFunctor.obj C
  let i : A ⟶ N := topologicalCoherentRealizationAdjunction.unit.app A
  let q := (coherentNerveEdgeEquiv (printedYonedaObject a₁) (printedYonedaObject a₀)).symm m
  have hsrc : SSet.yonedaEquiv (stdSimplex.δ 1 ≫ q.val) = i.app (op ⦋0⦌) a₁ :=
    (coherentNerveVertexEquiv C).injective (q.property.1.trans (printedYonedaObject_unit a₁).symm)
  have htgt : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ q.val) = i.app (op ⦋0⦌) a₀ :=
    (coherentNerveVertexEquiv C).injective (q.property.2.trans (printedYonedaObject_unit a₀).symm)
  let j : N.Edge (i.app (op ⦋0⦌) a₁) (i.app (op ⦋0⦌) a₀) :=
    SSet.Edge.ofTruncated ⟨SSet.yonedaEquiv q.val,
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) q.val).trans hsrc,
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) q.val).trans htgt⟩
  have hi : SimplicialMap.IsCategoricalEquivalence i := topologicalCoherentRealizationUnit_isCategoricalEquivalence A
  obtain ⟨ff⟩ := ((SimplicialMap.isGeometricEquivalence_iff i).1 hi).1.ordinary
  let : A.Quasicategory := quasicategory_stdSimplex 1
  obtain ⟨b, _⟩ := exists_edge_of_homotopyCategory_hom
    (ff.preimage (X := HomotopyCategory.mk a₁) (Y := HomotopyCategory.mk a₀) (HomotopyCategory.homMk j))
  have hm := stdSimplex.monotone_apply b.edge (show (0 : Fin 2) ≤ (1 : Fin 2) by decide)
  have hs : b.edge 0 = 1 := by
    have h := congrArg (fun s : A _⦋0⦌ ↦ s 0) b.src_eq
    exact h
  have ht : b.edge 1 = 0 := by
    have h := congrArg (fun s : A _⦋0⦌ ↦ s 0) b.tgt_eq
    exact h
  change b.edge 0 ≤ b.edge 1 at hm
  rw [hs, ht] at hm
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hm

set_option backward.isDefEq.respectTransparency false in
/-- The actual evaluation at the final vertex of the walking arrow supplies
a colimit-preserving functor whose original Yoneda restriction is nonconstant. -/
example :
    let f := PresheafAmbient.yoneda.{0,1} A ≫ evaluation
    f.app (op ⦋0⦌) (ULift.up (ULift.up a₀)) ≠ f.app (op ⦋0⦌) (ULift.up (ULift.up a₁)) ∧
    ∃ (G : spaces.{0} ⟶ PresheafAmbient.presheaves.{0,1} A) (η : AdjunctionUnitTransformation evaluation G),
      AreHomotopic (RefineAmbient.{1}.map G ≫ (refinementIso.{0,1} (printedPresheaves A)).hom ≫
          presheafValueUniverseLift.{0,1} A) (largeRestrictedYoneda f) ∧
      η.IsUnit ∧ (presheafYonedaUnitExtension A η).IsLeftKan := by
  let : A.Quasicategory := quasicategory_stdSimplex 1
  let f := PresheafAmbient.yoneda.{0,1} A ≫ evaluation
  have hF : PresheafAmbient.PreservesSmallColimits.{0} evaluation := by
    intro K _ q hq
    let p := (sameUniverseIso (printedPresheaves A)).hom
    have hq' := (isColimitDiagram_comp_iff_of_categoricalEquivalences (q := p)
      (categoricalEquivalences.of_isIso _) q).2 hq
    change IsColimitDiagram (q ≫ p ≫ evalAtVertex (printedYonedaEvaluationVertex a₁) spaces.{0})
    rw [← Category.assoc]
    exact (isColimitDiagram_functorSpaces_iff _).1 hq' _
  have hv (a : A _⦋0⦌) :
      (spaces.vertexEquiv (f.app (op ⦋0⦌) (ULift.up (ULift.up a)))).obj =
        (printedYonedaObject a₁ ⟶[SSet.{0}] printedYonedaObject a) := by
    have he : (f.app (op ⦋0⦌)) (ULift.up (ULift.up a)) =
        (evalAtVertex (printedYonedaEvaluationVertex a₁) spaces.{0}).app (op ⦋0⦌) (printedYonedaVertex a) := by
      change ((PresheafAmbient.yoneda.{0,1} A) ≫
        (sameUniverseIso (printedPresheaves A)).hom ≫ evalAtVertex (printedYonedaEvaluationVertex a₁) spaces.{0}).app
        (op ⦋0⦌) (ULift.up (ULift.up a)) = _
      rfl
    rw [he]
    change (spaces.vertexEquiv
      ((evalAtVertex (printedYonedaEvaluationVertex a₁) spaces.{0}).app (op ⦋0⦌) (printedYonedaVertex a))).obj = _
    rw [printedYonedaPresheaf_asVertex, eval_functionSpaceVertex]
    exact printedYonedaPresheaf_vertex a a₁
  refine ⟨?_, ?_⟩
  · intro h
    have hb : (printedYonedaObject a₁ ⟶[SSet.{0}] printedYonedaObject a₀) =
        (printedYonedaObject a₁ ⟶[SSet.{0}] printedYonedaObject a₁) := by
      rw [← hv a₀, ← hv a₁, h]
    let m := SSet.unitHomEquiv _ (eId SSet.{0} (printedYonedaObject a₁))
    exact noBackwardEnrichedEdge.false (hb.symm ▸ m)
  · exact exists_rightAdjoint_literalRestrictedYoneda_and_selfLeftKan A evaluation locallySmallTinySpaces hF

end

end HigherToposTheory
