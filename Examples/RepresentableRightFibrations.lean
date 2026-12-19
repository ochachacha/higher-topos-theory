import HigherToposTheory.Chapter4.RepresentableRightFibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
The identity right fibration of the walking arrow is classified by the
constant point diagram. Its terminal vertex represents the diagram, including
on the fiber over the nonterminal endpoint.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev base := (Δ[1] : SSet.{0})
private abbrev label := 𝟙 (coherentRealization.obj base)
private abbrev target : base _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
private abbrev source : base _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
private abbrev F := SimplicialPresheafDiagram.terminalDiagram (coherentRealization.obj base)
private abbrev U := (coherentUnstraighteningFunctor label).obj F

private theorem rightFibration_identity : rightFibrations (𝟙 base) :=
  MorphismProperty.of_isIso _ _

private def classifierIso : Over.mk (𝟙 base) ≅ U :=
  Over.mkIdTerminal.uniqueUpToIso (terminalUnstraighteningIsTerminal label)

private theorem pointwise_classifierIso : RightFibrationPointwiseEquivalence classifierIso.hom := by
  intro v
  have h :
      vertexFiberMap (𝟙 base) U.hom classifierIso.hom.left classifierIso.hom.w v =
        ((Over.pullback v).mapIso classifierIso).hom.left := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso ((Over.pullback v).mapIso classifierIso).hom.left :=
    Functor.map_isIso (Over.forget Δ[0]) ((Over.pullback v).mapIso classifierIso).hom
  change HasSimplicialHomotopyInverse
    (vertexFiberMap (𝟙 base) U.hom classifierIso.hom.left classifierIso.hom.w v)
  rw [h]
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.of_isIso _ _)

example :
    IsIso (toKanHomotopyCategory.map
      (rightFibrationEnrichedRepresentingMap F source ((𝟙 base : base ⟶ base).app (Opposite.op ⦋0⦌) target)
        (rightFibrationClassifiedPoint (𝟙 base) target F classifierIso.hom))) := by
  have (b : coherentRealization.obj base) : (F.presheaf.value b).KanComplex := by
    change IsFibrant (𝟙_ SSet.{0})
    exact (isFibrant_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2 inferInstance
  exact (isFinal_iff_isIso_rightFibrationEnrichedRepresentingMap (𝟙 base) rightFibration_identity
    target F classifierIso.hom pointwise_classifierIso).1 isFinal_stdSimplexOne_one source

private abbrev discretePair : SSet.{0} := (SimplicialObject.const (Type 0)).obj (Fin 2)
private abbrev discretePoint : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev discreteProjection : discretePair ⟶ discretePoint := SSet.const PUnit.unit

-- The strict fiber over the point has two components, and the chosen vertex has
-- no incoming edge from the second component.
example : ¬ contravariantHEquivalences discretePoint
    (rightFibrationPointInclusion discreteProjection (0 : Fin 2)) := by
  have hT : IsTerminal discretePoint := Functor.isTerminalConst _ Types.isTerminalPUnit
  have : discretePoint.KanComplex := (isFibrant_iff_of_isTerminal (𝟙 discretePoint) hT).2
    inferInstance
  have hp := (HomotopicalAlgebra.fibration_iff _).1 (SSet.fibration_of_const discreteProjection)
  rw [kanFibrations_eq_left_inf_right] at hp
  intro h
  have hFinal := isFinal_of_contravariantHEquivalences_rightFibrationPointInclusion
    discreteProjection hp.2 (0 : Fin 2) h
  obtain ⟨e, h₁, h₀⟩ := hFinal.exists_hom (1 : Fin 2)
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)
