module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedConeInterval
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.ClassicalEtalePostnikovNaturality

/-! The original bounded colimit cones on the Boolean coefficient interval over Spec ℤ. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality HoyoisFullDHI HypercoverInitiality

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Boolean negation compares both actual colimit cones and preserves their
specified charted base restrictions at both ends of the coefficient interval. -/
private theorem movingChartedBoundedConeInterval :
    let X := movingBase
    let J := topology X
    let hX := terminalIsTerminal (C := Site X)
    let D := fixedGlobalSectionsSiteData J
    let Y := discreteKan Bool
    let q := chartedLiftedEvaluationInterval J (X := ⊤_ (Site X)) boolFlip
    let r := chartedBoundedSourceInterval J (X := ⊤_ (Site X)) boolFlip
    let p := boundedIntervalBase J (X := ⊤_ (Site X))
    let e := chartedBoundedBaseEdge J hX D.I D.hIcof D.hIw D.dI Y
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
      (∀ i : Fin 2,
        (functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
          liftedOriginalEvaluationCone J (⊤_ (Site X)) Y ∧
        (functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
          boundedSourceCone J (⊤_ (Site X)) Y) ∧
      ∃ t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r),
        IsIso (homMk t) ∧ ((t.map (arrowEndpoint _ 0)).map p).edge = e.edge ∧
          ((t.map (arrowEndpoint _ 1)).map p).edge = e.edge := by
  dsimp only
  let J := topology movingBase
  let hX := terminalIsTerminal (C := Site movingBase)
  let D := fixedGlobalSectionsSiteData J
  refine ⟨boolFlip_edge_ne_id, ?_, exists_chartedBoundedConeInterval J hX D.I D.hIcof D.hIw D.dI boolFlip⟩
  intro i
  constructor
  · change (functionSpaceVertexEquiv _ _).symm
      ((coefficientInterval _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = _
    rw [coefficientInterval_vertex]
    fin_cases i <;> rfl
  · change (functionSpaceVertexEquiv _ _).symm
      ((coefficientInterval _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = _
    rw [coefficientInterval_vertex]
    fin_cases i <;> rfl

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
