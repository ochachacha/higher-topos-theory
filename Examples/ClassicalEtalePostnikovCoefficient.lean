module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
import all HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter7.SpaceColimitComponents
import all Examples.ClassicalEtaleCech
import HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient
import all Examples.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements

/-! The original moving Spec ℤ chart and Boolean coefficient. -/

open AlgebraicGeometry CategoryTheory MonoidalClosed CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

open EtaleSchemeComponents HypercoverIndex in
/-- The moving Čech chart supplies an actual bounded refinement at which the
original evaluated radial leg commutes with Boolean negation. -/
private theorem movingEvaluationLeg :
    (spacesEdgeOfHom boolFlip).edge ≠
        (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
      ∃ (b : ConnectedAffineSplitEtaleIndex movingBase) (f g : splitActual movingBase b ⟶ movingTarget)
        (d : BoundedSplitHypercover.Index (topology movingBase) (⊤_ (Site movingBase))),
        f ≠ g ∧
        Nonempty (decode (ObjectClass.split (topology movingBase) (⊤_ (Site movingBase))) d ⟶ b.obj) ∧
        let i := opObjEquiv.symm (boundedVertex (topology movingBase) (⊤_ (Site movingBase)) d)
        homMk (colimitConeLeg (evaluated (Q movingBase) (discreteKan Bool)) i) ≫
            evalCoefficientApex (Q movingBase) boolFlip =
          evalCoefficientStage (Q movingBase) boolFlip i ≫
            homMk (colimitConeLeg (evaluated (Q movingBase) (discreteKan Bool)) i) := by
  obtain ⟨b, f, g, hfg, _⟩ := movingCechRefinements
  obtain ⟨d, hd⟩ := exists_bounded_refinement b.obj
  exact ⟨boolFlip_edge_ne_id, b, f, g, d, hfg, hd, evalCoefficient_leg _ boolFlip _⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
