module

import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
import HigherToposTheory.Chapter7.HypercompletionExistence
import all Examples.HypercoverShapeCoefficients

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality SliceClassification
open LocalModelStructure
open LeanFormalizations.Quasicategories

noncomputable section

local notation "Shv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hyp" => SSet.Subcomplex.toSSet (hypercompletion Shv)

private def terminalBase : IsTerminal base :=
  IsTerminal.ofUniqueHom (fun _ ↦ PUnit.unit) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The actual colimit comparison intertwines the two actions of Boolean negation. -/
private theorem boundedActualComparison_moves :
    ∃ (a : presheaves (nerve Site) ⟶ Shv) (L : Shv ⟶ Hyp)
      (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
      (hL : IsQuasicategoryLeftAdjoint L (hypercompletion Shv).ι)
      (haLex : IsLeftExact a) (hLLex : IsLeftExact L),
      let e := spacesEdgeOfHom flip
      let H := boundedActualCoefficientCylinder J terminalBase a L ha hL haLex hLLex
      let T := boundedNaturalComparison J terminalBase a L ha hL haLex hLLex H
      e.edge ≠ (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
        homMk (e.map _) ≫ homMk (homEdge T _) = homMk (homEdge T _) ≫ homMk (e.map _) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  exact ⟨a, L, ha.adjunction, hL.adjunction, ha.leftExact, hL.leftExact, flip_ne_id,
    homEdge_naturality _ _⟩

end
end HigherToposTheory.HypercoverIndexExample
