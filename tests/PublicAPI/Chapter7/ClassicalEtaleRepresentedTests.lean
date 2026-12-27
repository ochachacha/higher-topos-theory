import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite
open HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

example : List Lean.Name :=
  [``connectedEtaleRepresentedTests, ``connectedEtaleZeroTests, ``connectedEtaleStageIso,
    ``connectedEtaleStageIso_naturality, ``connectedEtaleRepresentedTestsIso,
    ``connectedEtaleRepresentedTestsIso_class, ``connectedEtaleRefinements_final,
    ``connectedEtaleClassicalColimitIso, ``connectedEtaleClassicalColimitIso_leg,
    ``boundedPostnikovTestValue, ``boundedPostnikovTestValue_eq, ``boundedPostnikovWeakTest,
    ``postnikovTestSourceIso, ``connectedEtaleColimitIsoPostnikov, ``connectedEtaleColimitIsoPostnikov_leg,
    ``classicalSchemesInHomotopyCategory, ``classicalComponentsOnOriginal,
    ``actualClassicalRepresentedTests, ``actualClassicalRepresentedTestsRestriction,
    ``actualClassicalRepresentedTests_hasColimit, ``connectedToActualClassicalColimit,
    ``connectedToActualClassicalColimit_leg, ``actualClassicalColimitIsoPostnikov,
    ``actualClassicalColimitIsoPostnikov_leg]
