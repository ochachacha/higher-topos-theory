module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``coherentCorepresentableFamily,
  ``coherentCorepresentableLimitCone,
  ``coherentCorepresentableLimitCone_base,
  ``isLimitDiagram_coherentCorepresentableLimitCone,
  ``isKappaFiltered_of_preservesKappaSmallSpaceLimits_spaceColimitFunctor,
  ``isKappaFiltered_iff_preservesKappaSmallSpaceLimits_spaceColimitFunctor]
