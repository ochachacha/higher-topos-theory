module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``localizedClassifiedEdge_changeBase, ``isPushout_changeBaseInversion,
    ``enrichedInvertibility_reflects_changeBase]
