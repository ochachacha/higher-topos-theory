module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``IsLocalFibration, ``hasHomFibrations_of_fibration,
   ``lifts_enrichedEquivalence_of_fibration, ``ObjectFirst.rectifyAdjoinedLabels,
   ``liftWithOriginalObjectLabels, ``fibration_iff_isLocalFibration,
   ``isFibrant_iff_isLocallyFibrant]
