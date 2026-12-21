module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``trivialModel_isExcellent, ``trivialModelCofibrationGenerators,
    ``trivialModel_enrichedInvertibility, ``isIso_strictClassifiedEdge_of_localized,
    ``walkingArrowToIsomorphism_extendStrictIsomorphism, ``isIso_pushoutInr_walkingArrowToIsomorphism]
