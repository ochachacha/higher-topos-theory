module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``represents_homotopyIso, ``lifts_homotopyIso_iff,
   ``homotopyIsofibration_iff_equivalenceLifting]
