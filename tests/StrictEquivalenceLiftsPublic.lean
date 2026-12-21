module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``represents_homotopyIso, ``lifts_homotopyIso_iff,
   ``homotopyIsofibration_iff_equivalenceLifting, ``homotopyFunctor_map_point,
   ``homotopyCategoryToStrong_map_arrow, ``homotopyFunctor_comp_toStrong]
