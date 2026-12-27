module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.SpherePower

example : List Lean.Name := [
  ``nonempty_singularHomologySphereTwoIso,
  ``isZero_singularHomologySphereTwo,
  ``singularHomologyZeroSphereTwoIso,
  ``singularHomology_map_powerMap,
  ``singularHomology_map_powerMap_zero_deg]
