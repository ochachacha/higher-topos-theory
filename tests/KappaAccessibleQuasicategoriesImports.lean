module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``IsKappaAccessibleQuasicategory,
  ``IsKappaAccessibleQuasicategory.exists_small_rightMappingSpace,
  ``IsKappaAccessibleQuasicategoryInAmbient,
  ``isKappaAccessibleQuasicategoryInAmbient_iff,
  ``isKappaAccessibleQuasicategory_tfae_in_ambient,
  ``exists_equivalence_smallKappaCompactObjects,
  ``IndAmbient.liftCompactIndObjectsIso_inclusion]
