module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``PresheafAmbient.admitsSmallColimits_presheaves,
  ``essentialImage_colimitApex,
  ``essentialImage_isStableUnderSmallColimits,
  ``categoricalEquivalences_presheafFunctor_iff]
