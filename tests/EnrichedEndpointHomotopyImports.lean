module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``enrichedPointCylinder_isGood, ``identityArrowClassifier_eq_desc,
   ``enrichedInversionUnit_isTrivialCofibration, ``enrichedEndpointHomotopy,
   ``enrichedPointCylinderOver, ``enrichedEndpointHomotopy_over]
