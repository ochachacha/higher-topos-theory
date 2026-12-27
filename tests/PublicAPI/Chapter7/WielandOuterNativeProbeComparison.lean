import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite

example : List Lean.Name := [
  ``nativeOrbitDiagram, ``nativeOrbitRoundTripDiagram, ``nativeOrbitRoundTripDiagram_eq,
  ``nativeOrbitRoundTripDiagram_of_sheaf, ``nativeOrbitCounitHomotopy,
  ``nativeOrbitCounitHomotopy_cylinder, ``isIso_nativeOrbitCounitHomotopy_component, ``exists_orbitOuterNativeProbeComparison]
