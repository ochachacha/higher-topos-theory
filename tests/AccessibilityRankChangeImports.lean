module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``exists_boundedSimplicialShape, ``exists_compactStageDiagram,
   ``CompactStageColimits.ofHasColimits, ``CompactStageColimits.exists_iso_apex,
   ``CompactStageColimits.exists_small_core,
   ``HasSmallFixedVertexSimplices.small_rightMappingSpace,
   ``exists_small_retraction_representatives]
