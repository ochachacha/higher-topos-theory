module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``exists_boundedSimplicialShape, ``exists_compactStageDiagram,
   ``CompactStageColimits.ofHasColimits, ``CompactStageColimits.exists_iso_apex,
   ``CompactStageColimits.exists_small_core,
   ``HasSmallFixedVertexSimplices.small_rightMappingSpace,
   ``exists_small_retraction_representatives,
   ``exists_sharpRankStageColimit, ``exists_sharpRankCompactPresentation,
   ``IsKappaAccessibleQuasicategory.exists_small_rightMappingSpace,
   ``IsKappaAccessibleQuasicategory.sharpRank_compactModel_and_generates,
   ``IsKappaAccessibleQuasicategory.of_sharpRank,
   ``IsKappaAccessibleQuasicategory.of_sharpRank_of_small,
   ``exists_indEquivalence_of_sharpRank_of_ulift]
