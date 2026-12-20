module

import AccessibilityRankChangeCover
import AccessibilityRankRecognition

open HigherToposTheory

example : List Lean.Name :=
  [``HasSmallFixedVertexSimplices.small_rightMappingSpace,
   ``hasSmallFixedVertexSimplices_of_monoToPresheaves,
   ``exists_sharpRankStageColimit,
   ``exists_sharpRankStagePresentation,
   ``exists_sharpRankCompactPresentation,
   ``canonicalSlice_of_relativeSharpRankPresentation,
   ``CompactStageColimits.exists_retract_apex,
   ``exists_small_model_smallKappaCompactObjects_of_sharpRank,
   ``exists_printedInd_equivalence_of_small_compact_model,
   ``IsKappaAccessibleQuasicategory.exists_small_rightMappingSpace,
   ``exists_equivalence_smallKappaCompactObjects,
   ``IsKappaAccessibleQuasicategory.exists_small_model_sharpRank_compactObjects,
   ``IsKappaAccessibleQuasicategory.sharpRank_generates_original,
   ``isKappaAccessibleQuasicategory_of_sharpRank_of_densityFiltered]
