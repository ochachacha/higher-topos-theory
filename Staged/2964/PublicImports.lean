module

import AccessibleFunctorCompactTransport
import AccessibleFunctorSmallSlices
import AccessibleFunctorSmallGeneration
import AccessibleFunctorIndExtension

open HigherToposTheory.FunctorAccessibility

example : List Lean.Name :=
  [``preservesSmallFilteredFiberColimits_projection,
    ``filtered_joinDiagramComma_of_compactObjectPresentations,
    ``isSmallKappaCompact_compactGeneratorDiagram,
    ``exists_smallModel_joinDiagramComma_printedIndYoneda,
    ``exists_smallCofinal_joinDiagramComma_of_smallModel,
    ``exists_filteredDensityCone_printedIndYoneda,
    ``hasSmallKappaFilteredColimits_functorInd,
    ``exists_smallFilteredPresentation_joinDiagramComma,
    ``exists_smallModel_compactGeneratorFunctors,
    ``exists_sharpCardinalForSmallShape,
    ``smallGeneration_of_sharpRank,
    ``exists_sharpRank_smallModel_compactGeneratorFunctors,
    ``exists_indExtension_of_smallModel_compactGeneratorFunctors,
    ``exists_sharpRank_indEquivalence_functor_of_densityFiltered,
    ``exists_sharpRank_indEquivalence_functor_of_classifierComparison]
