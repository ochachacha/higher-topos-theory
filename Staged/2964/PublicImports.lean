module

import AccessibleFunctorCompactTransport
import AccessibleFunctorSmallSlices

open HigherToposTheory.FunctorAccessibility

example : List Lean.Name :=
  [``preservesSmallFilteredFiberColimits_projection,
    ``filtered_joinDiagramComma_of_compactObjectPresentations,
    ``isSmallKappaCompact_compactGeneratorDiagram,
    ``exists_smallModel_joinDiagramComma_printedIndYoneda,
    ``exists_smallCofinal_joinDiagramComma_of_smallModel,
    ``exists_filteredDensityCone_printedIndYoneda,
    ``hasSmallKappaFilteredColimits_functorInd]
