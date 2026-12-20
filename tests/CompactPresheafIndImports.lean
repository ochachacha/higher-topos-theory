module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``printedCompactPresheaves, ``mem_printedCompactPresheaves_vertex,
    ``exists_small_compactPrintedPresheaf_representatives,
    ``exists_small_equivalence_printedCompactPresheaves,
    ``exists_printedCompactPresheaf_presentation, ``printedCompactPresheaves_generate,
    ``printedCompactPresheafInd_equivalence, ``printedPresheafInd]
