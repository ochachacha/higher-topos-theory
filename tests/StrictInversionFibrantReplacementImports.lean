module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``strictInversionMap, ``inl_strictInversionMap, ``inr_strictInversionMap,
   ``weakEquivalence_strictInversionMap, ``strictInversion_weakEquivalence_iff,
   ``enrichedInvertibility_iff_fibrant]
