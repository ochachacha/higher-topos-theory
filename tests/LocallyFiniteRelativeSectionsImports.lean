import HigherToposTheory.Chapter7.LocallyFiniteRelativeSections

open HigherToposTheory

example : List Lean.Name :=
  [``RelativeMappingSpace.finiteFamilyEquiv,
    ``RelativeMappingSpace.finiteFamilyEquiv_naturality,
    ``RelativeRealization.SupportOpens.base_mem_opens_support,
    ``RelativeRealization.SupportOpens.HasSupportNeighborhoods.closed_support_intersection,
    ``RelativeRealization.SupportOpens.locallyFiniteSections,
    ``RelativeRealization.SupportOpens.finiteLocallyFiniteFamilyEquiv]
