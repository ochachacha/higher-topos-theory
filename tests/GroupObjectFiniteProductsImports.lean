module

import HigherToposTheory.Chapter7.GroupObjectFiniteProducts

/-! Quiet narrow-import check for `HigherToposTheory.Chapter7.GroupObjectFiniteProducts`. -/

open HigherToposTheory

noncomputable section

example := @AdmitsFiniteProducts
example := @PreservesFinalObjects
example := @PreservesBinaryProducts
example := @PreservesFiniteProductDiagrams
example := @PreservesFiniteProductDiagrams.preservesFinalObjects
example := @PreservesFiniteProductDiagrams.preservesBinaryProducts
example := @PreservesFiniteLimitDiagrams.preservesFiniteProductDiagrams
example := @IsLeftExact.preservesFiniteProductDiagrams
example := @isLimitDiagram_iff_isFinal_of_isInitial
example := @finite_nerve_discrete
example := @isLimitDiagram_postcomp_nerveMap
example := @preservesFiniteProductDiagrams_nerveMap
example := @admitsFiniteProducts_nerve
example := @faceProductSpan
example := @faceProductSpan_comp
example := @isGroupObject_iff_faceProductSpan
example := @isLeftExactAt_of_isFinal
example := @IsGroupObject.comp_of_preservesFinalObjects_and_binaryProducts
example := @IsGroupObject.comp_of_preservesFiniteProductDiagrams
example := @mem_groupObjects_postcomp_of_preservesFiniteProductDiagrams
example := @range_groupObjects_postcomp_le
example := @groupObjectsMapOfPreservesFiniteProducts
example := @groupObjectsMapOfPreservesFiniteProducts_ι

end
