module

import HigherToposTheory

open CategoryTheory MonoidalClosed
open HigherToposTheory HigherToposTheory.IndUniversalProperty

universe u v

example : List Lean.Name :=
  [``AdmitsSmallKappaFilteredColimits, ``PreservesSmallKappaFilteredColimits,
   ``continuousFunctors, ``mem_continuousFunctors_obj_zero,
   ``admitsSmallKappaFilteredColimits_indObjects, ``preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan,
   ``exists_isPointwiseLeftKan_of_originalCommaIndicesFiltered,
   ``isPointwiseLeftKan_iff_preservesSmallKappaFilteredColimits_of_originalCommaIndicesFiltered,
   ``categoricalEquivalences_yonedaRestriction_of_originalCommaIndicesFiltered]

example (A : SSet.{u}) [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) (D : SSet.{u + 1})
    [D.Quasicategory] (hD : AdmitsSmallKappaFilteredColimits D κ) (h : OriginalCommaIndicesFiltered A κ) :
    SSet.categoricalEquivalences
      ((continuousFunctors A κ D).ι ≫ (pre (printedIndYoneda A hκ)).app D) := by
  rw [← yonedaRestriction_eq]
  exact categoricalEquivalences_yonedaRestriction_of_originalCommaIndicesFiltered hκ hD h
