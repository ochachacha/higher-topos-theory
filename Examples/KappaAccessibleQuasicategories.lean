module

import HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
import LeanFormalizations.Quasicategories.FilteredDiagrams

/-!
The Ind-category of the walking arrow has a small full compact generator in
a larger ambient universe. The cardinal and the smallness bound live in
different universes.
-/

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.IndAmbient
open LeanFormalizations.Quasicategories (isKappaFiltered_stdSimplexOne quasicategory_ulift_iff)
open scoped Simplicial

namespace HigherToposTheory.Examples.KappaAccessibleQuasicategories

private abbrev A : SSet.{0} := Δ[1]
private abbrev κ := Cardinal.aleph0.{3}
private abbrev C := ambientInd.{0, 3, 2} A κ

private instance : A.Quasicategory :=
  (isKappaFiltered_stdSimplexOne.{0, 3} Cardinal.isRegular_aleph0).quasicategory

private instance : C.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance

example :
    let Q := smallKappaCompactObjects.{2, 3, 0} C κ
    IsEssentiallySmallQuasicategory.{0} (Q : SSet.{2}) ∧
      GeneratesUnderSmallKappaFilteredColimits.{0, 3, 2} Q.ι κ := by
  have h : IsKappaAccessibleQuasicategoryInAmbient.{0, 3, 2} C κ :=
    ⟨A, inferInstance, 𝟙 C, categoricalEquivalences.id_mem C⟩
  have h' : (∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{0} (rightMappingSpace x y)) ∧
      HasSmallKappaFilteredColimits.{2, 3, 0} C κ ∧
      IsEssentiallySmallQuasicategory.{0} (smallKappaCompactObjects.{2, 3, 0} C κ : SSet.{2}) ∧
      GeneratesUnderSmallKappaFilteredColimits.{0, 3, 2} (smallKappaCompactObjects.{2, 3, 0} C κ).ι κ :=
    ((isKappaAccessibleQuasicategory_tfae_in_ambient.{0, 3, 2} C
      Cardinal.isRegular_aleph0).out 1 2).1 h
  exact h'.2.2

end HigherToposTheory.Examples.KappaAccessibleQuasicategories
