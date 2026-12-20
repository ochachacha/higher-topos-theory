module

public import HigherToposTheory.Chapter1.SmithAccessibleArrowClasses

import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# Accessibility and combinatorial model categories

[HTT Corollary A.2.6.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=843)
(April 9, 2017, printed p. 825). Smith's accessibility theorem gives the
forward implication. The recognition theorem gives generators for the trivial
cofibrations by taking the cofibrations and weak equivalences of the given
model category as its input classes.
-/

public section

open CategoryTheory MorphismProperty HomotopicalAlgebra

universe w v u

namespace HigherToposTheory

/-- HTT Corollary A.2.6.11. In a locally presentable model category with a
small set of generating cofibrations, combinatoriality amounts to a small set
generating the original trivial cofibrations under weak saturation. This holds
exactly when the full subcategory of original weak equivalences in `Arrow C`
is accessible. -/
theorem combinatoriality_iff_accessible_weakEquivalences
    {C : Type u} [Category.{v} C] [M : ModelCategory C] [IsLocallyPresentable.{w} C]
    (I : MorphismProperty C) [IsSmall.{w} I]
    (hI : cofibrations C = weakSaturation.{w} I) :
    (∃ (J : MorphismProperty C) (_ : IsSmall.{w} J),
      trivialCofibrations C = weakSaturation.{w} J) ↔
    IsAccessibleSubcategory.{w} (fun f : Arrow C ↦ weakEquivalences C f.hom) := by
  constructor
  · rintro ⟨J, hSmall, hJ⟩
    let := hSmall
    obtain ⟨κ, hκ, _, _, hW⟩ := smith_accessible_arrowClasses I J hI hJ
    exact ⟨κ, hκ, hW⟩
  · intro hW
    let : (weakEquivalences C).HasTwoOutOfThreeProperty := M.cm2
    let : IsWeaklySaturated.{w} (cofibrations C ⊓ weakEquivalences C) := by
      change IsWeaklySaturated.{w} (trivialCofibrations C)
      rw [← fibrations_llp]
      infer_instance
    have hR : (cofibrations C).rlp ≤ weakEquivalences C := by
      rw [cofibrations_rlp]
      exact inf_le_right
    obtain ⟨N, hCof, hEquiv, _, J, hSmall, hJ⟩ :=
      exists_combinatorialModelCategory_of_accessible
        (cofibrations C) (weakEquivalences C) I hI hW hR
    -- The recognized model has the same two classes whose intersection is trivial cofibrations.
    refine ⟨J, hSmall, ?_⟩
    simp only [trivialCofibrations] at hJ ⊢
    simpa only [hCof, hEquiv] using hJ

end HigherToposTheory
