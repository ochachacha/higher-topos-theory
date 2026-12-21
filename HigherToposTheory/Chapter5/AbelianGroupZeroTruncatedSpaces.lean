module

public import HigherToposTheory.Chapter5.AbelianGroupDiscretePresheafFaithfulness
public import HigherToposTheory.Chapter2.LowKanTruncation

/-!
# The discrete-space factor for the abelian-group Ind comparison

For [HTT Warning 5.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428),
the ordinary type-valued diagrams are compared to space-valued diagrams using the
actual map from types to constant Kan complexes.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The objects of the homotopy category of spaces represented by `0`-truncated
Kan complexes. -/
def zeroTruncatedSpace : ObjectProperty spaces.{u}.HomotopyCategory :=
  fun X ↦ IsHomotopyTruncated 0 (spaces.vertexEquiv (HomotopyCategory.objEquiv X)).obj

/-- The full subcategory of spaces on the `0`-truncated Kan complexes. -/
abbrev zeroTruncatedSpaces : spaces.{u}.Subcomplex :=
  fullSubcategory spaces.{u} zeroTruncatedSpace.{u}

/-- The actual discrete-space map with codomain restricted to `0`-truncated spaces. -/
def discreteSpacesToZeroTruncated : nerve (Type u) ⟶ (zeroTruncatedSpaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift discreteSpaces.{u} (range_le_fullSubcategory_of_vertices _ _ (by
    intro x
    obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective x
    rw [discreteSpaces_vertex]
    change IsHomotopyTruncated 0 (spaces.vertexEquiv (spaces.ofKan (discreteKan A))).obj
    rw [spaces.vertexEquiv_ofKan]
    exact isHomotopyTruncated_zero_const A))

/-- The factor recovers the original map strictly, not merely up to equivalence. -/
@[simp, reassoc]
theorem discreteSpacesToZeroTruncated_ι :
    discreteSpacesToZeroTruncated.{u} ≫ zeroTruncatedSpaces.{u}.ι = discreteSpaces.{u} :=
  Subcomplex.lift_ι _ _

end

end HigherToposTheory
