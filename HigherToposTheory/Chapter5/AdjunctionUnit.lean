module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.RightMappingSpaces
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# Unit transformations for adjunctions

[HTT Proposition 5.2.2.8, April 2017, printed pp. 343–344](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=361)
uses a natural transformation from the identity to the composite of the
left and right functors. The comparison at a pair of objects is induced
by the right functor and composition with the component of the
transformation.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

local notation "RightMappingSpace" => LeanFormalizations.Quasicategories.rightMappingSpace

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}} (f : C ⟶ D) (g : D ⟶ C)

/-- An actual natural transformation from the identity to the composite
of the given left and right functors. -/
abbrev AdjunctionUnitTransformation := SSet.Homotopy (𝟙 C) (f ≫ g)

namespace AdjunctionUnitTransformation

variable {f g} (η : AdjunctionUnitTransformation f g)

/-- The edge of the natural transformation at the specified source object. -/
def component (x : C _⦋0⦌) : SSet.Edge x ((f ≫ g).app (op ⦋0⦌) x) :=
  Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x

/-- The comparison induced by the right functor and precomposition with
the unit component. We use right mapping spaces in the opposite
quasicategories, where precomposition becomes postcomposition. -/
def mappingSpaceComparison [C.Quasicategory] (x : C _⦋0⦌) (y : D _⦋0⦌) :
    RightMappingSpace (opObjEquiv.symm y : D.op _⦋0⦌)
        (opObjEquiv.symm (f.app (op ⦋0⦌) x)) ⟶
      RightMappingSpace (opObjEquiv.symm (g.app (op ⦋0⦌) y) : C.op _⦋0⦌)
        (opObjEquiv.symm x) := by
  let : C.op.Quasicategory := quasicategory_op
  let a : RightMappingSpace (opObjEquiv.symm y : D.op _⦋0⦌)
      (opObjEquiv.symm (f.app (op ⦋0⦌) x)) ⟶
        RightMappingSpace (opObjEquiv.symm (g.app (op ⦋0⦌) y) : C.op _⦋0⦌)
          (opObjEquiv.symm ((f ≫ g).app (op ⦋0⦌) x)) := by
    simpa only [SSet.opFunctor_map, Equiv.apply_symm_apply, NatTrans.comp_app,
      ConcreteCategory.comp_apply] using
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map g) (opObjEquiv.symm y)
          (opObjEquiv.symm (f.app (op ⦋0⦌) x))
  exact a ≫ rightMappingSpacePostcompose (opObjEquiv.symm (g.app (op ⦋0⦌) y))
    (opEdge (η.component x))

/-- The mapping-space condition for a unit uses the induced morphism in
the homotopy category of spaces at every pair of objects. -/
@[expose]
def IsUnit [C.Quasicategory] : Prop :=
  ∀ (x : C _⦋0⦌) (y : D _⦋0⦌),
    IsIso (toKanHomotopyCategory.map (η.mappingSpaceComparison x y))

end AdjunctionUnitTransformation

end

end HigherToposTheory
