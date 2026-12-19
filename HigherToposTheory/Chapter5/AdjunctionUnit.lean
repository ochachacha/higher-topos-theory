module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.RightMappingSpaces
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.CartesianExponentials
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

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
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

private theorem whiskerLeft_finalEdge (K : SSet.{u}) :
    K ◁ stdSimplex.δ (0 : Fin 2) = fst K Δ[0] ≫ IntervalCorrespondence.intervalFace K 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem intervalFace_comp_whiskerRight {K L : SSet.{u}} (f : K ⟶ L) (i : Fin 2) :
    IntervalCorrespondence.intervalFace K i ≫ f ▷ (Δ[1] : SSet.{u}) =
      f ≫ IntervalCorrespondence.intervalFace L i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

/-- Fill the triangle of natural transformations whose long edge is the
left cylinder and whose last edge is the right cylinder evaluated on the
left functor. The base triangle is the degeneracy of the forward edge
at its source. -/
theorem exists_adjunctionCylinderTriangle {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    (hp : IsCartesianFibration M.projection) (f : C ⟶ D) (g : D ⟶ C)
    (F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hG : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ G.hom)) :
    ∃ T : C ⊗ (Δ[2] : SSet.{u}) ⟶ M.total,
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ T = f ▷ (Δ[1] : SSet.{u}) ≫ G.hom ∧
        C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = F.hom ∧
        T ≫ M.projection = snd C Δ[2] ≫ stdSimplex.σ (0 : Fin 2) := by
  let U := curry F.hom
  let V := curry (f ▷ (Δ[1] : SSet.{u}) ≫ G.hom)
  let p := (ihom C).map M.projection
  have hV : IsCartesianEdge p V := (isCartesianEdge_ihom_map_iff hp C V).2 fun x ↦ by
    rw [comp_evalAtVertex, uncurry_curry]
    have he : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ f ▷ (Δ[1] : SSet.{u}) =
        IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [← Category.assoc, he]
    exact hG _
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ V = stdSimplex.δ (0 : Fin 2) ≫ U := by
    apply uncurry_injective
    simp only [U, V, uncurry_natural_left, uncurry_curry, whiskerLeft_finalEdge, Category.assoc,
      reassoc_of% (intervalFace_comp_whiskerRight f (1 : Fin 2)), F.atTarget, G.atTarget]
  have hBase : V ≫ p = U ≫ p := by
    apply uncurry_injective
    simp [U, V, p, uncurry_natural_right, uncurry_curry, Category.assoc, F.over, G.over]
  obtain ⟨T, hLast, hLong, hOver⟩ := exists_triangle_of_isCartesianEdge p hV hTarget hBase
  refine ⟨uncurry T, ?_, ?_, ?_⟩
  · simpa only [V, uncurry_natural_left, uncurry_curry] using congrArg uncurry hLast
  · simpa only [U, uncurry_natural_left, uncurry_curry] using congrArg uncurry hLong
  · rw [← uncurry_natural_right, hOver, uncurry_natural_left]
    have hU : uncurry (U ≫ p) = snd C Δ[1] := by
      change uncurry (curry F.hom ≫ (ihom C).map M.projection) = _
      rw [uncurry_natural_right, uncurry_curry, F.over]
    rw [hU, CartesianMonoidalCategory.whiskerLeft_snd]

/-- If the source identification is a strict isomorphism, the first
side of the natural triangle gives the candidate unit in the original
source quasicategory. -/
theorem exists_adjunctionUnitTransformation_of_isIso_source {C D : SSet.{u}}
    (M : IntervalCorrespondence C D) [IsIso M.source]
    (hp : IsCartesianFibration M.projection) (f : C ⟶ D) (g : D ⟶ C)
    (F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hG : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ G.hom)) :
    ∃ (η : AdjunctionUnitTransformation f g) (T : C ⊗ (Δ[2] : SSet.{u}) ⟶ M.total),
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ T = f ▷ (Δ[1] : SSet.{u}) ≫ G.hom ∧
        C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = F.hom ∧
        T ≫ M.projection = snd C Δ[2] ≫ stdSimplex.σ (0 : Fin 2) ∧
        η.h ≫ M.sourceInclusion = C ◁ stdSimplex.δ (2 : Fin 3) ≫ T := by
  obtain ⟨T, hLast, hLong, hOver⟩ := exists_adjunctionCylinderTriangle M hp f g F G hG
  let U := C ◁ stdSimplex.δ (2 : Fin 3) ≫ T
  have hU : U ≫ M.projection =
      stdSimplex.isTerminalObj₀.from (C ⊗ Δ[1]) ≫ stdSimplex.δ (1 : Fin 2) := by
    change (C ◁ stdSimplex.δ (2 : Fin 3) ≫ T) ≫ M.projection = _
    rw [Category.assoc, hOver, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      stdSimplex_δ_two_comp_σ_zero]
    rw [← Category.assoc (snd C Δ[1])]
    exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let V : C ⊗ (Δ[1] : SSet.{u}) ⟶ correspondenceFiber M.projection 0 :=
    pullback.lift U (stdSimplex.isTerminalObj₀.from _) (by
      rw [hU, stdSimplex.δ_one_eq_const])
  let η := V ≫ inv M.source
  have hη : η ≫ M.sourceInclusion = U := by
    change (V ≫ inv M.source) ≫ M.source ≫ pullback.fst _ _ = U
    rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  have hStart : (SSet.ι₀ : C ⟶ C ⊗ Δ[1]) ≫ C ◁ stdSimplex.δ (2 : Fin 3) =
      IntervalCorrespondence.intervalFace C 0 ≫ C ◁ stdSimplex.δ (1 : Fin 3) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalFace]
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₀_snd_assoc,
        IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
      rfl
  have hEnd : (SSet.ι₁ : C ⟶ C ⊗ Δ[1]) ≫ C ◁ stdSimplex.δ (2 : Fin 3) =
      IntervalCorrespondence.intervalFace C 0 ≫ C ◁ stdSimplex.δ (0 : Fin 3) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalFace]
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₁_snd_assoc,
        IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
      rfl
  let : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    constructor
    intro Z a b _
    exact stdSimplex.isTerminalObj₀.hom_ext a b
  let : Mono M.sourceInclusion := mono_comp _ _
  refine ⟨{ h := η, h₀ := ?_, h₁ := ?_, rel := ?_ }, T, hLast, hLong, hOver, hη⟩
  · change SSet.ι₀ ≫ η = 𝟙 C
    apply (cancel_mono M.sourceInclusion).1
    rw [Category.assoc, hη, Category.id_comp]
    change SSet.ι₀ ≫ C ◁ stdSimplex.δ (2 : Fin 3) ≫ T = M.sourceInclusion
    rw [← Category.assoc, hStart, Category.assoc, hLong, F.atSource]
  · change SSet.ι₁ ≫ η = f ≫ g
    apply (cancel_mono M.sourceInclusion).1
    rw [Category.assoc, hη]
    change SSet.ι₁ ≫ C ◁ stdSimplex.δ (2 : Fin 3) ≫ T = (f ≫ g) ≫ M.sourceInclusion
    rw [← Category.assoc, hEnd, Category.assoc, hLast, ← Category.assoc,
      intervalFace_comp_whiskerRight, Category.assoc, G.atSource, Category.assoc]
  · exact ((SSet.Subcomplex.isInitialBot (X := C)).isInitialObj
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

end

end HigherToposTheory
