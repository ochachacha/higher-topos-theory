module

public import HigherToposTheory.Chapter2.ContravariantModelStructure
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
public import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
public import LeanFormalizations.Quasicategories.PointOvercategoryYoneda

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import all HigherToposTheory.Chapter1.CoherentRealizationJoin
import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentRelativeFirstFiberNaturality
import all HigherToposTheory.Chapter2.RelativeRightConeBaseChange
import HigherToposTheory.Chapter2.OrdinalFirstFiberMate
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.StraighteningPointIso
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# Representable right fibrations

[HTT Proposition 4.4.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=318)
(April 9, 2017, printed pp. 300–301). The comparison is induced by applying
the given right fibration to the join extensions at the chosen vertex.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {X C : SSet.{u}}

local instance : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint

/-- The map from the chosen vertex, regarded as a map over the original base. -/
def rightFibrationPointInclusion (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶ Over.mk p :=
  Over.homMk (SSet.const x) rfl

/-- In the slice span for the chosen vertex, the fiber map from the overcategory
of that vertex in the total space to the strict fiber of the original map. -/
abbrev rightFibrationSliceFiberMap (p : X ⟶ C) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    pullback (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)
        (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) :=
  vertexFiberMap _ p (leftJoinExtensionsProjection (SSet.const x)) rfl (SSet.const d)

/-- In the same slice span, the fiber map obtained by applying the original
map to cones. Its target is the right mapping space to the image vertex. -/
abbrev rightFibrationSlicePostcompFiberMap (p : X ⟶ C) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    pullback (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)
        (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      pullback (leftJoinExtensionsProjection ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p))
        (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) :=
  vertexFiberMap _ _ (leftJoinExtensionsPostcomp (SSet.const x) p)
    (leftJoinExtensionsPostcomp_projection _ _) (SSet.const d)

/-- The left leg of the overcategory span is a trivial Kan fibration on
the strict fiber over every base vertex. -/
theorem rlp_rightFibrationSlicePostcompFiberMap (p : X ⟶ C) (hp : rightFibrations p)
    (x : X _⦋0⦌) (d : C _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (rightFibrationSlicePostcompFiberMap p x d) := by
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_vertexFiberMap _ _ _ (leftJoinExtensionsPostcomp_projection _ _)
      (SSet.const d))
    (rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations hp (SSet.const x))

/-- The right leg of the overcategory span is a trivial Kan fibration on all
strict vertex fibers exactly when the original vertex is final. -/
theorem isFinal_iff_rlp_rightFibrationSliceFiberMap [X.Quasicategory]
    (p : X ⟶ C) (x : X _⦋0⦌) :
    IsFinal X x ↔ ∀ d, (monomorphisms SSet.{u}).rlp (rightFibrationSliceFiberMap p x d) := by
  let q := leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  rw [isFinal_iff_rlp_leftJoinExtensionsProjection]
  constructor
  · intro hq d
    exact (monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_vertexFiberMap (q ≫ p) p q rfl (SSet.const d)) hq
  · intro h
    apply rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap (q ≫ p) p q rfl
      (rightFibrations_leftJoinExtensionsProjection _)
    intro v
    obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero]
    exact h d

private abbrev rightFibrationSliceFiber (p : X ⟶ C) (x : X _⦋0⦌)
    (d : C _⦋0⦌) : SSet.{u} :=
  pullback (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)
    (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)

private def rightFibrationSliceToKan [X.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p)
    (x : X _⦋0⦌) (d : C _⦋0⦌) : KanHomotopyCategory.{u} :=
  ⟨rightFibrationSliceFiber p x d,
    kanComplex_pullback_of_rightFibrations _
      (rightFibrations.comp_mem _ _ (rightFibrations_leftJoinExtensionsProjection _) hp) _⟩

/-- The right mapping space from a base vertex to the image of the chosen
vertex, presented as the original strict fiber of the base overcategory. -/
@[expose] def rightFibrationBaseSliceToKan [C.Quasicategory] (p : X ⟶ C)
    (x : X _⦋0⦌) (d : C _⦋0⦌) : KanHomotopyCategory.{u} :=
  ⟨pullback (leftJoinExtensionsProjection ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p))
      (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C),
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _⟩

/-- The value at a vertex of the strict Kan-fiber model for a right fibration. -/
@[expose] def rightFibrationFiberToKan (p : X ⟶ C) (hp : rightFibrations p)
    (d : C _⦋0⦌) : KanHomotopyCategory.{u} :=
  ⟨pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C),
    kanComplex_pullback_of_rightFibrations _ hp _⟩

private theorem isIso_rightFibrationSlicePostcompFiberClass [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    IsIso (KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
      (Y := rightFibrationBaseSliceToKan p x d) (rightFibrationSlicePostcompFiberMap p x d)) := by
  apply (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_rightFibrationSlicePostcompFiberMap p hp x d)

/-- The actual homotopy-class comparison from the vertex overcategory fiber
to the strict fiber, given by inverting the left leg of the slice span. -/
def rightFibrationSliceComparison [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    rightFibrationBaseSliceToKan p x d ⟶ rightFibrationFiberToKan p hp d :=
  letI := isIso_rightFibrationSlicePostcompFiberClass p hp x d
  inv (KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (rightFibrationSlicePostcompFiberMap p x d)) ≫
    KanHomotopyCategory.classOf (rightFibrationSliceFiberMap p x d)

/-- The comparison on the actual Kan fibers is invertible everywhere exactly
when the original vertex is final. -/
theorem isFinal_iff_isIso_rightFibrationSliceComparison [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) :
    IsFinal X x ↔ ∀ d, IsIso (rightFibrationSliceComparison p hp x d) := by
  rw [isFinal_iff_rlp_rightFibrationSliceFiberMap]
  apply forall_congr'
  intro d
  let l := KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationBaseSliceToKan p x d) (rightFibrationSlicePostcompFiberMap p x d)
  let r := KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationFiberToKan p hp d) (rightFibrationSliceFiberMap p x d)
  let : IsIso l := isIso_rightFibrationSlicePostcompFiberClass p hp x d
  change (monomorphisms SSet.{u}).rlp (rightFibrationSliceFiberMap p x d) ↔ IsIso (inv l ≫ r)
  have h : IsIso (inv l ≫ r) ↔ IsIso r :=
    ⟨fun _ ↦ IsIso.of_isIso_comp_left (inv l) r, fun _ ↦ IsIso.comp_isIso⟩
  rw [h]
  change _ ↔ IsIso (KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationFiberToKan p hp d) (rightFibrationSliceFiberMap p x d))
  have hc := KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := rightFibrationSliceToKan p hp x d) (Y := rightFibrationFiberToKan p hp d)
    (rightFibrationSliceFiberMap p x d)
  constructor
  · intro hr
    exact hc.2 (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hr)
  · intro hs
    have hr := hc.1 hs
    let : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
      (rightFibrationFiberToKan p hp d).isKan
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
      (rightFibrations.of_isPullback (isPullback_vertexFiberMap _ _ _ rfl (SSet.const d))
        (rightFibrations_leftJoinExtensionsProjection _)) hr

/-- Use the actual overcategory of the image point, retaining the composite
chosen point map so its two appearances in the slice have the same type. -/
abbrev rightFibrationBaseSlice (p : X ⟶ C) (x : X _⦋0⦌) : Over C :=
  Over.mk (leftJoinExtensionsProjection ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p))

@[expose] def rightFibrationSlicePostcomp (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶
      rightFibrationBaseSlice p x :=
  Over.homMk (leftJoinExtensionsPostcomp (SSet.const x) p) (leftJoinExtensionsPostcomp_projection _ _)

private def pointSliceProjection (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶
      Over.mk p :=
  Over.homMk (leftJoinExtensionsProjection (SSet.const x)) rfl

@[expose] def rightFibrationTotalSliceIdentity (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶
      Over.mk (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) :=
  Over.homMk (SSet.const (pointOvercategoryIdentity x)) (by
    change SSet.const (pointOvercategoryIdentity x) ≫
      (leftJoinExtensionsProjection (SSet.const x) ≫ p) = SSet.const x ≫ p
    rw [← Category.assoc, pointOvercategoryIdentity_comp_projection])

/-- The actual image of the identity in the slice at the chosen vertex. -/
abbrev rightFibrationBaseSliceIdentity (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶ rightFibrationBaseSlice p x :=
  rightFibrationTotalSliceIdentity p x ≫ rightFibrationSlicePostcomp p x

private theorem leftJoinExtensions_transport_right {K : SSet.{u}} {a a' : K ⟶ C}
    (h : a = a') {n : SimplexCategoryᵒᵖ} (t : (leftJoinExtensions a).obj n) :
    ((eqToHom (congrArg leftJoinExtensions h)).app n t).right = t.right := by
  subst a'
  rfl

private theorem rightFibrationBaseSliceIdentity_rightAnodyne [C.Quasicategory]
    (p : X ⟶ C) (x : X _⦋0⦌) :
    rightAnodyneExtensions (rightFibrationBaseSliceIdentity p x).left := by
  let c := p.app (op ⦋0⦌) x
  let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let h : a ≫ p = SSet.const c := SSet.const_comp x p
  let e := eqToIso (congrArg leftJoinExtensions h)
  have hv : e.hom.app (op ⦋0⦌)
      ((leftJoinExtensionsPostcomp a p).app (op ⦋0⦌) (pointOvercategoryIdentity x)) =
      pointOvercategoryIdentity c := by
    apply Under.UnderMorphism.ext
    change ((eqToHom (congrArg leftJoinExtensions h)).app _ _).right = _
    rw [leftJoinExtensions_transport_right h, pointOvercategoryIdentity_right]
    change (pointOvercategoryIdentity x).right ≫ p = _
    rw [pointOvercategoryIdentity_right]
    exact SSet.const_comp x p
  have he : (rightFibrationBaseSliceIdentity p x).left ≫ e.hom =
      (SSet.const (pointOvercategoryIdentity c) : (Δ[0] : SSet.{u}) ⟶ _) := by
    change (SSet.const (pointOvercategoryIdentity x) ≫ leftJoinExtensionsPostcomp a p) ≫ e.hom = _
    calc
      _ = SSet.const ((leftJoinExtensionsPostcomp a p).app (op ⦋0⦌)
          (pointOvercategoryIdentity x)) ≫ e.hom :=
        congrArg (· ≫ e.hom) (SSet.const_comp _ _)
      _ = _ := (SSet.const_comp _ _).trans (congrArg SSet.const hv)
  let ae : Arrow.mk (rightFibrationBaseSliceIdentity p x).left ≅
      Arrow.mk (SSet.const (pointOvercategoryIdentity c) : (Δ[0] : SSet.{u}) ⟶ _) :=
    Arrow.isoMk (Iso.refl _) e (by
      change 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (pointOvercategoryIdentity c) =
        (rightFibrationBaseSliceIdentity p x).left ≫ e.hom
      rw [Category.id_comp, he])
  exact (rightFibrations.llp.arrow_mk_iso_iff ae).2
    (isFinal_pointOvercategoryIdentity c).rightAnodyneExtensions_point

private theorem exists_rightFibrationSlicePostcomp_section (p : X ⟶ C) (hp : rightFibrations p)
    (x : X _⦋0⦌) :
    ∃ s : rightFibrationBaseSlice p x ⟶
      Over.mk (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p),
      s ≫ rightFibrationSlicePostcomp p x = 𝟙 _ ∧
        rightFibrationBaseSliceIdentity p x ≫ s = rightFibrationTotalSliceIdentity p x := by
  let f := rightFibrationSlicePostcomp p x
  let i := rightFibrationTotalSliceIdentity p x
  let j := rightFibrationBaseSliceIdentity p x
  let : Mono j.left := ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h : HasLiftingProperty j.left f.left :=
    rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations hp
      (SSet.const x) _ inferInstance
  let sq : CommSq i.left j.left f.left (𝟙 _) := ⟨(Category.comp_id _).symm⟩
  let ⟨s, hs₁, hs₂⟩ := (h.sq_hasLift sq).exists_lift.some
  refine ⟨Over.homMk s ?_, Over.OverMorphism.ext hs₂, Over.OverMorphism.ext hs₁⟩
  rw [← f.w, ← Category.assoc, hs₂, Category.id_comp]

/-- A map from the actual vertex overcategory to the original right fibration.
It is obtained by fixing the original identity while lifting along
postcomposition. -/
def rightFibrationSliceRepresentative (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) :
    rightFibrationBaseSlice p x ⟶ Over.mk p :=
  (exists_rightFibrationSlicePostcomp_section p hp x).choose ≫ pointSliceProjection p x

/-- Evaluation at the identity gives the originally chosen point over the
base. Thus the representative preserves the specified class in the fiber. -/
theorem rightFibrationBaseSliceIdentity_comp_representative
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) :
    rightFibrationBaseSliceIdentity p x ≫ rightFibrationSliceRepresentative p hp x =
      rightFibrationPointInclusion p x := by
  rw [rightFibrationSliceRepresentative, ← Category.assoc,
    (exists_rightFibrationSlicePostcomp_section p hp x).choose_spec.2]
  apply Over.OverMorphism.ext
  exact pointOvercategoryIdentity_comp_projection x

set_option backward.isDefEq.respectTransparency false in
/-- The class of the actual slice map gives the comparison of the two strict
Kan fibers. -/
theorem rightFibrationSliceComparison_eq_classOf [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    rightFibrationSliceComparison p hp x d =
      KanHomotopyCategory.classOf (X := rightFibrationBaseSliceToKan p x d)
        (Y := rightFibrationFiberToKan p hp d)
        (vertexFiberMap _ _ (rightFibrationSliceRepresentative p hp x).left
          (Over.w (rightFibrationSliceRepresentative p hp x)) (SSet.const d)) := by
  let s := (exists_rightFibrationSlicePostcomp_section p hp x).choose
  let f := rightFibrationSlicePostcomp p x
  let q := pointSliceProjection p x
  let v : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let a := KanHomotopyCategory.classOf (X := rightFibrationBaseSliceToKan p x d)
    (Y := rightFibrationSliceToKan p hp x d) (vertexFiberMap _ _ s.left s.w v)
  let b := KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationBaseSliceToKan p x d) (rightFibrationSlicePostcompFiberMap p x d)
  let r := KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationFiberToKan p hp d) (rightFibrationSliceFiberMap p x d)
  let : IsIso b := isIso_rightFibrationSlicePostcompFiberClass p hp x d
  have hf : s.left ≫ f.left = 𝟙 _ := congrArg Over.Hom.left
    (exists_rightFibrationSlicePostcomp_section p hp x).choose_spec.1
  have hab : a ≫ b = 𝟙 _ := by
    change a ≫ KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
      (Y := rightFibrationBaseSliceToKan p x d) (vertexFiberMap _ _ f.left f.w v) = _
    dsimp only [a]
    rw [← KanHomotopyCategory.classOf_comp, vertexFiberMap_comp]
    simp [hf]
    exact KanHomotopyCategory.classOf_id (rightFibrationBaseSliceToKan p x d)
  have ha : a = inv b := by
    rw [← cancel_mono b, hab, IsIso.inv_hom_id]
  change inv b ≫ r = _
  rw [← ha]
  change a ≫ KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationFiberToKan p hp d) (vertexFiberMap _ _ q.left q.w v) = _
  dsimp only [a]
  rw [← KanHomotopyCategory.classOf_comp, vertexFiberMap_comp]
  rfl

/-- The slice representative is a pointwise equivalence exactly when the
chosen vertex is final. This uses the strict fibers of its actual source
and target over the original base. -/
theorem isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative
    [X.Quasicategory] [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) :
    IsFinal X x ↔ RightFibrationPointwiseEquivalence (rightFibrationSliceRepresentative p hp x) := by
  rw [isFinal_iff_isIso_rightFibrationSliceComparison p hp x]
  let f := rightFibrationSliceRepresentative p hp x
  have hf (d : C _⦋0⦌) :
      IsIso (rightFibrationSliceComparison p hp x d) ↔
        HasSimplicialHomotopyInverse (vertexFiberMap _ _ f.left f.w (SSet.const d)) := by
    rw [rightFibrationSliceComparison_eq_classOf]
    exact KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := rightFibrationBaseSliceToKan p x d) (Y := rightFibrationFiberToKan p hp d) _
  constructor
  · intro h v
    obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero]
    exact (hf d).1 (h d)
  · intro h d
    exact (hf d).2 (h (SSet.const d))

/-- A strongly final vertex is contravariantly equivalent to the total space
of the original right fibration over its base. -/
theorem contravariantHEquivalences_rightFibrationPointInclusion_of_isFinal
    (p : X ⟶ C) (x : X _⦋0⦌) (hx : IsFinal X x) :
    contravariantHEquivalences C (rightFibrationPointInclusion p x) :=
  contravariantHEquivalences_of_isRightAnodyne _
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hx.rightAnodyneExtensions_point)

section OppositeCone

set_option backward.isDefEq.respectTransparency false

open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories.Straightening

private def rightJoinOpIso (A : SSet.{u}) :
    (LeanFormalizations.Quasicategories.simplicialJoin A (Δ[0] : SSet.{u})).op ≅
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) A.op :=
  simplicialJoinOpIso A Δ[0] ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.opIso ⦋0⦌).prod (Iso.refl A.op))

private theorem rightJoinOpIso_inl (A : SSet.{u}) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl A (Δ[0] : SSet.{u})) ≫ (rightJoinOpIso A).hom =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) A.op := by
  rw [rightJoinOpIso, Iso.trans_hom, ← Category.assoc, simplicialJoinOpIso_inl]
  simp only [Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

private theorem rightJoinOpIso_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (rightJoinOpIso B).hom =
      (rightJoinOpIso A).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.opFunctor.map f) := by
  rw [rightJoinOpIso, rightJoinOpIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    simplicialJoinOpIso_naturality, Category.assoc]
  simp only [Category.assoc, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, SSet.opFunctor.map_id,
    ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]

private theorem isPushout_rightConeOp (p : X ⟶ C) :
    IsPushout (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) X.op) (SSet.opFunctor.map p)
      ((rightJoinOpIso X).inv ≫ SSet.opFunctor.map (cone p))
      (SSet.opFunctor.map (base p)) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let h := (IsPushout.of_hasPushout (LeanFormalizations.Quasicategories.simplicialJoinInl X (Δ[0] : SSet.{u})) p).map SSet.opFunctor
  refine h.of_iso (Iso.refl _) (rightJoinOpIso X) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.id_comp] using rightJoinOpIso_inl X
  · simp
  · simp
  · simp

private def rightConeOpIso (p : X ⟶ C) :
    (relativeRightCone p).op ≅ simplicialRelativeLeftCone (SSet.opFunctor.map p) :=
  (isPushout_rightConeOp p).isoPushout

private theorem rightConeOpIso_cone (p : X ⟶ C) :
    SSet.opFunctor.map (cone p) ≫ (rightConeOpIso p).hom =
      (rightJoinOpIso X).hom ≫ simplicialRelativeLeftConeLeg (SSet.opFunctor.map p) := by
  have h := (isPushout_rightConeOp p).inl_isoPushout_hom
  change ((rightJoinOpIso X).inv ≫ SSet.opFunctor.map (cone p)) ≫ (rightConeOpIso p).hom =
      simplicialRelativeLeftConeLeg (SSet.opFunctor.map p) at h
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]

private theorem rightConeOpIso_naturality {Y : SSet.{u}} {p : X ⟶ C} {q : Y ⟶ C}
    (f : X ⟶ Y) (hf : f ≫ q = p) :
    SSet.opFunctor.map (relativeRightConeMap f hf) ≫ (rightConeOpIso q).hom =
      (rightConeOpIso p).hom ≫ simplicialRelativeLeftConeMap (SSet.opFunctor.map f)
        (by rw [← Functor.map_comp, hf]) := by
  let po := isPushout_rightConeOp p
  refine po.hom_ext ?_ ?_
  · rw [Category.assoc, ← Functor.map_comp_assoc, cone_map, Functor.map_comp, Category.assoc,
      rightConeOpIso_cone, ← Category.assoc (SSet.opFunctor.map _), rightJoinOpIso_naturality,
      Category.assoc (rightJoinOpIso X).hom, Iso.inv_hom_id_assoc]
    have hs := po.inl_isoPushout_hom
    change ((rightJoinOpIso X).inv ≫ SSet.opFunctor.map (cone p)) ≫ (rightConeOpIso p).hom =
      simplicialRelativeLeftConeLeg (SSet.opFunctor.map p) at hs
    rw [← Category.assoc, hs, simplicialRelativeLeftConeLeg_map]
    rfl
  · have hs := po.inr_isoPushout_hom
    change SSet.opFunctor.map (base p) ≫ (rightConeOpIso p).hom =
      simplicialRelativeLeftConeBase (SSet.opFunctor.map p) at hs
    rw [← Functor.map_comp_assoc, base_map, ← Category.assoc, hs, simplicialRelativeLeftConeBase_map]
    exact (isPushout_rightConeOp q).inr_isoPushout_hom

private theorem rightCone_isCategoricalEquivalence_of_contravariant {P Q : Over C}
    (f : P ⟶ Q) (hf : contravariantHEquivalences C f) :
    SimplicialMap.IsCategoricalEquivalence (relativeRightConeMap f.left f.w) := by
  have h := (covariantHEquivalences_iff ((overOpFunctor C).map f)).1
    ((contravariantHEquivalences_iff f).1 hf)
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (SSet.categoricalEquivalences_op_iff _).1
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (SimplicialMap.IsCategoricalEquivalence.of_isIso (rightConeOpIso Q.hom).hom).of_postcomp
  rw [rightConeOpIso_naturality]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp h

end OppositeCone

section CoherentClassification

open CategoryTheory.EnrichedCategory
open LeanFormalizations.Quasicategories.Straightening
open LeanFormalizations.Quasicategories.RightMappingComparison
  (enrichedFunctorCategory homMap homMap_comp realizedHomMap vertex vertex_map)
open scoped CategoryTheory.Prod

attribute [local instance] enrichedFunctorCategory
local notation "R" => coherentRealization
local notation "vtx" => coherentRealizationObjectsIso
local notation "J" => toKanHomotopyCategory
local notation "B" => coherentRealization.obj C
local notation "I" => 𝟙 (coherentRealization.obj C)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentRelativeConeIdentityIso_naturality {P Q : Over C} (f : P ⟶ Q) :
    coherentRelativeConeMap f.left f.w I ≫ (coherentRelativeConeIdentityIso Q.hom).hom =
      (coherentRelativeConeIdentityIso P.hom).hom ≫ coherentRealization.map (relativeRightConeMap f.left f.w) := by
  apply pushout.hom_ext
  · rw [← Category.assoc, coherentRelativeConeMap_coneLeg, Category.assoc,
      coherentRelativeConeIdentityIso_joinLeg, ← coherentRealization.map_comp, ← Category.assoc,
      coherentRelativeConeIdentityIso_joinLeg, ← coherentRealization.map_comp]
    exact congrArg coherentRealization.map (cone_map f.left f.w).symm
  · change coherentRelativeConeBase P.hom I ≫ _ = _
    rw [← Category.assoc, coherentRelativeConeMap_base, coherentRelativeConeIdentityIso_base,
      ← Category.assoc, coherentRelativeConeIdentityIso_base, ← coherentRealization.map_comp]
    change coherentRealization.map (base Q.hom) =
      coherentRealization.map (base P.hom ≫ relativeRightConeMap f.left f.w)
    rw [base_map]

private abbrev straighteningComponent {P Q : Over C} (f : P ⟶ Q) (s : C _⦋0⦌) :
    (coherentStraighteningFunctor I |>.obj P).presheaf.value (vertex R vtx s) ⟶
      (coherentStraighteningFunctor I |>.obj Q).presheaf.value (vertex R vtx s) :=
  SimplicialPresheafDiagram.component ((coherentStraighteningFunctor I).map f) (vertex R vtx s)

private abbrev toRealizedConeHom (p : X ⟶ C) (s : C _⦋0⦌) :=
  homMap (coherentRelativeConeIdentityIso p).hom
    (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p)

private instance (p : X ⟶ C) (s : C _⦋0⦌) : IsIso (toRealizedConeHom p s) :=
  CoherentWeight.isIso_homMap_iso (coherentRelativeConeIdentityIso p) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem straighteningComponent_comp_toRealizedConeHom {P Q : Over C}
    (f : P ⟶ Q) (s : C _⦋0⦌) :
    straighteningComponent f s ≫ toRealizedConeHom Q.hom s =
      toRealizedConeHom P.hom s ≫ straighteningValueMap R vtx s f.left f.w := by
  unfold straighteningComponent
  rw [coherentStraighteningFunctor_map_component]
  unfold toRealizedConeHom straighteningValueMap realizedHomMap
  let h := coherentRelativeConeIdentityIso_naturality f
  let hx := (congrArg (fun k : coherentRealization.obj C ⟶ coherentRelativeCone Q.hom I ↦ k.obj (vertex R vtx s))
    (coherentRelativeConeMap_base f.left f.w I))
  let hy := coherentRelativeConeMap_apex I f.left f.w
  let ux := coherentRelativeConeIdentityIso_label P.hom s
  let uy := coherentRelativeConeIdentityIso_apex P.hom
  let vx := coherentRelativeConeIdentityIso_label Q.hom s
  let vy := coherentRelativeConeIdentityIso_apex Q.hom
  let w := relativeRightConeMap f.left f.w
  let wx := (vertex_map R vtx w _).trans (congrArg (vertex R vtx) (map_atBase s f.left f.w))
  let wy := (vertex_map R vtx w _).trans (congrArg (vertex R vtx) (map_apex f.left f.w))
  exact (homMap_comp h hx hy vx vy ((congrArg (coherentRealization.map w).obj ux).trans wx)
    ((congrArg (coherentRealization.map w).obj uy).trans wy)).trans
    (homMap_comp rfl ux uy wx wy _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_straighteningComponent_of_contravariant {P Q : Over C}
    (f : P ⟶ Q) (hf : contravariantHEquivalences C f) (s : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (straighteningComponent f s)) := by
  have hv := (SimplicialMap.isGeometricEquivalence_iff _).1
    (rightCone_isCategoricalEquivalence_of_contravariant f hf)
  have hg : IsIso (toKanHomotopyCategory.map (straighteningValueMap R vtx s f.left f.w)) := by
    have hh := (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).1 hv.1
      (vertex R vtx (atBase P.hom s)) (vertex R vtx (apex P.hom))
    unfold straighteningValueMap realizedHomMap homMap
    rw [Functor.map_comp]
    exact IsIso.comp_isIso
  have hs := congrArg toKanHomotopyCategory.map (straighteningComponent_comp_toRealizedConeHom f s)
  simp only [Functor.map_comp] at hs
  have ht : IsIso (toKanHomotopyCategory.map (straighteningComponent f s) ≫ toKanHomotopyCategory.map (toRealizedConeHom Q.hom s)) :=
    hs.symm ▸ IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (toRealizedConeHom Q.hom s))

set_option backward.isDefEq.respectTransparency false in
private theorem coherentFirstFiberComparison_toRealized (p : X ⟶ C) (s : C _⦋0⦌) :
    coherentFirstFiberComparison p I s ≫ toRealizedConeHom p s =
      fiberToStraightening R vtx p s := by
  rw [coherentFirstFiberComparison_identity, HigherToposTheory.rightMappingComparison_eq_shared,
    ← Functor.map_comp_assoc]
  unfold fiberToStraightening
  congr 2
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [rightMappingSpaceIso_probe, simplicialRelativeRightConeFiberLift_join]
  exact (fiberLift_join p s).symm

set_option backward.isDefEq.respectTransparency false in
private theorem fiberToStraightening_naturality {P Q : Over C} (f : P ⟶ Q) (s : C _⦋0⦌) :
    (LeanFormalizations.Quasicategories.rightMappingRealization R vtx).map
      (vertexFiberMap P.hom Q.hom f.left f.w (SSet.const s)) ≫ fiberToStraightening R vtx Q.hom s =
      fiberToStraightening R vtx P.hom s ≫ straighteningValueMap R vtx s f.left f.w := by
  have w : f.left ≫ Q.hom = P.hom ≫ 𝟙 C := f.w.trans (Category.comp_id _).symm
  have hmap : relativeFirstFiberBaseChange P.hom Q.hom f.left (𝟙 C) w s =
      vertexFiberMap P.hom Q.hom f.left f.w (SSet.const s) := by
    apply pullback.hom_ext
    · simp only [relativeFirstFiberBaseChange, Category.assoc, pullback.congrHom_hom,
        Category.comp_id, simplicialRelativeRightConeFiberMap, vertexFiberMap,
        pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hcone : relativeFirstFiberConeMap P.hom Q.hom f.left (𝟙 C) w =
      relativeRightConeMap f.left f.w := by
    rw [relativeFirstFiberConeMap_eq]
    apply pushout.hom_ext
    · change simplicialRelativeJoinLeg P.hom ≫ simplicialRelativeRightConeMap P.hom Q.hom f.left (𝟙 C) w =
        cone P.hom ≫ relativeRightConeMap f.left f.w
      rw [cone_map]
      exact pushout.inl_desc _ _ _
    · change pushout.inr _ P.hom ≫ simplicialRelativeRightConeMap P.hom Q.hom f.left (𝟙 C) w =
        base P.hom ≫ relativeRightConeMap f.left f.w
      rw [base_map, simplicialRelativeRightConeMap_base, Category.id_comp]
      rfl
  have h := coherentRelativeFirstFiber_naturality P.hom Q.hom f.left (𝟙 C) w s
  rw [hmap] at h
  refine h.trans ?_
  apply congrArg (fiberToStraightening R vtx P.hom s ≫ ·)
  let g := relativeRightConeMap f.left f.w
  exact homMap_congr_functor (congrArg coherentRealization.map hcone) _ _
    ((vertex_map R vtx g _).trans (congrArg (vertex R vtx) (map_atBase s f.left f.w)))
    ((vertex_map R vtx g _).trans (congrArg (vertex R vtx) (map_apex f.left f.w)))

private theorem isIso_firstFiber_slice [C.Quasicategory] (p : X ⟶ C) (x : X _⦋0⦌)
    (s : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (fiberToStraightening R vtx (rightFibrationBaseSlice p x).hom s)) := by
  apply isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
  change simplicialGeometricWeakEquivalences (fiberToStraightening R vtx
    (leftJoinExtensionsProjection ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)) s)
  rw [SSet.const_comp]
  exact simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection s _

private theorem coherentFirstFiberMap_eq_vertexFiberMap {P Q : Over C} (f : P ⟶ Q)
    (s : C _⦋0⦌) :
    vertexFiberMap P.hom Q.hom f.left f.w (SSet.const s) = coherentFirstFiberMap s f := by
  apply pullback.hom_ext
  · rw [vertexFiberMap, pullback.lift_fst, firstFiberMap_fst]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem mono_firstFiber_of_classification
    (p : X ⟶ C)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    [∀ b, (F.presheaf.value b).KanComplex]
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F)
    (hm : RightFibrationPointwiseEquivalence m) (s : C _⦋0⦌) :
    Mono (toKanHomotopyCategory.map (fiberToStraightening R vtx p s)) := by
  let j := (coherentUnstraighteningFunctorFiberIso I F s).hom
  let α := ((coherentStraighteningAdjunction I).homEquiv (Over.mk p) F).symm m
  let c := SimplicialPresheafDiagram.component α (coherentUnstraighteningLabel I s)
  have hClass : IsIso (toKanHomotopyCategory.map (coherentFirstFiberMap s m)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (coherentFirstFiberMap_eq_vertexFiberMap m s ▸ hm (SSet.const s)))
  have hMate : IsIso (toKanHomotopyCategory.map
      ((coherentRightMappingAdjunction.homEquiv _ _).symm (coherentFirstFiberMap s m ≫ j))) := by
    apply (coherentRightMappingAdjunction_isIso_kanClass_iff _).2
    rw [Functor.map_comp]
    infer_instance
  have h : IsIso (toKanHomotopyCategory.map (coherentFirstFiberComparison p I s) ≫
      toKanHomotopyCategory.map c) := by
    rw [← Functor.map_comp, ← coherentFirstFiberComparison_mate]
    exact hMate
  have hMono : Mono (toKanHomotopyCategory.map (coherentFirstFiberComparison p I s)) :=
    mono_of_mono _ (toKanHomotopyCategory.map c)
  rw [← coherentFirstFiberComparison_toRealized, Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The converse to the point-inclusion criterion, for an actual classifying
Kan diagram and a pointwise equivalence to its coherent unstraightening. -/
theorem isFinal_of_contravariantHEquivalences_rightFibrationPointInclusion
    [X.Quasicategory] [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    [∀ b, (F.presheaf.value b).KanComplex]
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F)
    (hm : RightFibrationPointwiseEquivalence m)
    (h : contravariantHEquivalences C (rightFibrationPointInclusion p x)) :
    IsFinal X x := by
  let f := rightFibrationSliceRepresentative p hp x
  let i := rightFibrationBaseSliceIdentity p x
  have hi : contravariantHEquivalences C i :=
    contravariantHEquivalences_of_isRightAnodyne _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightFibrationBaseSliceIdentity_rightAnodyne p x))
  have hf : contravariantHEquivalences C f := by
    rw [contravariantHEquivalences_iff, covariantHEquivalences_iff] at hi h ⊢
    have hh := rightFibrationBaseSliceIdentity_comp_representative p hp x
    change SimplicialMap.IsCategoricalEquivalence
      ((simplicialRelativeLeftConeFunctor C.op).map ((overOpFunctor C).map f))
    apply hi.of_precomp
    change SimplicialMap.IsCategoricalEquivalence
      (((simplicialRelativeLeftConeFunctor C.op).map ((overOpFunctor C).map i)) ≫
        ((simplicialRelativeLeftConeFunctor C.op).map ((overOpFunctor C).map f)))
    rw [← Functor.map_comp, ← Functor.map_comp, hh]
    exact h
  apply (isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative p hp x).2
  intro v
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
  rw [SSet.yonedaEquiv_symm_zero]
  let g := vertexFiberMap _ _ f.left f.w (SSet.const s)
  let A := LeanFormalizations.Quasicategories.rightMappingRealization R vtx
  let l := toKanHomotopyCategory.map (fiberToStraightening R vtx (rightFibrationBaseSlice p x).hom s)
  let r := toKanHomotopyCategory.map (fiberToStraightening R vtx p s)
  let t := toKanHomotopyCategory.map (straighteningValueMap R vtx s f.left f.w)
  have ht : IsIso t := by
    have := isIso_straighteningComponent_of_contravariant f hf s
    have he := congrArg toKanHomotopyCategory.map (straighteningComponent_comp_toRealizedConeHom f s)
    simp only [Functor.map_comp] at he
    have hc : IsIso (toKanHomotopyCategory.map (toRealizedConeHom (rightFibrationBaseSlice p x).hom s) ≫ t) :=
      he ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (toRealizedConeHom (rightFibrationBaseSlice p x).hom s)) t
  have hl : IsIso l := isIso_firstFiber_slice p x s
  have hn : toKanHomotopyCategory.map (A.map g) ≫ r = l ≫ t := by
    dsimp only [r, l, t]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map (fiberToStraightening_naturality f s)
  have hc : IsIso (toKanHomotopyCategory.map (A.map g) ≫ r) := hn.symm ▸ IsIso.comp_isIso
  have hr : Mono r := mono_firstFiber_of_classification p F m hm s
  have hr' : IsSplitEpi r :=
    ⟨⟨inv (toKanHomotopyCategory.map (A.map g) ≫ r) ≫ toKanHomotopyCategory.map (A.map g),
      by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  have hrIso := isIso_of_mono_of_isSplitEpi r
  have hg : IsIso (toKanHomotopyCategory.map (A.map g)) :=
    IsIso.of_isIso_comp_right _ r
  have hProj := fun K ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (coherentRightMappingProjection_geometricWeakEquivalence K)
  have hNat := congrArg toKanHomotopyCategory.map (coherentRightMappingProjection.naturality g)
  simp only [Functor.map_comp] at hNat
  have hl' := hProj ((rightFibrationBaseSliceToKan p x s).obj)
  have hr'' := hProj ((rightFibrationFiberToKan p hp s).obj)
  have hg' : IsIso (toKanHomotopyCategory.map g) := by
    have hComp : IsIso (toKanHomotopyCategory.map
        (coherentRightMappingProjection.app ((rightFibrationBaseSliceToKan p x s).obj)) ≫
      toKanHomotopyCategory.map g) := hNat ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map
      (coherentRightMappingProjection.app ((rightFibrationBaseSliceToKan p x s).obj))) _
  let : (pullback (rightFibrationBaseSlice p x).hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
    (rightFibrationBaseSliceToKan p x s).isKan
  let : (pullback (Over.mk p).hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
    (rightFibrationFiberToKan p hp s).isKan
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan g).1 hg'

/-- The adjoint transformation associated to the chosen point of a classified
right fibration. Its domain is the straightening of the actual point map. -/
abbrev rightFibrationPointAdjoint (p : X ⟶ C) (x : X _⦋0⦌)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F) :=
  ((coherentStraighteningAdjunction I).homEquiv _ F).symm
    (rightFibrationPointInclusion p x ≫ m)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_component_iff_fiber_of_isIso_firstFiber
    (p : X ⟶ C) (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    [∀ b, (F.presheaf.value b).KanComplex]
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F) (s : C _⦋0⦌)
    (h : IsIso (toKanHomotopyCategory.map (fiberToStraightening R vtx p s))) :
    IsIso (toKanHomotopyCategory.map (SimplicialPresheafDiagram.component
        (((coherentStraighteningAdjunction I).homEquiv (Over.mk p) F).symm m) (vertex R vtx s))) ↔
      IsIso (toKanHomotopyCategory.map (coherentFirstFiberMap s m)) := by
  have hs := congrArg toKanHomotopyCategory.map (coherentFirstFiberComparison_toRealized p s)
  rw [Functor.map_comp] at hs
  have ht : IsIso (toKanHomotopyCategory.map (coherentFirstFiberComparison p I s) ≫
    toKanHomotopyCategory.map (toRealizedConeHom p s)) := hs.symm ▸ h
  have : IsIso (toKanHomotopyCategory.map (coherentFirstFiberComparison p I s)) :=
    IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (toRealizedConeHom p s))
  let c := SimplicialPresheafDiagram.component
    (((coherentStraighteningAdjunction I).homEquiv (Over.mk p) F).symm m) (coherentUnstraighteningLabel I s)
  change IsIso (toKanHomotopyCategory.map c) ↔ _
  have hMate := coherentFirstFiberComparison_mate (p := p) (φ := I) (s := s) F m
  change _ = coherentFirstFiberComparison p I s ≫ c at hMate
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (coherentFirstFiberComparison p I s)),
    ← Functor.map_comp, ← hMate, coherentRightMappingAdjunction_isIso_kanClass_iff,
    Functor.map_comp, isIso_comp_right_iff]

/-- The point transformation becomes an equivalence objectwise in the Kan
homotopy category exactly when the chosen vertex is final. -/
theorem isFinal_iff_isIso_rightFibrationPointAdjoint [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    [∀ b, (F.presheaf.value b).KanComplex]
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F)
    (hm : RightFibrationPointwiseEquivalence m) :
    IsFinal X x ↔ ∀ s : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (SimplicialPresheafDiagram.component (rightFibrationPointAdjoint p x F m) (vertex R vtx s))) := by
  let i := rightFibrationBaseSliceIdentity p x
  let e := rightFibrationSliceRepresentative p hp x
  have hi : contravariantHEquivalences C i := contravariantHEquivalences_of_isRightAnodyne _
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightFibrationBaseSliceIdentity_rightAnodyne p x))
  rw [isFinal_iff_isIso_rightFibrationSliceComparison p hp x]
  refine forall_congr' fun s ↦ ?_
  have he : rightFibrationPointInclusion p x ≫ m = i ≫ e ≫ m := by
    rw [← Category.assoc, rightFibrationBaseSliceIdentity_comp_representative]
  have hi' := isIso_straighteningComponent_of_contravariant i hi s
  change IsIso (rightFibrationSliceComparison p hp x s) ↔
    IsIso (toKanHomotopyCategory.map (SimplicialPresheafDiagram.component
      (((coherentStraighteningAdjunction I).homEquiv _ F).symm (rightFibrationPointInclusion p x ≫ m))
      (vertex R vtx s)))
  rw [he, Adjunction.homEquiv_naturality_left_symm, SimplicialPresheafDiagram.component_comp,
    Functor.map_comp, isIso_comp_left_iff]
  have hComp := isIso_component_iff_fiber_of_isIso_firstFiber
    (rightFibrationBaseSlice p x).hom F (e ≫ m) s (isIso_firstFiber_slice p x s)
  refine Iff.trans ?_ hComp.symm
  rw [← coherentFirstFiberMap_eq_vertexFiberMap]
  have hw : vertexFiberMap _ _ (e ≫ m).left (e ≫ m).w (SSet.const s) =
      vertexFiberMap _ _ e.left e.w (SSet.const s) ≫ vertexFiberMap _ _ m.left m.w (SSet.const s) :=
    (vertexFiberMap_comp _ _ _ _ _ e.w m.w _).symm
  change IsIso (rightFibrationSliceComparison p hp x s) ↔
    IsIso (toKanHomotopyCategory.map (vertexFiberMap _ _ (e ≫ m).left (e ≫ m).w (SSet.const s)))
  rw [hw, Functor.map_comp]
  have : IsIso (toKanHomotopyCategory.map (vertexFiberMap _ _ m.left m.w (SSet.const s))) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (hm (SSet.const s)))
  rw [isIso_comp_right_iff, rightFibrationSliceComparison_eq_classOf]
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := rightFibrationBaseSliceToKan p x s) (Y := rightFibrationFiberToKan p hp s) _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm

section EnrichedAction

open MonoidalCategory
open scoped MonoidalCategory
local notation "J" => toKanHomotopyCategory

private abbrev representedPointDiagram (c : C _⦋0⦌) :
    SimplicialPresheafDiagram (coherentRealization.obj C) :=
  ⟨enrichedHomPresheaf I (vertex R vtx c)⟩

private def coherentPointCollapse (c : C _⦋0⦌) :
    coherentRelativeCone (pointMap c) I ⟶ coherentRealization.obj C :=
  (coherentRelativeConeIdentityIso (pointMap c)).hom ≫ coherentRealization.map (pointConeCollapse c)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentPointCollapse_base (c : C _⦋0⦌) :
    coherentRelativeConeBase (pointMap c) I ≫ coherentPointCollapse c = I := by
  rw [coherentPointCollapse, ← Category.assoc, coherentRelativeConeIdentityIso_base,
    ← coherentRealization.map_comp]
  change coherentRealization.map (base (pointMap c) ≫ pointConeCollapse c) = _
  rw [base_pointConeCollapse, coherentRealization.map_id]

private theorem coherentPointCollapse_apex (c : C _⦋0⦌) :
    (coherentPointCollapse c).obj (coherentRelativeConeApex (pointMap c) I) = vertex R vtx c := by
  change (coherentRealization.map (pointConeCollapse c)).obj
    ((coherentRelativeConeIdentityIso (pointMap c)).hom.obj (coherentRelativeConeApex (pointMap c) I)) = _
  rw [coherentRelativeConeIdentityIso_apex]
  exact (vertex_map R vtx (pointConeCollapse c) (apex (pointMap c))).trans
    (congrArg (vertex R vtx) (pointConeCollapse_apex c))

private def pointStraighteningComparison (c : C _⦋0⦌) :
    (coherentStraighteningFunctor I).obj (Over.mk (pointMap c)) ⟶ representedPointDiagram c :=
  SimplicialPresheaf.Transformation.ofAction
    (fun b ↦ homMap (coherentPointCollapse c)
      (congrArg (fun g : coherentRealization.obj C ⟶ coherentRealization.obj C ↦ g.obj b)
        (coherentPointCollapse_base c)) (coherentPointCollapse_apex c))
    (fun x y ↦ by
      have h := homPresheafComparison_action I (coherentRelativeConeBase (pointMap c) I) I
        (coherentPointCollapse c) (by rw [coherentPointCollapse_base, Category.id_comp])
        (coherentRelativeConeApex (pointMap c) I) (vertex R vtx c) (coherentPointCollapse_apex c) x y
      exact h)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_pointStraighteningComparison (s c : C _⦋0⦌) :
    IsIso (SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx s)) := by
  unfold pointStraighteningComparison SimplicialPresheafDiagram.component
  rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
  have h :
      toRealizedConeHom (pointMap c) s ≫ pointToRealizedHom R vtx s c =
        homMap (coherentPointCollapse c)
          (congrArg (fun g : coherentRealization.obj C ⟶ coherentRealization.obj C ↦ g.obj (vertex R vtx s))
            (coherentPointCollapse_base c))
          (coherentPointCollapse_apex c) :=
    homMap_comp rfl
      (coherentRelativeConeIdentityIso_label (pointMap c) s)
      (coherentRelativeConeIdentityIso_apex (pointMap c))
      ((vertex_map R vtx (pointConeCollapse c) _).trans (congrArg (vertex R vtx) (pointConeCollapse_atBase s c)))
      ((vertex_map R vtx (pointConeCollapse c) _).trans (congrArg (vertex R vtx) (pointConeCollapse_apex c)))
      _ _
  rw [← h]
  have hp (d : ℕ) : PreservesColimit
      (span (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) (pointMap c))
        (R ⋙ CoherentWeight.degree d) := by
    have hDegree : CoherentWeight.degree.{u} d =
        degreewiseCategories.{u} ⋙ (evaluation SimplexCategoryᵒᵖ Cat.{u,u}).obj (op ⦋d⦌) := rfl
    rw [hDegree]
    infer_instance
  have := isIso_pointToRealizedHom R coherentRealizationStdSimplexIso vtx s c hp
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private def pointStraighteningUnit (c : C _⦋0⦌) :
    (𝟙_ SSet.{u}) ⟶ ((coherentStraighteningFunctor I).obj (Over.mk (pointMap c))).presheaf.value
      (vertex R vtx c) :=
  letI : IsIso (SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx c)) :=
    isIso_pointStraighteningComparison c c
  eId SSet.{u} (vertex R vtx c) ≫
    inv (SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx c))

set_option backward.isDefEq.respectTransparency false in
private theorem pointStraighteningUnit_comp (c : C _⦋0⦌) :
    pointStraighteningUnit c ≫
      SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx c) =
    eId SSet.{u} (vertex R vtx c) := by
  let : IsIso (SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx c)) :=
    isIso_pointStraighteningComparison c c
  rw [pointStraighteningUnit, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The simplicial map inducing the H-enriched comparison associated to a
point of the value at the candidate representing object. -/
def rightFibrationEnrichedRepresentingMap (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    (s c : C _⦋0⦌) (η : 𝟙_ SSet.{u} ⟶ F.presheaf.value (vertex R vtx c)) :
    (vertex R vtx s ⟶[SSet.{u}] vertex R vtx c) ⟶ F.presheaf.value (vertex R vtx s) :=
  (ρ_ _).inv ≫ (vertex R vtx s ⟶[SSet.{u}] vertex R vtx c) ◁ η ≫
    F.presheaf.action (vertex R vtx s) (vertex R vtx c)

set_option backward.isDefEq.respectTransparency false in
private theorem pointAdjoint_component_eq_action
    (F : SimplicialPresheafDiagram (coherentRealization.obj C)) (c s : C _⦋0⦌)
    (α : (coherentStraighteningFunctor I).obj (Over.mk (pointMap c)) ⟶ F) :
    SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx s) ≫
        rightFibrationEnrichedRepresentingMap F s c (pointStraighteningUnit c ≫
          SimplicialPresheafDiagram.component α (vertex R vtx c)) =
      SimplicialPresheafDiagram.component α (vertex R vtx s) := by
  let S := ((coherentStraighteningFunctor I).obj (Over.mk (pointMap c))).presheaf
  let b := vertex R vtx s
  let a := vertex R vtx c
  let δ := pointStraighteningUnit c
  let β := pointStraighteningComparison c
  let ψ := (ρ_ (b ⟶[SSet.{u}] a)).inv ≫ (b ⟶[SSet.{u}] a) ◁ δ ≫ S.action b a
  have hα : ψ ≫ SimplicialPresheafDiagram.component α b =
      rightFibrationEnrichedRepresentingMap F s c (δ ≫ SimplicialPresheafDiagram.component α a) := by
    unfold rightFibrationEnrichedRepresentingMap ψ
    rw [Category.assoc, Category.assoc, SimplicialPresheaf.Transformation.action_naturality α,
      ← whiskerLeft_comp_assoc]
  have hβ : ψ ≫ SimplicialPresheafDiagram.component β b = 𝟙 _ := by
    unfold ψ
    rw [Category.assoc, Category.assoc, SimplicialPresheaf.Transformation.action_naturality β,
      ← whiskerLeft_comp_assoc, pointStraighteningUnit_comp]
    change (ρ_ _).inv ≫ (b ⟶[SSet.{u}] a) ◁ eId SSet.{u} a ≫
        (enrichedHomPresheaf I a).action b a = _
    rw [enrichedHomPresheaf_action]
    change (ρ_ _).inv ≫ (b ⟶[SSet.{u}] a) ◁ eId SSet.{u} a ≫
        (𝟙 _) ▷ (a ⟶[SSet.{u}] a) ≫ eComp SSet.{u} b a a = _
    rw [id_whiskerRight, Category.id_comp, e_comp_id]
  let := isIso_pointStraighteningComparison s c
  have hψ : ψ = inv (SimplicialPresheafDiagram.component β b) := by
    rw [← cancel_mono (SimplicialPresheafDiagram.component β b), IsIso.inv_hom_id]
    exact hβ
  rw [← hα, hψ, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

end EnrichedAction

end CoherentClassification

end

end HigherToposTheory
