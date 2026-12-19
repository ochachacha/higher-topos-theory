module

public import HigherToposTheory.Chapter2.ContravariantModelStructure
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
public import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
public import LeanFormalizations.Quasicategories.PointOvercategoryYoneda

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

end

end HigherToposTheory
