module

public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- The actual inclusion into the total space of a left fibration over a
specified cone, with its base restricted to the original diagram. -/
abbrev leftFibrationConeComparison {C K : SSet.{u}} (E : Over C)
    (c : simplicialRightCone K ⟶ C) :=
  (Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app
    ((Over.pullback c).obj E)

/-- The geometric test for compactness of a left fibration. Each
comparison uses the original filtered colimit cone and base inclusion. -/
structure IsKappaCompactLeftFibration {C : SSet.{u}} (E : Over C) (κ : Cardinal.{v}) : Prop where
  isLeftFibration : IsLeftFibration E.hom
  comparison {K : SSet.{u}} (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C)
      (hc : IsColimitDiagram c) : simplicialGeometricWeakEquivalences (leftFibrationConeComparison E c).left

/-- For a point the left-fibration test is exactly compactness of that
point, on the actual undercategory and actual comparisons. -/
theorem isKappaCompactLeftFibration_point_iff {C : SSet.{u}} [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (κ : Cardinal.{v}) :
    IsKappaCompactLeftFibration (Over.mk (simplicialUndercategoryProjection x)) κ ↔
      IsKappaCompact x κ := by
  exact ⟨fun h K ↦ h.comparison, fun h ↦ ⟨isLeftFibration_simplicialUndercategoryProjection x, @h⟩⟩

private theorem categoricalEquivalences_leftFibration_pullback {C T : SSet.{u}}
    [C.Quasicategory] [T.Quasicategory] (c : T ⟶ C) {E E' : Over C} (m : E ⟶ E')
    (hE : IsLeftFibration E.hom) (hE' : IsLeftFibration E'.hom)
    (hm : categoricalEquivalences m.left) :
    categoricalEquivalences ((Over.pullback c).map m).left := by
  have isoFib {A B : SSet.{u}} {p : A ⟶ B} (h : IsLeftFibration p) :
      quasicategoryIsofibrations p := by
    have hl := (isLeftFibration_iff_leftFibrations p).1 h
    exact (quasicategoryIsofibrations_iff p).2
      ⟨⟨leftFibrations_le_innerFibrations _ hl⟩, leftAnodyneExtensions_coherentSource p hl⟩
  let e := (Over.pullback c).map m
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback E.hom c).flip (IsPullback.of_hasPullback E'.hom c).flip
    (isoFib hE) (isoFib hE')
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Over.w m).symm)
    (categoricalEquivalences.id_mem T) (categoricalEquivalences.id_mem C) hm
    ((Over.w e).trans (Category.comp_id _).symm)
    (pullback.lift_fst _ _ _)

private theorem geometric_familyComparison_iff {K : SSet.{u}}
    {X Y : Over (simplicialRightCone K)} (m : X ⟶ Y)
    (hm : simplicialGeometricWeakEquivalences m.left)
    (hm' : simplicialGeometricWeakEquivalences
      ((Over.pullback (simplicialRightConeDiagram.app K)).map m).left) :
    simplicialGeometricWeakEquivalences
        ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app X).left ↔
      simplicialGeometricWeakEquivalences
        ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app Y).left := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let a := simplicialRightConeDiagram.app K
  let rX := ((Over.mapPullbackAdj a).counit.app X).left
  let rY := ((Over.mapPullbackAdj a).counit.app Y).left
  have e : ((Over.pullback a).map m).left ≫ rY = rX ≫ m.left :=
    congrArg Over.Hom.left ((Over.mapPullbackAdj a).counit.naturality m)
  exact (W.postcomp_iff rX m.left hm).symm.trans
    ((Iff.of_eq (congrArg (fun f ↦ W f) e.symm)).trans
      (W.precomp_iff ((Over.pullback a).map m).left rY hm'))

/-- Equivalence of the original left fibrations over the same base
preserves and reflects the compactness test. -/
theorem isKappaCompactLeftFibration_iff_of_categoricalEquivalence {C : SSet.{u}} [C.Quasicategory]
    {E E' : Over C} (m : E ⟶ E') (hE : IsLeftFibration E.hom) (hE' : IsLeftFibration E'.hom)
    (hm : categoricalEquivalences m.left) (κ : Cardinal.{v}) :
    IsKappaCompactLeftFibration E κ ↔ IsKappaCompactLeftFibration E' κ := by
  have test {K : SSet.{u}} (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C) :
      simplicialGeometricWeakEquivalences (leftFibrationConeComparison E c).left ↔
        simplicialGeometricWeakEquivalences (leftFibrationConeComparison E' c).left := by
    let : K.Quasicategory := hK.1
    let : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K Δ[0]
    let m₀ := (Over.pullback c).map m
    have hm₀ : categoricalEquivalences m₀.left := categoricalEquivalences_leftFibration_pullback c m hE hE' hm
    let a : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
    have left {X : Over C} (h : IsLeftFibration X.hom) : IsLeftFibration ((Over.pullback c).obj X).hom :=
      (isLeftFibration_iff_leftFibrations _).2 (leftFibrations.pullback_snd _ _
        ((isLeftFibration_iff_leftFibrations _).1 h))
    have hm₁ : categoricalEquivalences ((Over.pullback a).map m₀).left :=
      categoricalEquivalences_leftFibration_pullback a m₀ (left hE) (left hE') hm₀
    exact geometric_familyComparison_iff m₀
      (simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hm₀)))
      (simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hm₁)))
  exact ⟨fun h ↦ ⟨hE', fun hK c hc ↦ (test hK c).1 (h.comparison hK c hc)⟩,
    fun h ↦ ⟨hE, fun hK c hc ↦ (test hK c).2 (h.comparison hK c hc)⟩⟩

/-- Pullback along the original continuous functor carries compact left
fibrations to compact left fibrations on their actual pullback. -/
theorem IsKappaCompactLeftFibration.pullback {C D : SSet.{u}} {F : C ⟶ D} {E : Over D}
    {κ : Cardinal.{v}} (hE : IsKappaCompactLeftFibration E κ) (hF : IsKappaContinuous F κ) :
    IsKappaCompactLeftFibration ((Over.pullback F).obj E) κ := by
  refine ⟨(isLeftFibration_iff_leftFibrations _).2 (leftFibrations.pullback_snd _ _
    ((isLeftFibration_iff_leftFibrations _).1 hE.isLeftFibration)), ?_⟩
  intro K hK c hc
  let e := (Over.pullbackComp c F).app E
  let a := simplicialRightConeDiagram.app K
  let g := e.hom
  let : IsIso g.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  let : IsIso ((Over.pullback a).map g).left :=
    inferInstanceAs (IsIso ((Over.pullback a ⋙ Over.forget _).map e.hom))
  exact (geometric_familyComparison_iff g
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.of_isIso _)).1
    (hE.comparison hK (c ≫ F) (hF.preserves_colimit hK c hc))

end

end HigherToposTheory
