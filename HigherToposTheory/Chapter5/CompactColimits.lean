module

public import HigherToposTheory.Chapter5.CompactLeftFibrationComparison
public import HigherToposTheory.Chapter5.FatDiagramDiagonal
public import HigherToposTheory.Chapter5.CompactDiagramObjects
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import all HigherToposTheory.Chapter5.CorepresentingCylinderFamily

/-!
# Compact objects and small colimits

[HTT Corollary 5.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=419)
(April 9, 2017, printed p. 401). The proof keeps the colimit cone, the two
undercategory restrictions, and its apex. Compactness of the original
diagram gives compactness of its undercategory projection by base change
along the constant-diagram diagonal, as in Corollary 5.3.4.14.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-- The actual constant-diagram functor preserves the original
filtered colimit cones. -/
theorem HasKappaFilteredColimits.isKappaContinuous_functorDiagonal
    {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ) (K : SSet.{u}) :
    IsKappaContinuous (functorDiagonal K C) κ where
  domain := hC
  codomain := (hC.diagramCategory K).quasicategory
  preserves_colimit hL c hc := by
    let : C.Quasicategory := hC.quasicategory
    apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ functorDiagonal K C)
      (fun x ↦ hC.exists_colimit hL _)).2
    intro x
    have he : functorDiagonal K C ≫ evalAtVertex x C = 𝟙 C := by
      rw [comp_evalAtVertex, uncurry_functorDiagonal, CartesianMonoidalCategory.lift_snd]
    have he' : (c ≫ functorDiagonal K C) ≫ evalAtVertex x C = c :=
      (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) he).trans (Category.comp_id c))
    exact (congrArg IsColimitDiagram he').mpr hc

/-- A diagram with compact values at every vertex has compact
undercategory projection. The strict pullback of the diagram point's
corepresenting fibration uses the original constant-diagram diagonal. -/
theorem isKappaCompactLeftFibration_diagramUndercategory {κ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C κ)
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ)
    (p : K ⟶ C) (hp : ∀ x : K _⦋0⦌, IsKappaCompact ((SSet.const x : Δ[0] ⟶ K) ≫ p) κ) :
    IsKappaCompactLeftFibration (Over.mk (simplicialUndercategoryProjection p)) κ := by
  let : C.Quasicategory := hC.quasicategory
  let D := (ihom K).obj C
  let : D.Quasicategory := (hC.diagramCategory K).quasicategory
  let P := diagramPoint p
  let x := SSet.yonedaEquiv P
  have hP : P = SSet.const x :=
    (SSet.yonedaEquiv.symm_apply_apply P).symm.trans (SSet.yonedaEquiv_symm_zero x)
  let E := Over.mk (simplicialUndercategoryProjection P)
  let E' := Over.mk (fixedSourceArrowsTarget x)
  let m : E ⟶ E' := Over.homMk (undercategoryToFixedSource hP)
    (undercategoryToFixedSource_projection hP)
  have hE : IsKappaCompactLeftFibration E κ :=
    (isKappaCompactLeftFibration_point_iff P κ).2 (isKappaCompact_diagramPoint_of_vertexwise hC hK p hp)
  have hE' := (isKappaCompactLeftFibration_iff_of_categoricalEquivalence m hE.isLeftFibration
    ((isLeftFibration_iff_leftFibrations _).2 (leftFibrations_fixedSourceArrowsTarget x))
    (categoricalEquivalences_undercategoryToFixedSource hP) κ).1 hE
  have hPull : IsKappaCompactLeftFibration (diagonalCylinder p) κ :=
    hE'.pullback (hC.isKappaContinuous_functorDiagonal K)
  let e := fatDiagramDiagonalIso p
  let : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget C).map e.hom))
  have hFat := (isKappaCompactLeftFibration_iff_of_categoricalEquivalence e.hom
    (isLeftFibration_fatUndercategoryProjection p) hPull.isLeftFibration
    (categoricalEquivalences.of_isIso _) κ).2 hPull
  let comparison : Over.mk (simplicialUndercategoryProjection p) ⟶ Over.mk (fatUndercategoryProjection p) :=
    Over.homMk (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p)
  exact (isKappaCompactLeftFibration_iff_of_categoricalEquivalence comparison
    (isLeftFibration_simplicialUndercategoryProjection p) hFat.isLeftFibration
    (categoricalEquivalences_fatUndercategoryComparison p) κ).2 hFat

/-- Restricting extensions of the given cone to extensions of its
original diagram, with the same free target. -/
def colimitUndercategoryToDiagram (q : simplicialRightCone K ⟶ C) :
    Over.mk (simplicialUndercategoryProjection q) ⟶
      Over.mk (simplicialUndercategoryProjection (simplicialRightConeDiagram.app K ≫ q)) :=
  Over.homMk (simplicialUndercategoryChange (r := simplicialRightConeDiagram.app K ≫ q)
    q (simplicialRightConeDiagram.app K) (𝟙 C)
    (congrArg (simplicialRightConeDiagram.app K ≫ ·) (Category.comp_id q)))
    ((simplicialUndercategoryChange_projection q (simplicialRightConeDiagram.app K) (𝟙 C) _).trans
      (Category.comp_id _))

/-- Restricting extensions of the given cone to extensions of its
original apex, with the same free target. -/
def colimitUndercategoryToApex (q : simplicialRightCone K ⟶ C) :
    Over.mk (simplicialUndercategoryProjection q) ⟶
      Over.mk (simplicialUndercategoryProjection (simplicialRightConePoint.app K ≫ q)) :=
  Over.homMk (simplicialUndercategoryChange (r := simplicialRightConePoint.app K ≫ q)
    q (simplicialRightConePoint.app K) (𝟙 C)
    (congrArg (simplicialRightConePoint.app K ≫ ·) (Category.comp_id q)))
    ((simplicialUndercategoryChange_projection q (simplicialRightConePoint.app K) (𝟙 C) _).trans
      (Category.comp_id _))

/-- On a colimit cone, restriction of extensions to the original diagram
is a trivial Kan fibration. -/
theorem trivialKanFibrations_colimitUndercategoryToDiagram (q : simplicialRightCone K ⟶ C)
    (hq : IsColimitDiagram q) : trivialKanFibrations (colimitUndercategoryToDiagram q).left := by
  unfold colimitUndercategoryToDiagram
  exact (isColimitDiagram_iff_trivialKanFibrations_coneRestriction q).1 hq

/-- The right-anodyne inclusion of the original apex induces the second
trivial Kan fibration of the undercategory span. -/
theorem trivialKanFibrations_colimitUndercategoryToApex [C.Quasicategory]
    (q : simplicialRightCone K ⟶ C) : trivialKanFibrations (colimitUndercategoryToApex q).left := by
  unfold colimitUndercategoryToApex
  exact trivialKanFibrations_simplicialUndercategoryRestrict
    (simplicialRightConePoint.app K) (isRightAnodyne_simplicialRightConePoint K) q

private theorem categoricalEquivalence_of_trivialKanFibration {A B : SSet.{u}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : categoricalEquivalences f := by
  apply categoricalEquivalence_of_rlp_monomorphisms
  exact trivialKanFibrations_eq_rlp_monomorphisms ▸ hf

/-- **HTT Corollary 5.3.4.15.** The original apex of an existing small
colimit of compact objects is compact. -/
theorem isKappaCompact_colimitConePoint {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ)
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hp : ∀ x : K _⦋0⦌, IsKappaCompact ((SSet.const x : Δ[0] ⟶ K) ≫
      simplicialRightConeDiagram.app K ≫ q) κ) :
    IsKappaCompact (simplicialRightConePoint.app K ≫ q) κ := by
  let : C.Quasicategory := hC.quasicategory
  let p := simplicialRightConeDiagram.app K ≫ q
  let z := simplicialRightConePoint.app K ≫ q
  have hP := isKappaCompactLeftFibration_diagramUndercategory hC hK p hp
  have hQ := (isKappaCompactLeftFibration_iff_of_categoricalEquivalence (colimitUndercategoryToDiagram q)
    (isLeftFibration_simplicialUndercategoryProjection q) hP.isLeftFibration
    (categoricalEquivalence_of_trivialKanFibration (trivialKanFibrations_colimitUndercategoryToDiagram q hq))
    κ).2 hP
  have hZ : IsKappaCompact z κ :=
    (isKappaCompactLeftFibration_point_iff z κ).1
      ((isKappaCompactLeftFibration_iff_of_categoricalEquivalence (colimitUndercategoryToApex q)
        hQ.isLeftFibration (isLeftFibration_simplicialUndercategoryProjection z)
        (categoricalEquivalence_of_trivialKanFibration (trivialKanFibrations_colimitUndercategoryToApex q))
        κ).1 hQ)
  exact @hZ

end

end HigherToposTheory
