module

public import HigherToposTheory.Chapter5.CompactDiagramCoproducts
public import HigherToposTheory.Chapter5.CorepresentingTowerComparison
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import all HigherToposTheory.Chapter5.CompactDiagramShapes

public section

open CategoryTheory Limits Opposite MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- On the actual skeletal tower, the comparison over a single filtered cone
follows from the comparisons on that cone's original skeletal restrictions. -/
theorem geometric_corepresentingDiagramSkeleton {C K : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 < κ) (p : K ⟶ C) {L : SSet.{u}}
    (hL : IsKappaFiltered L κ) (c : simplicialRightCone L ⟶ (ihom K).obj C)
    (h : ∀ n : ℕ, simplicialGeometricWeakEquivalences (corepresentingConeComparison
      (diagramPoint p ≫ (pre ((relativeCellComplex K).incl.app n)).app C)
      (c ≫ (pre ((relativeCellComplex K).incl.app n)).app C)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison (diagramPoint p) c).left := by
  let d := (diagramCategories C).mapCone (Cocone.mk K (relativeCellComplex K).incl).op
  let : d.pt.Quasicategory := quasicategory_ihom K C
  have hd : IsLimit d := diagramSkeletonLimit K C
  have hF (n : ℕ) : (((diagramSkeletons K).op ⋙ diagramCategories C).obj (op n)).Quasicategory :=
    quasicategory_ihom _ _
  have hFib (n : ℕ) : InnerFibration
      (((diagramSkeletons K).op ⋙ diagramCategories C).map (homOfLE (Nat.le_add_right n 1)).op) :=
    ((quasicategoryIsofibrations_iff _).1 (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations_diagramSkeletonMap K C _))).1
  exact geometric_corepresentingTower d hd hF hFib (diagramPoint p) c hL hκ h

/-- In the uncountable case, compactness along the original diagram
restrictions to the skeleta implies compactness of the original diagram. -/
theorem HasKappaFilteredColimits.diagramCompactnessOn_skeletonTower {C : SSet.{u}}
    {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ) (hκ : Cardinal.aleph0 < κ)
    (K : SSet.{u}) (hStage : ∀ n, DiagramCompactnessOn C κ ((diagramSkeletons K).obj n)) :
    DiagramCompactnessOn C κ K := by
  let : C.Quasicategory := hC.quasicategory
  intro p hp L hL c hc
  apply geometric_corepresentingDiagramSkeleton hκ p hL c
  intro n
  let i := (relativeCellComplex K).incl.app n
  have hV : ∀ x : ((diagramSkeletons K).obj n) _⦋0⦌,
      IsKappaCompact ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) ≫ i ≫ p) κ := fun x ↦ by
    rw [← Category.assoc, SSet.const_comp]
    exact hp (i.app _ x)
  have hz : IsKappaCompact (diagramPoint (i ≫ p)) κ := hStage n (i ≫ p) hV
  have hi : IsColimitDiagram (c ≫ (pre i).app C) :=
    (hC.isKappaContinuous_diagramRestriction i).preserves_colimit hL c hc
  rw [diagramPoint_pre]
  exact hz hL _ hi

private theorem diagramCompactnessOn_iso {A B C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C κ) (e : A ≅ B)
    (hA : DiagramCompactnessOn C κ A) : DiagramCompactnessOn C κ B := by
  have h : categoricalEquivalences e.hom := categoricalEquivalences.of_isIso e.hom
  exact @HasKappaFilteredColimits.diagramCompactnessOn_of_categoricalEquivalence A B C κ hC e.hom h hA

private theorem diagramCompactnessOn_initial {A C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C κ) (hA : IsInitial A) : DiagramCompactnessOn C κ A := by
  let E : PEmpty.{u + 1} → SSet.{u} := fun i ↦ i.elim
  let E₀ : SSet.{u} := ∐ E
  have hInit : IsInitial E₀ := IsInitial.ofUniqueHom
    (fun Y : SSet.{u} ↦ Sigma.desc (f := E) (fun i ↦ i.elim : ∀ i : PEmpty.{u + 1}, E i ⟶ Y))
    (fun Y m ↦ Sigma.hom_ext (f := E) _ _ (fun i ↦ i.elim))
  let e : E₀ ≅ A := hInit.uniqueUpToIso hA
  have hE : HasCardinalLT PEmpty.{u + 1} κ :=
    hasCardinalLT_of_finite PEmpty.{u + 1} κ hC.isRegular.aleph0_le
  have hp : DiagramCompactnessOn C κ E₀ :=
    @HasKappaFilteredColimits.diagramCompactnessOn_coproduct PEmpty.{u + 1} C κ hC E hE (fun i ↦ i.elim)
  exact diagramCompactnessOn_iso hC e hp

/-- The printed skeletal argument reduces the general proposition to the
walking-arrow case, with the original vertexwise witnesses and diagram. -/
theorem HasKappaFilteredColimits.diagramCompactnessOn_of_arrow {C : SSet.{u}}
    {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ)
    (hArrow : DiagramCompactnessOn C κ (Δ[1] : SSet.{u}))
    (K : SSet.{u}) (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ) :
    DiagramCompactnessOn C κ K := by
  let P := DiagramCompactnessOn C κ
  have hIso {A B : SSet.{u}} (e : A ≅ B) (hA : P A) : P B :=
    diagramCompactnessOn_iso hC e hA
  have hInitial {A : SSet.{u}} (hA : IsInitial A) : P A := diagramCompactnessOn_initial hC hA
  have hSimplex (n : ℕ) : P (Δ[n] : SSet.{u}) := hC.diagramCompactnessOn_simplex hArrow n
  have hSigma {I : Type u} (hI : HasCardinalLT I κ)
      (F : I → SSet.{u}) (hF : ∀ i, P (F i)) : P (∐ F) :=
    hC.diagramCompactnessOn_coproduct hI hF
  have hPushout {A B E D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ E} {i : B ⟶ D} {j : E ⟶ D}
      (sq : IsPushout f g i j) (hg : Mono g) (ha : P A) (hb : P B) (he : P E) : P D :=
    hC.diagramCompactnessOn_pushout sq hg ha hb he
  have hTower (h : Cardinal.aleph0 < κ) (K : SSet.{u})
      (_ : LeanFormalizations.Quasicategories.IsKappaSmall K κ)
      (hStage : ∀ n, P ((diagramSkeletons K).obj n)) : P K :=
    hC.diagramCompactnessOn_skeletonTower h K hStage
  exact diagramShape_induction_of_skeleton hC.isRegular.aleph0_le P hIso hInitial hSimplex
    hSigma hPushout hTower K hK

end

end HigherToposTheory
