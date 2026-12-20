module

public import HigherToposTheory.Chapter5.CompactDiagramClosure
public import HigherToposTheory.Chapter5.CorepresentingProduct
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {I : Type u}

/-- The product cone of diagram categories on a family of summands. Its
components are the original restrictions along the coproduct inclusions. -/
def isLimit_diagramCoproductFan {K : I → SSet.{u}} (C : SSet.{u}) :
    IsLimit (Fan.mk ((ihom (∐ K)).obj C)
      (fun i ↦ (pre (Sigma.ι K i)).app C)) := by
  let F := Discrete.functor K
  let G : I → SSet.{u} := fun i ↦ (ihom (K i)).obj C
  let c : Cocone F := Cofan.mk (∐ K) (Sigma.ι K)
  let e : Discrete.functor G ≅ (Discrete.opposite I).inverse ⋙ F.op ⋙ diagramCategories C :=
    Discrete.natIso (fun _ ↦ Iso.refl _)
  have hc : IsColimit c := coproductIsCoproduct K
  refine IsLimit.ofIsoLimit ((IsLimit.postcomposeInvEquiv e _).2
    (IsLimit.whiskerEquivalence (isLimit_diagramCategories_of_isColimit hc C)
      (Discrete.opposite I).symm)) (Cone.ext (Iso.refl _) ?_)
  intro i
  simp only [Iso.refl_hom]
  change (pre (Sigma.ι K i.as)).app C = (pre (Sigma.ι K i.as)).app C
  rfl

/-- Diagram categories take an actual simplicial coproduct to the product
of the corresponding diagram categories. -/
def diagramCoproductIso {K : I → SSet.{u}} (C : SSet.{u}) :
    (ihom (∐ K)).obj C ≅ ∏ᶜ (fun i ↦ (ihom (K i)).obj C) :=
  (isLimit_diagramCoproductFan C).conePointUniqueUpToIso (productIsProduct _)

@[reassoc]
theorem diagramCoproductIso_hom_π {K : I → SSet.{u}} (C : SSet.{u}) (i : I) :
    (diagramCoproductIso (K := K) C).hom ≫ Pi.π _ i = (pre (Sigma.ι K i)).app C :=
  (productIsProduct _).fac _ (Discrete.mk i)

/-- The product of a family of quasicategories with filtered colimits
admits those colimits on the original product. -/
theorem HasKappaFilteredColimits.of_product {C : I → SSet.{u}} {κ : Cardinal.{v}}
    (hC : ∀ i, HasKappaFilteredColimits (C i) κ) (hκ : κ.IsRegular) :
    HasKappaFilteredColimits (∏ᶜ C) κ where
  quasicategory := quasicategory_pi_of_factors (fun i ↦ (hC i).quasicategory)
  isRegular := hκ
  exists_colimit hK p := by
    let : ∀ i, (C i).Quasicategory := fun i ↦ (hC i).quasicategory
    obtain ⟨c, hc⟩ := exists_isInfinityColimit_pi_of_isKappaFiltered
      (fun i {_} hL d ↦ by
        obtain ⟨q, hq, hCol⟩ := (hC i).exists_colimit hL d
        let a := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
        exact ⟨a, (isInfinityColimit_iff_isColimitDiagram _ _).2 (by
          dsimp [a]
          simpa only [Equiv.apply_symm_apply] using hCol)⟩) hK p
    let d := simplicialUndercategoryVertexEquiv p c
    exact ⟨d.val, d.property, (isInfinityColimit_iff_isColimitDiagram _ _).1 hc⟩

/-- Compactness of diagrams is stable under actual coproducts of
small families of shapes. -/
theorem HasKappaFilteredColimits.diagramCompactnessOn_coproduct
    {C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ)
    {K : I → SSet.{u}} (hI : HasCardinalLT I κ)
    (hK : ∀ i, DiagramCompactnessOn C κ (K i)) :
    DiagramCompactnessOn C κ (∐ K) := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom (∐ K)).obj C).Quasicategory := quasicategory_ihom _ C
  let : ∀ i, ((ihom (K i)).obj C).Quasicategory := fun i ↦ quasicategory_ihom _ C
  let e := diagramCoproductIso (K := K) C
  intro p hp
  apply isKappaCompact_of_equivalence
    (HasKappaFilteredColimits.of_product (fun i ↦ hC.diagramCategory (K i)) hC.isRegular)
    e.hom (categoricalEquivalences.of_isIso _) (diagramPoint p)
  apply isKappaCompact_productOfProjections _ _ hI
  intro i
  rw [Category.assoc, diagramCoproductIso_hom_π, diagramPoint_pre]
  apply hK i
  intro x
  rw [← Category.assoc, SSet.const_comp]
  exact hp ((Sigma.ι K i).app _ x)

end

end HigherToposTheory
