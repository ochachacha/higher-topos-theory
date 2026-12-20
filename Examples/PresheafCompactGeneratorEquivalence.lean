module

import HigherToposTheory.Chapter5.PresheafCompactGeneratorEquivalence
import HigherToposTheory.Chapter5.AdjointColimitPreservation

open CategoryTheory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace PresheafCompactGeneratorEquivalenceExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev zero : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev one : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev B := PresheafAmbient.presheaves.{0,2} I
private abbrev C := SSet.uliftFunctor.{0,2}.obj B

private def changePresentation : B ≅ C :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.symm.toIso) (fun _ ↦ rfl)

private abbrev F : B ⟶ C := changePresentation.hom

private instance : C.Quasicategory := (quasicategory_ulift_iff B).2 inferInstance

private theorem hF : PresheafAmbient.PreservesSmallColimits.{0} F :=
  fun q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso F) q).2 hq

private theorem hC : PresheafAmbient.AdmitsSmallColimits.{0} C := by
  intro K hK d
  obtain ⟨q, hq, hc⟩ := PresheafAmbient.admitsSmallColimits_presheaves.{0,2} I
    (d ≫ changePresentation.inv)
  refine ⟨q ≫ F, ?_, hF q hc⟩
  rw [← Category.assoc, hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem distinctYonedaVertices :
    printedYonedaVertex zero ≠ printedYonedaVertex one := by
  intro he
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let j := printedYonedaEmbedding I
  let J := SSet.uliftFunctor.{1,0}.obj I
  let : J.Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  obtain ⟨hj⟩ := (printedYonedaEmbedding_isFullyFaithful I).ordinary
  have he' : (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up one)) =
      (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up zero)) :=
    congrArg HomotopyCategory.mk he.symm
  obtain ⟨g, _⟩ := exists_edge_of_homotopyCategory_hom (hj.preimage (eqToHom he'))
  have hsrc := congrArg (fun v : J _⦋0⦌ ↦ v.down 0) g.src_eq
  have htgt := congrArg (fun v : J _⦋0⦌ ↦ v.down 0) g.tgt_eq
  have hle := stdSimplex.monotone_apply g.edge.down (show (0 : Fin 2) ≤ 1 by decide)
  change (g.edge.down 0 : Fin 2) ≤ g.edge.down 1 at hle
  rw [show g.edge.down 0 = 1 from hsrc, show g.edge.down 1 = 0 from htgt] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

/-- The change of presentation above is nonconstant on the literal Yoneda
images in a larger ambient. The three conditions recover the equivalence. -/
example :
    let f := PresheafAmbient.yoneda.{0,2} I ≫ F
    f.app (op ⦋0⦌) (ULift.up (ULift.up zero)) ≠ f.app (op ⦋0⦌) (ULift.up (ULift.up one)) ∧
      MapGeneratesUnderSmallColimits.{0} f ∧ SSet.categoricalEquivalences F := by
  let h := categoricalEquivalences_presheafFunctor_iff I hC F hF
  have hh := h.1 (SSet.categoricalEquivalences.of_isIso F)
  refine ⟨fun e ↦ distinctYonedaVertices (congrArg (fun x : C _⦋0⦌ ↦ x.down.down) e), hh.2.2, h.2 hh⟩

/-- The original nonconstant Yoneda density diagram over the second walking-arrow
representable and its colimit factor through the actual essential image. -/
example :
    let X : B _⦋0⦌ := ULift.up (printedYonedaVertex one)
    let K := PresheafAmbient.densityIndex I X
    let d := colimitConeDiagram (PresheafAmbient.densityCone I X) ≫ toEssentialImage F
    ∃ q : simplicialRightCone K ⟶ (essentialImageSubcategory F : SSet.{2}),
      simplicialRightConeDiagram.app K ≫ q = d ∧
      q ≫ (essentialImageSubcategory F).ι = PresheafAmbient.densityCone I X ≫ F := by
  dsimp only
  let X : B _⦋0⦌ := ULift.up (printedYonedaVertex one)
  let K := PresheafAmbient.densityIndex I X
  let c := PresheafAmbient.densityCone I X
  let := PresheafAmbient.densityIndex_small I X
  have hff := (SimplicialMap.isGeometricEquivalence_iff F).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F
      (SSet.categoricalEquivalences.of_isIso F))
  apply essentialImage_isStableUnderSmallColimits (PresheafAmbient.admitsSmallColimits_presheaves I) hF hff.1
    (K := K) (colimitConeDiagram c ≫ toEssentialImage F) (c ≫ F)
  · rw [Category.assoc, toEssentialImage_ι]
    exact (Category.assoc (simplicialRightConeDiagram.app K) c F).symm
  · exact hF (K := K) c (PresheafAmbient.isColimitDiagram_densityCone I X)

end
end PresheafCompactGeneratorEquivalenceExamples
