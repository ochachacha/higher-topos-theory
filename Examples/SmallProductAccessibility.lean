module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.SmallProductAccessibility

/-!
The fixed-rank theorem applies to the product of the lifted Ind-categories of
a point and a walking arrow. The colimit example uses the unequal factors
`Δ[0]` and `spaces`, with the empty-set to singleton arrow in the space
coordinate.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev model (i : ULift.{2} Bool) : SSet.{0} :=
  if i.down then Δ[1] else Δ[0]

private theorem model_quasicategory (i : ULift.{2} Bool) : (model i).Quasicategory := by
  cases i with
  | up i =>
    cases i
    · let : (Δ[0] : SSet.{0}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
      exact inferInstanceAs (Δ[0] : SSet.{0}).Quasicategory
    · exact (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{0, 0}
        Cardinal.isRegular_aleph0).quasicategory

private abbrev κ := Cardinal.aleph0.{0}

private abbrev indFactor (i : ULift.{2} Bool) : SSet.{2} :=
  IndAmbient.ambientInd.{0, 0, 2} (model i) κ

example : IsKappaAccessibleQuasicategoryInAmbient.{0, 0, 2} (∏ᶜ indFactor) κ := by
  let : ∀ i, (model i).Quasicategory := model_quasicategory
  let : ∀ i, (indFactor i).Quasicategory := fun _ ↦
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact isKappaAccessibleQuasicategoryInAmbient_pi Cardinal.isRegular_aleph0
    (hasCardinalLT_of_finite _ _ le_rfl)
    (fun i ↦ ⟨model i, model_quasicategory i, 𝟙 _, categoricalEquivalences.id_mem _⟩)

private abbrev I : SSet.{1} := Δ[1]

private abbrev vertex (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def finiteSets : ULift.{1} (Fin 2) ⥤ Type where
  obj v := Fin v.down.val
  map {x y} f :=
    let h : x ≤ y := leOfHom f
    ↾Fin.castLE h
  map_id _ := rfl
  map_comp _ _ := rfl

private def finiteSetsNerve : nerve (ULift.{1} (Fin 2)) ⟶ nerve (Type 0) where
  app _ := ↾fun c ↦ c ⋙ finiteSets
  naturality _ _ _ := rfl

private def varying : I ⟶ spaces.{0} :=
  (stdSimplex.isoNerve.{1} 1).hom ≫ finiteSetsNerve ≫ discreteSpaces

private abbrev C (i : ULift.{1} Bool) : SSet.{1} :=
  if i.down then spaces.{0} else Δ[0]

private def component (i : ULift.{1} Bool) : I ⟶ C i := by
  cases i with
  | up i =>
    cases i
    · exact stdSimplex.isTerminalObj₀.from I
    · exact varying

private theorem varying_nonconstant : varying.app (op ⦋0⦌) (vertex 0) ≠
    varying.app (op ⦋0⦌) (vertex 1) := by
  intro h
  have hv (j : Fin 2) : varying.app (op ⦋0⦌) (vertex j) =
      spaces.ofKan (discreteKan (Fin j.val)) := by
    rw [← discreteSpaces_vertex]
    change discreteSpaces.app (op ⦋0⦌)
      (finiteSetsNerve.app (op ⦋0⦌) ((stdSimplex.isoNerve.{1} 1).hom.app (op ⦋0⦌) (vertex j))) =
      discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (Fin j.val))
    apply congrArg (fun x : (nerve (Type 0)) _⦋0⦌ ↦ discreteSpaces.app (op ⦋0⦌) x)
    apply nerveEquiv.injective
    rfl
  rw [hv, hv] at h
  have hKan := congrArg spaces.vertexEquiv h
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hKan
  have hSizes : Fin 0 = Fin 1 := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hKan
  exact Fin.elim0 (cast hSizes.symm (0 : Fin 1))

example : ∃ c : simplicialRightCone I ⟶ ∏ᶜ C,
    simplicialRightConeDiagram.app I ≫ c = Pi.lift component ∧ IsColimitDiagram c ∧
    (∀ i, IsColimitDiagram (c ≫ Pi.π C i)) ∧
    ((simplicialRightConeDiagram.app I ≫ c) ≫ Pi.π C (ULift.up true)).app
      (op ⦋0⦌) (vertex 0) ≠
    ((simplicialRightConeDiagram.app I ≫ c) ≫ Pi.π C (ULift.up true)).app
      (op ⦋0⦌) (vertex 1) := by
  obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_pi (Pi.lift component) (by
    intro i
    rw [Pi.lift_comp_π]
    cases i with
    | up i =>
      cases i
      · let : (Δ[0] : SSet.{1}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
        refine ⟨SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1}))), stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
        change IsColimitDiagram (SSet.const _ : simplicialRightCone I ⟶ (Δ[0] : SSet.{1}))
        apply isColimitDiagram_const_of_isWeaklyContractible
        exact ((isKappaFiltered_iff_shared _ _).2
          (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{1, 0}
            Cardinal.isRegular_aleph0)).isWeaklyContractible
      · exact exists_colimitDiagram_spaces varying)
  refine ⟨c, hc, hcol, (isColimitDiagram_pi_iff c).1 hcol, ?_⟩
  have hcoord : (simplicialRightConeDiagram.app I ≫ c) ≫ Pi.π C (ULift.up true) = varying :=
    (congrArg (· ≫ Pi.π C (ULift.up true)) hc).trans (Pi.lift_comp_π component _)
  exact hcoord.symm ▸ varying_nonconstant
