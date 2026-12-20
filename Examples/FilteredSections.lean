module

import HigherToposTheory.Chapter5.FilteredSections
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.CofinalComposition
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
An original section evaluator for a product coCartesian fibration over the
middle horn. The family indexed by the walking arrow evaluates to the walking
arrow itself in the strict fiber, after forgetting the base coordinate.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd tensorProductIsBinaryProduct)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace FilteredSectionsExamples

noncomputable section

abbrev I := (Δ[1] : SSet.{u})
abbrev X := (Λ[2, 1] : SSet.{u})
abbrev p : I.{u} ⊗ X.{u} ⟶ X.{u} := snd _ _

/-- The example uses the coCartesian structure of the actual projection. -/
theorem projection_isCocartesianFibration : IsCocartesianFibration p.{u} :=
  (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct I X)
        stdSimplex.isTerminalObj₀)
      (cocartesianFibrations_of_isTerminal _ stdSimplex.isTerminalObj₀))

/-- A family of sections whose fiber coordinate is the parameter itself. -/
def varyingSections : I.{u} ⟶ sectionSpace p (𝟙 X) :=
  (sectionSpaceHomEquiv p (𝟙 X) I).symm ⟨lift (snd X I) (fst X I), by simp [p]⟩

/-- Evaluation on the original strict fiber detects the full nondegenerate
edge at every vertex of the base. -/
theorem evaluate_varyingSections (x : X.{u} _⦋0⦌) :
    varyingSections ≫ strictFiberSectionEvaluation p x ≫ pullback.fst p (SSet.const x) ≫
      fst I X = 𝟙 I := by
  rw [comp_strictFiberSectionEvaluation_fst_assoc]
  change (lift (SSet.const x) (𝟙 I) ≫
    (sectionSpaceHomEquiv p (𝟙 X) I (varyingSections)).val) ≫ fst I X = 𝟙 I
  rw [varyingSections, Equiv.apply_symm_apply, Category.assoc]
  simp

/-- The two original sections at the endpoints have distinct evaluations. -/
theorem evaluate_varyingSections_endpoints_ne (x : X.{u} _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ varyingSections ≫ strictFiberSectionEvaluation p x ≠
      stdSimplex.δ (0 : Fin 2) ≫ varyingSections ≫ strictFiberSectionEvaluation p x := by
  intro h
  have h' := congrArg (fun a ↦ a ≫ pullback.fst p (SSet.const x) ≫ fst I X) h
  simp only [Category.assoc, evaluate_varyingSections, Category.comp_id] at h'
  have hv := congrArg SSet.yonedaEquiv h'
  rw [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
    SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hv
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hv)

private abbrev C := sectionSpace p.{u} (𝟙 X)
private abbrev Q := (ihom X.{u}).obj I

private def sectionIso : C.{u} ≅ Q.{u} where
  hom := curry ((sectionSpaceHomEquiv p (𝟙 X) C (𝟙 C)).val ≫ fst I X)
  inv := (sectionSpaceHomEquiv p (𝟙 X) Q).symm
    ⟨lift (uncurry (𝟙 Q)) (fst X Q), by simp [p]⟩
  hom_inv_id := by
    apply (sectionSpaceHomEquiv p (𝟙 X) C).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← uncurry_natural_left, Category.comp_id, uncurry_curry]
    · rw [Category.assoc, lift_snd, CartesianMonoidalCategory.whiskerLeft_fst]
      exact ((sectionSpaceHomEquiv p (𝟙 X) C (𝟙 C)).property.trans (Category.comp_id _)).symm
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter]
    simp only [Category.comp_id, Equiv.apply_symm_apply, lift_fst]

private abbrev z : Q.{u} _⦋0⦌ := constFunctorVertex X (stdSimplex.obj₀Equiv.symm 1)

private theorem z_section :
    SSet.const (X := (Δ[0] : SSet.{u})) z.{u} ≫ sectionIso.{u}.inv =
      stdSimplex.δ (0 : Fin 2) ≫ varyingSections.{u} := by
  let P := (Δ[0] : SSet.{u})
  let top : X.{u} ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have hz : (SSet.const z : P ⟶ Q) = functionSpaceDiagramPoint top := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply]
    rfl
  have hu : uncurry (SSet.const z : P ⟶ Q) = fst X P ≫ top := by
    have hid : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ P) = 𝟙 P :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [hid, Category.id_comp, ← hz] using uncurry_functionSpaceDiagramPoint top P
  apply (sectionSpaceHomEquiv p (𝟙 X) _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter]
  dsimp only [sectionIso, varyingSections]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, ← uncurry_natural_left, Category.comp_id,
      Category.assoc, lift_fst, CartesianMonoidalCategory.whiskerLeft_snd,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]
    exact hu.trans (SSet.comp_const (fst X P) (stdSimplex.obj₀Equiv.symm 1))
  · simp

/-- The actual section space is filtered at every regular cardinal in this
example. Its final section is constant at the terminal fiber vertex. -/
theorem originalSections_filtered {τ : Cardinal.{u}} (hτ : τ.IsRegular) :
    HigherToposTheory.IsKappaFiltered C.{u} τ := by
  let : Q.{u}.Quasicategory := inferInstance
  exact (HigherToposTheory.isKappaFiltered_iff_of_iso sectionIso τ).2
    (HigherToposTheory.isKappaFiltered_of_isFinal hτ z
      (isFinal_constFunctor X isFinal_stdSimplexOne_one))

/-- The actual evaluator is cofinal at every vertex of the middle horn. -/
theorem originalEvaluation_cofinal (x : X.{u} _⦋0⦌) :
    IsCofinal (strictFiberSectionEvaluation p x) := by
  let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let e := pullback.fst p v ≫ fst I X
  have pb := (IsPullback.of_hasPullback p v).paste_horiz
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct I X)
      stdSimplex.isTerminalObj₀)
  let : IsIso (v ≫ stdSimplex.isTerminalObj₀.from X) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (v ≫ stdSimplex.isTerminalObj₀.from X) (𝟙 _)]
    infer_instance
  let : IsIso e := pb.isIso_fst_of_isIso
  have hz := (isFinal_constFunctor X isFinal_stdSimplexOne_one).map_iso sectionIso.symm
  have hi : IsRightAnodyne (SSet.const (X := Δ[0]) (sectionIso.inv.app (op ⦋0⦌) z)) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2 hz.rightAnodyneExtensions_point
  apply (isCofinal_comp_iff_of_isRightAnodyne hi _).1
  have he : stdSimplex.δ (0 : Fin 2) ≫ varyingSections ≫ strictFiberSectionEvaluation p x ≫ e =
      stdSimplex.δ (0 : Fin 2) := by
    have hr : varyingSections ≫ strictFiberSectionEvaluation p x ≫ e = 𝟙 I := by
      simpa only [e] using evaluate_varyingSections x
    rw [hr, Category.comp_id]
  have hz' : SSet.const (X := Δ[0]) (sectionIso.inv.app (op ⦋0⦌) z) =
      stdSimplex.δ (0 : Fin 2) ≫ varyingSections := by rw [← SSet.const_comp, z_section]
  rw [hz']
  have hc := HigherToposTheory.IsCofinal.comp isCofinal_terminalEndpoint
    (isCofinal_of_isIso (inv e))
  rw [← he] at hc
  have hcomp : (stdSimplex.δ (0 : Fin 2) ≫ varyingSections ≫ strictFiberSectionEvaluation p x ≫ e) ≫
      inv e = (stdSimplex.δ (0 : Fin 2) ≫ varyingSections) ≫ strictFiberSectionEvaluation p x := by
    rw [Category.assoc, Category.assoc, Category.assoc, IsIso.hom_inv_id e]
    exact congrArg ((stdSimplex.δ (0 : Fin 2) ≫ varyingSections) ≫ ·)
      (Category.comp_id (strictFiberSectionEvaluation p x))
  exact hcomp ▸ hc

end

end FilteredSectionsExamples
