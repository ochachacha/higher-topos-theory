module

import HigherToposTheory.Chapter5.DerivedKanColimitComparison
import Mathlib.Tactic.FinCases

/-!
The diagram on `0 < 1` has an empty first stage and a specified discrete second
stage. We use its original transition, the natural transformation induced by
the map from one point to the two-point set, and restriction to the last stage.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace DerivedKanColimitComparisonExamples

noncomputable section

private abbrev discrete (X : Type) : SSet.{0} := (SimplicialObject.const (Type 0)).obj X

private def emptyIsInitial : IsInitial (discrete Empty) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ { app := fun _ ↦ ↾Empty.elim
               naturality := fun _ _ _ ↦ by ext x; exact x.elim })
    (fun Y f ↦ by ext d x; exact x.elim)

private abbrev stages (X : Type) : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (emptyIsInitial.to (discrete X))

private theorem stages_cofibrant (X : Type) :
    letI := projectiveKanQuillenModelCategory (Fin 2)
    IsCofibrant (stages X) := by
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory (Fin 2)
  let I := (Functor.const (Fin 2)).obj (discrete Empty)
  let hI : IsInitial I := Functor.isInitialConst (Fin 2) emptyIsInitial
  apply (isCofibrant_iff_of_isInitial (hI.to _) hI).2
  apply (cofibration_iff _).2
  rw [projectiveKanQuillenModelCategory_cofibrations]
  intro U V p hp
  constructor
  intro top bot sq
  let p₁ := p.app (1 : Fin 2)
  have hp₁ : Fibration p₁ := (projectiveFibrations_iff p).1 hp.1 1
  have hw₁ : WeakEquivalence p₁ := (diagramWeakEquivalences_iff p).1 hp.2 1
  have hrlp : (MorphismProperty.monomorphisms SSet.{0}).rlp p₁ :=
    (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2
      ((weakEquivalence_iff p₁).1 hw₁)
  let i₁ := (hI.to (stages X)).app (1 : Fin 2)
  have hi₁ : Mono i₁ := by
    let : ∀ n, Mono (i₁.app n) := fun n ↦
      (CategoryTheory.mono_iff_injective (i₁.app n)).2 (fun x _ _ ↦ x.elim)
    exact NatTrans.mono_of_mono_app i₁
  let sq₁ := sq.map ((evaluation _ _).obj (1 : Fin 2))
  let : sq₁.HasLift := (hrlp i₁ hi₁).sq_hasLift sq₁
  let l := ComposableArrows.homMk₁ (F := stages X) (G := U)
    (emptyIsInitial.to (U.obj 0)) sq₁.lift (emptyIsInitial.hom_ext _ _)
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply NatTrans.ext
    funext j
    fin_cases j
    · exact emptyIsInitial.hom_ext _ _
    · exact sq₁.fac_left
  · apply NatTrans.ext
    funext j
    fin_cases j
    · exact emptyIsInitial.hom_ext _ _
    · exact sq₁.fac_right

private theorem stages_fibrant (X : Type) :
    letI := projectiveKanQuillenModelCategory (Fin 2)
    IsFibrant (stages X) := by
  let := projectiveKanQuillenModelCategory (Fin 2)
  let T := (Functor.const (Fin 2)).obj (⊤_ SSet.{0})
  let hT : IsTerminal T := Functor.isTerminalConst _ terminalIsTerminal
  apply (isFibrant_iff_of_isTerminal (hT.from _) hT).2
  apply (fibration_iff _).2
  rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  intro j
  have hj : ((stages X).obj j).KanComplex := by
    fin_cases j
    · exact kanComplex_const Empty
    · exact kanComplex_const X
  exact (SSet.modelCategoryQuillen.fibration_iff _).1
    ((isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 hj)

private def stageDiagram (X : Type) : ProjectiveKanDiagram (Fin 2) :=
  ⟨stages X, stages_cofibrant X, stages_fibrant X⟩

private def selectTrue : discrete PUnit ⟶ discrete Bool :=
  (SimplicialObject.const (Type 0)).map (↾fun _ ↦ true)

private def changeLast : stageDiagram PUnit ⟶ stageDiagram Bool :=
  ObjectProperty.homMk (ComposableArrows.homMk₁ (𝟙 _) selectTrue (emptyIsInitial.hom_ext _ _))

private def lastStage : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj (1 : Fin 2)

set_option backward.isDefEq.respectTransparency false in
-- This checks the original indexing transition in the actual colimit, and the
-- component of the natural transformation on the original last-stage leg.
example :
    colimit.ι (stageDiagram PUnit).obj 0 ≫ colimMap changeLast.hom =
      emptyIsInitial.to (discrete PUnit) ≫ selectTrue ≫ colimit.ι (stageDiagram Bool).obj 1 := by
  have h := colimit.w (stageDiagram PUnit).obj (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  change emptyIsInitial.to (discrete PUnit) ≫ colimit.ι (stageDiagram PUnit).obj 1 = _ at h
  rw [← h, Category.assoc, ι_colimMap]
  rfl

example :
    colimit.ι (lastStage ⋙ (stageDiagram Bool).obj) 0 ≫
      colimit.pre (stageDiagram Bool).obj lastStage = colimit.ι (stageDiagram Bool).obj 1 :=
  colimit.ι_pre _ _ _

example :
    let F := stageDiagram Bool
    let c := colimit.cocone F.obj
    let q := projectiveKanColimitCone F
    IsColimitDiagram q ∧
      simplicialRightConeFunctor.map (SSet.uliftFunctor.{1, 0}.map (nerveMap lastStage)) ≫ q =
        strictKanCoconeNerve (c.whisker lastStage) (fun a ↦ F.kanComplex_obj (lastStage.obj a))
          F.kanComplex_colimit :=
  ⟨isColimitDiagram_projectiveKanColimitCone _, projectiveKanColimitCone_reindex _ _⟩

end

end DerivedKanColimitComparisonExamples
