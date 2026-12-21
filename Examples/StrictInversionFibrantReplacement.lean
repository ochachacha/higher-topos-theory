module

import HigherToposTheory.Chapter3.EnrichedModel.StrictInversionFibrantReplacement
import HigherToposTheory.Chapter1.ProjectiveDiagramModel

/-!
# Moving endpoints in strict enriched inversion

Classify the arrow from the target object back to the source object of the
walking isomorphism. A pair of model factorizations supplies the cofibrational
classifier and its map into a fibrant enriched category over that isomorphism.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace StrictInversionFibrantReplacementExamples

attribute [local instance] enrichedCategory

open scoped SSet.modelCategoryQuillen

noncomputable section

private abbrev V := SSet.{0}
local instance : ModelCategory V := kanQuillenModelCategory

private abbrev Enr := EnrichedCat.{0,1,0} V
private abbrev interval : Enr := walkingArrow (𝟙_ V)
private abbrev invert : interval ⟶ walkingIsomorphism V := walkingArrowToIsomorphism V

private def backward : interval ⟶ walkingIsomorphism V :=
  WalkingArrow.desc (𝟙_ V) WalkingIsomorphismObject.target WalkingIsomorphismObject.source (𝟙 _)

private def originalClassifier (M : ModelCategory Enr) :=
  letI := M
  factorizationData (cofibrations Enr) (trivialFibrations Enr) backward

private def replacementLeg (M : ModelCategory Enr) :=
  letI := M
  factorizationData (trivialCofibrations Enr) (fibrations Enr) (originalClassifier M).p

example (M : ModelCategory Enr) (hProper : letI := M; IsLeftProper Enr)
    (hFibrant : letI := M; IsFibrant (walkingIsomorphism V)) :
    letI := M
    let d := originalClassifier M
    let e := replacementLeg M
    let q := strictInversionMap d.i e.i
    IsFibrant e.Z ∧ WeakEquivalence q ∧
      pushout.inl invert d.i ≫ q = pushout.inl invert (d.i ≫ e.i) ∧
      pushout.inr invert d.i ≫ q = e.i ≫ pushout.inr invert (d.i ≫ e.i) ∧
      (WeakEquivalence (pushout.inr invert (d.i ≫ e.i)) ↔
        WeakEquivalence (pushout.inr invert d.i)) ∧
      e.p.obj ((d.i ≫ e.i).obj WalkingArrow.Obj.source) = WalkingIsomorphismObject.target ∧
      e.p.obj ((d.i ≫ e.i).obj WalkingArrow.Obj.target) = WalkingIsomorphismObject.source ∧
      (d.i ≫ e.i).obj WalkingArrow.Obj.source ≠ (d.i ≫ e.i).obj WalkingArrow.Obj.target := by
  let := M
  let d := originalClassifier M
  let e := replacementLeg M
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : Cofibration e.i := (cofibration_iff _).2 e.hi.1
  let : WeakEquivalence e.i := (weakEquivalence_iff _).2 e.hi.2
  let : Fibration e.p := (fibration_iff _).2 e.hp
  let : IsFibrant (walkingIsomorphism V) := hFibrant
  have h : (d.i ≫ e.i) ≫ e.p = backward := by rw [Category.assoc, e.fac, d.fac]
  have hSource := congrArg (fun F : interval ⟶ walkingIsomorphism V ↦
    F.obj WalkingArrow.Obj.source) h
  have hTarget := congrArg (fun F : interval ⟶ walkingIsomorphism V ↦
    F.obj WalkingArrow.Obj.target) h
  refine ⟨isFibrant_of_fibration e.p, weakEquivalence_strictInversionMap hProper d.i e.i,
    inl_strictInversionMap d.i e.i, inr_strictInversionMap d.i e.i,
    strictInversion_weakEquivalence_iff hProper d.i e.i, hSource, hTarget, ?_⟩
  intro hEqual
  have hDifferent := hSource.symm.trans ((congrArg e.p.obj hEqual).trans hTarget)
  cases hDifferent

end

end StrictInversionFibrantReplacementExamples
