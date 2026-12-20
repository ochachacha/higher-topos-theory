module

import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import LeanFormalizations.Quasicategories.CoherentCylinder

/-! The comparison applies to the original projection of the walking
isomorphism cylinder over an inner horn. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev base : SSet.{0} := Λ[2, 1]
private abbrev p : (base ⊗ coherentIso.{0}) ⟶ base := fst _ _
private abbrev L := SSet.uliftFunctor.{1, 0}

private theorem projectionLeftFibration : leftFibrations p := by
  rintro _ _ _ @⟨n, i, _⟩
  exact coherentIso.rlp_cylinder_fst base (horn (n + 1) i).ι (monomorphisms.infer_property _)

private theorem projectionNotMono : ¬ Mono p := by
  intro hp
  let v : (Δ[0] : SSet.{0}) ⟶ base :=
    stdSimplex.δ (1 : Fin 2) ≫ horn.ι (1 : Fin 3) 0 (by decide)
  let a := lift v (SSet.const coherentIso.x₀)
  let b := lift v (SSet.const coherentIso.x₁)
  have hab : a = b := (cancel_mono p).1
    ((CartesianMonoidalCategory.lift_fst _ _).trans (CartesianMonoidalCategory.lift_fst _ _).symm)
  have hz := congrArg (fun k ↦ SSet.yonedaEquiv (k ≫ snd base coherentIso.{0})) hab
  change SSet.yonedaEquiv (a ≫ snd _ _) = SSet.yonedaEquiv (b ≫ snd _ _) at hz
  simp only [a, b, CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const] at hz
  exact (show WalkingIso.zero.{0} ≠ WalkingIso.one by decide)
    (congrArg (fun z : coherentIso.{0} _⦋0⦌ ↦ z.obj 0) hz)

example :
    leftFibrations p ∧ ¬ Mono p ∧
      (smallLeftFibrationComparison p).left ≫
        pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram p) = L.map p := by
  exact ⟨projectionLeftFibration, projectionNotMono, smallLeftFibrationComparison_over p⟩

end

end HigherToposTheory.Examples
