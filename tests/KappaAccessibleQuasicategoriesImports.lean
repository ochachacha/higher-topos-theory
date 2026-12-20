module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

universe u v

example : List Lean.Name := [
  ``IsKappaAccessibleQuasicategory,
  ``IsKappaAccessibleQuasicategory.exists_small_rightMappingSpace,
  ``IsKappaAccessibleQuasicategoryInAmbient,
  ``isKappaAccessibleQuasicategoryInAmbient_iff,
  ``isKappaAccessibleQuasicategory_tfae_in_ambient,
  ``exists_equivalence_smallKappaCompactObjects,
  ``IndAmbient.liftCompactIndObjectsIso_inclusion]

example {D C : SSet.{u + 1}} [D.Quasicategory] [C.Quasicategory] {τ : Cardinal.{v}}
    (e : D ⟶ C) (he : categoricalEquivalences e) :
    let P := smallKappaCompactObjects.{u + 1, v, u} D τ
    let Q := smallKappaCompactObjects.{u + 1, v, u} C τ
    ∃ m : (P : SSet.{u + 1}) ⟶ (Q : SSet.{u + 1}),
      categoricalEquivalences m ∧ m ≫ Q.ι = P.ι ≫ e :=
  exists_equivalence_smallKappaCompactObjects.{u} (D := D) (τ := τ) e he
