module

import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.AmbientPresheafRestrictionKan

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

open PresheafAmbient

/-- The widened comparison uses the nonconstant original walking-arrow map
and preserves both displayed endpoint functors. -/
example :
    let A := (Δ[1] : SSet.{0})
    let f := 𝟙 A
    let F := (𝟙 (PresheafAmbient.presheaves.{0,2} A))
    (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≠
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ∧
    ∃ e : LeftExtension (ambientLift.{0,2}.map ((SSet.uliftFunctor.{1,0}).map f))
        (yoneda.{0,2} A ≫ F),
      e.target = yoneda.{0,2} A ≫ ambientLift.{0,2}.map (presheaves.restrict f) ≫ F ∧ e.IsLeftKan := by
  let A := (Δ[1] : SSet.{0})
  let : A.Quasicategory := quasicategory_stdSimplex 1
  refine ⟨fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h), ?_⟩
  refine exists_ambientRestriction_leftKanExtension (𝟙 A) (𝟙 (PresheafAmbient.presheaves.{0,2} A)) ?_
  intro K _ c h
  exact (congrArg IsColimitDiagram (Category.comp_id c)).mpr h

end HigherToposTheory
