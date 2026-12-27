module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.SmallEtaleHypercompleteShape
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-! The Boolean flip on the actual étale site over `Spec ℤ`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SmallEtaleHypercompleteShape

open SmallEtaleLimitSite HoyoisFullDHI HoyoisTestSpaceNaturality PresheafToposProducts ToposShape

noncomputable section

private abbrev base : Scheme := Spec (.of ℤ)

private def flip : discreteKan Bool ⟶ discreteKan Bool :=
  discreteKanFunctor.map (TypeCat.ofHom Bool.not)

private theorem flip_ne_id :
    (spacesEdgeOfHom flip).edge ≠ (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge := by
  intro h
  have e : spacesEdgeOfHom flip = spacesEdgeOfHom (𝟙 (discreteKan Bool)) := Edge.ext h
  have hmap := congrArg spacesHom e
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hmap
  exact Bool.noConfusion
    (show true = false from congrArg (fun f ↦ f.hom.app (op ⦋0⦌) false) hmap)

/-- The Boolean flip differs from the identity on the original constant presheaf diagram over
`Spec ℤ`. Evaluation at the representative of the identity detects the difference. -/
theorem originalCoefficients_move :
    (testPresheaf (Site base)).app (op ⦋1⦌) (spacesEdgeOfHom flip).edge ≠
      (testPresheaf (Site base)).app (op ⦋1⦌) (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge := by
  intro h
  apply flip_ne_id
  let e := evalAtFinal (nerve (Site base)) (nerveEquiv.symm (⊤_ (Site base))) spaces.{0}
  have h' := congrArg (e.app (op ⦋1⦌)) h
  change (testPresheaf (Site base) ≫ e).app (op ⦋1⦌) (spacesEdgeOfHom flip).edge =
    (testPresheaf (Site base) ≫ e).app (op ⦋1⦌) (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge at h'
  have he : testPresheaf (Site base) ≫ e = 𝟙 spaces.{0} :=
    testPresheaf_comp_evalAtFinal _
  rw [he] at h'
  exact h'

/-- The actual inverse image applies the named étale sheafification and hypercompletion to
the original Boolean flip edge. -/
theorem hypercompleteSections_flip :
    let A := fixedGlobalSectionsSiteData (topology base)
    (hypercompleteSections base).inverseImage.app (op ⦋1⦌) (spacesEdgeOfHom flip).edge =
      (A.a ≫ A.L).app (op ⦋1⦌)
        ((testPresheaf (Site base)).app (op ⦋1⦌) (spacesEdgeOfHom flip).edge) := by
  rw [hypercompleteSections_inverseImage]
  rfl

private def boolTest : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (spacesEdgeOfHom flip).edge

/-- The bounded-to-ordinary map over `Spec ℤ` is invertible on a truncated test whose edge
is Boolean negation. The identity test has the same endpoints and a different edge. -/
theorem movingTruncatedComparison :
    boolTest ≠ SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
      IsIso ((mapHomotopyCategory (restrictProSpaceAlong boolTest)).map
        (boundedShapeToOrdinaryShape base)) := by
  refine ⟨fun h ↦ flip_ne_id (SSet.yonedaEquiv.symm.injective h), ?_⟩
  apply isIso_restrict_boundedShapeToOrdinaryShape
  intro t
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have h (i : Fin 2) :
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫ boolTest =
        SSet.yonedaEquiv.symm (spaces.ofKan (discreteKan Bool)) := by
    fin_cases i
    · exact (stdSimplex.δ_one_eq_const.symm ▸ (spacesEdgeOfHom flip).δ_one_yonedaEquiv_symm)
    · exact (stdSimplex.δ_zero_eq_const.symm ▸ (spacesEdgeOfHom flip).δ_zero_yonedaEquiv_symm)
  have hi := congrArg SSet.yonedaEquiv (h i)
  rw [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hi
  exact ⟨0, hi.symm ▸ isTruncatedObject_ofKan_discreteKan Bool⟩

end

end HigherToposTheory.Examples.SmallEtaleHypercompleteShape
