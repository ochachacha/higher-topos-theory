module

import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.HypercoverLocalizationCylinder
import all Examples.HypercoverMappingTransformations

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisLocalizedComparison

open StrictHypercoverMapping LocalModelStructure HypercoverIndex CoherentHypercoverIndex
open DerivedHypercoverColimit HoyoisFullDHI
open HypercoverFiniteRefinement (representableSSet)

attribute [local instance] kanQuillenModelCategory diagramSimplicialEnrichment

private def baseTerminal : IsTerminal base :=
  IsTerminal.ofUniqueHom (fun _ => PUnit.unit) (fun _ _ => Subsingleton.elim _ _)

section

variable (M I : ModelCategory (Siteᵒᵖ ⥤ SSet.{0}))
  (hMcof : letI := M; cofibrations (Siteᵒᵖ ⥤ SSet.{0}) = injectiveCofibrations Siteᵒᵖ SSet.{0})
  (hMw : letI := M; weakEquivalences (Siteᵒᵖ ⥤ SSet.{0}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Siteᵒᵖ ⥤ SSet.{0}) = injectiveCofibrations Siteᵒᵖ SSet.{0})
  (hIw : letI := I; weakEquivalences (Siteᵒᵖ ⥤ SSet.{0}) = diagramWeakEquivalences Siteᵒᵖ SSet.{0})
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Siteᵒᵖ ⥤ SSet.{0})) (fibrations _))
  (dI : letI := I; FunctorialFactorizationData (trivialCofibrations (Siteᵒᵖ ⥤ SSet.{0})) (fibrations _))
  (F : bifibrantNerve M ⟶ Hypersheaves J)
  (hF : F ≫ (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison Site I hIcof hIw)
  (heF : SSet.categoricalEquivalences F)
  (a : presheaves (nerve Site) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

include dI hF heF in
/-- With the given model data on the two-object site, the fixed Boolean comparison reaches
the right mapping space from the localized original terminal representable. At its strict
split cover the false coordinate actually moves under Boolean negation. -/
theorem boolean_globalSections_comparison :
    let π := namedGlobalSections J baseTerminal a L ha hL haLex hLLex
    let x := hypercompleteVertex J M hMcof dM F (representableSSet base)
    let Y := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan boolTest))
    IsFinal (Hypersheaves J) x ∧
      (∃ (q : simplicialRightCone (IndexNerve (ObjectClass.all J base)).op ⟶ spaces.{0})
        (_ : colimitConeDiagram q = coefficientDiagram J base boolTest),
        IsColimitDiagram q ∧
          ∃ hY : Y.KanComplex,
            Nonempty (Edge (spacesValueUniverseLift.{0}.app (op ⦋0⦌) (ULift.up (colimitConeApex q)))
              (spaces.ofKan ⟨Y, hY⟩))) ∧
      (coefficientTransformation (A := H) flip).app (op (complete cover)) ≠
        (coefficientTransformation (A := H) (𝟙 P)).app (op (complete cover)) := by
  obtain ⟨hx, hY, _, _, q, hq, hc, _, _, _, _, _, _, _, _, _, g, _, _⟩ :=
    exists_fixedFullSplitGlobalSectionsComparison J base M dM hMcof hMw I hIcof hIw dI
      F hF heF a L ha hL baseTerminal haLex hLLex boolTest
  exact ⟨hx, ⟨q, hq, hc, hY, ⟨g⟩⟩, coefficientTransformation_moves⟩

end

end HigherToposTheory.HoyoisLocalizedComparison
