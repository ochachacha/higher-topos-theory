module

public import HigherToposTheory.Chapter5.AbelianGroupSmallFilteredPresentation
public import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
public import HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter5.AbelianGroupIndCompletion
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Restricted Yoneda on the filtered presentation of an abelian group

The pointwise colimit calculation for the presentation used in
[HTT Warning 5.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428)
(April 2017, printed p. 410).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Join Simplicial

namespace HigherToposTheory.AbelianGroupRestrictedYonedaColimit

open AbelianGroupSmallFilteredPresentation

noncomputable section

/-- Ordinary evaluation at the included generator, in the ambient category
before the universe lift. -/
abbrev generatorHom (G : FGModuleRepr ℤ) : ModuleCat.{0} ℤ ⥤ Type :=
  Presheaf.restrictedYoneda (AbelianGroupIndCompletion.inclusion ℤ) ⋙
    (evaluation _ _).obj (op ((FGModuleRepr.embed ℤ).obj G))

/-- The actual Hom cocone of the original represented presentation. Its legs
postcompose with the transported submodule inclusions. -/
def generatorHomCocone (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :=
  (generatorHom G).mapCocone (representativeModuleCocone A)

/-- Ordinary restricted Yoneda, evaluated at any original generator, preserves
the actual represented colimit. -/
def generatorHomCoconeIsColimit (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    IsColimit (generatorHomCocone A G) := by
  let h := (IsColimit.precomposeHomEquiv (representativeModuleIso A)
    (AbelianGroupIndCompletion.submoduleCocone ℤ A)).symm
      (AbelianGroupIndCompletion.submoduleCoconeIsColimit ℤ A)
  let h' := AbelianGroupIndCompletion.restrictedYonedaMapIsColimit ℤ h
  exact isColimitOfPreserves ((evaluation _ _).obj (op ((FGModuleRepr.embed ℤ).obj G))) h'

/-- The Hom diagram taking values in constant simplicial sets. -/
abbrev discreteGeneratorHomDiagram (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :=
  (((representatives A ⋙ FGModuleRepr.embed ℤ) ⋙ AbelianGroupIndCompletion.inclusion ℤ) ⋙
    generatorHom G) ⋙ SimplicialObject.const (Type 0)

/-- Discretize the same Hom cocone, including its legs. -/
abbrev discreteGeneratorHomCocone (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    Cocone (discreteGeneratorHomDiagram A G) :=
  (SimplicialObject.const (Type 0)).mapCocone (generatorHomCocone A G)

/-- Discretizing the Hom cocone gives an ordinary simplicial-set colimit. -/
def discreteGeneratorHomCoconeIsColimit (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    IsColimit (discreteGeneratorHomCocone A G) :=
  isColimitOfPreserves _ (generatorHomCoconeIsColimit A G)

theorem diagramKan (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    ∀ i, SSet.KanComplex ((discreteGeneratorHomDiagram A G).obj i) := fun _ ↦ (discreteKan _).property

private theorem apexKan (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    SSet.KanComplex (discreteGeneratorHomCocone A G).pt := (discreteKan _).property

/-- The actual strict nerve cocone of the discretized Hom diagram. -/
def generatorHomNerveCocone (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    simplicialRightCone ((SSet.uliftFunctor.{1, 0}).obj (nerve (Stages A))) ⟶ spaces.{0} :=
  strictKanCoconeNerve (discreteGeneratorHomCocone A G) (diagramKan A G) (apexKan A G)

/-- Its base is the nerve of the strict constant-simplicial-set diagram. -/
theorem generatorHomNerveCocone_base (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Stages A))) ≫
      generatorHomNerveCocone A G = strictKanDiagramNerve (discreteGeneratorHomDiagram A G) (diagramKan A G) :=
  strictKanCoconeNerve_base _ _ _

/-- The geometric test on the literal pointed-spaces pullback of the Hom cocone. -/
theorem generatorHomNerveCocone_geometric (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    simplicialGeometricWeakEquivalences (pullback.fst
      (pullback.snd pointedSpacesProjection (generatorHomNerveCocone A G))
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Stages A))))) := by
  apply (simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_iff_colimit_desc
    (discreteGeneratorHomCocone A G) (diagramKan A G) (apexKan A G)).2
  let e := (colimit.isColimit _).coconePointUniqueUpToIso (discreteGeneratorHomCoconeIsColimit A G)
  exact simplicialGeometricWeakEquivalences.of_isIso e.hom

/-- At each original generator, the strict Hom cocone is a colimit in spaces. -/
theorem generatorHomNerveCocone_isColimitDiagram (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    IsColimitDiagram (generatorHomNerveCocone A G) := by
  let K := (SSet.uliftFunctor.{1, 0}).obj (nerve (Stages A))
  let : FunctorToTypes.Small.{0} K := fun d ↦ by
    change Small.{0} (ULift.{1} ((nerve (Stages A)).obj d))
    infer_instance
  exact (isColimitDiagram_iff_geometric_pointedBaseInclusion (K := K) _).2
    (generatorHomNerveCocone_geometric A G)

end

end HigherToposTheory.AbelianGroupRestrictedYonedaColimit
