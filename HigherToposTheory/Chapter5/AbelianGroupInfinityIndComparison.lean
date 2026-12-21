module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
public import HigherToposTheory.Chapter5.AbelianGroupIndCompletion
public import HigherToposTheory.Chapter5.FiniteLoopIndObstruction
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Restricted Yoneda for the abelian-group example

The ordinary category of finitely generated modules has a small model. Using that
model *before* taking the nerve allows the printed presheaves and the ordinary
nerve of abelian groups to be compared in `SSet.{1}`, the universe of the native
finite-loop obstruction.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.AbelianGroupInfinityIndComparison

noncomputable section

/-- The small category of quotients of finite free integer modules. -/
abbrev FG := FGModuleRepr ℤ

/-- The base of the printed Ind-construction, in `SSet.{0}`. -/
abbrev base : SSet.{0} := nerve FG

/-- The chosen model of the inclusion into integer modules. -/
abbrev inclusion : FG ⥤ ModuleCat.{0} ℤ :=
  FGModuleRepr.embed ℤ ⋙ AbelianGroupIndCompletion.inclusion ℤ

/-- Inclusion at the level of ordinary nerves in `SSet.{1}`. -/
def inclusionNerve : (SSet.uliftFunctor.{1, 0}).obj base ⟶ nerve FiniteLoopIndObstruction.Ab :=
  (nerveAsSmallIso.{0, 0, 1} FG).hom ≫ nerveMap (AsSmall.down ⋙ inclusion ⋙ AsSmall.up)

/-- Evaluation of restricted Yoneda. On arrows it sends a map `h` to `g ∘ h ∘ f`. -/
def homEvaluation : AsSmall.{1} FGᵒᵖ × FiniteLoopIndObstruction.Ab ⥤ Type :=
  Functor.prod (AsSmall.down ⋙ inclusion.op)
      (AsSmall.down : FiniteLoopIndObstruction.Ab ⥤ ModuleCat.{0} ℤ) ⋙
    Functor.curryingFlipEquiv (Presheaf.restrictedYoneda (𝟭 (ModuleCat.{0} ℤ)))

/-- Apply ordinary Hom evaluation to a chain. The two nerves have the same
simplicial universe even though their categories have different Hom universes. -/
def homEvaluationNerve :
    nerve (AsSmall.{1} FGᵒᵖ × FiniteLoopIndObstruction.Ab) ⟶ nerve (Type 0) where
  app _ := ↾fun x ↦ (homEvaluation.mapComposableArrows _).obj x
  naturality _ _ _ := rfl

/-- The candidate infinity-categorical comparison before corestriction: the
ordinary restricted Yoneda presheaf, valued in discrete spaces. -/
def discreteRestrictedYoneda : nerve FiniteLoopIndObstruction.Ab ⟶ printedPresheaves base :=
  MonoidalClosed.curry
    (((SSet.uliftFunctor.{1, 0}).map (nerveOpIso FG).inv ▷ nerve FiniteLoopIndObstruction.Ab) ≫
      ((nerveAsSmallIso.{0, 0, 1} FGᵒᵖ).hom ▷ nerve FiniteLoopIndObstruction.Ab) ≫
      nerveProdComparison (AsSmall.{1} FGᵒᵖ) FiniteLoopIndObstruction.Ab ≫
      homEvaluationNerve ≫ discreteSpaces.{0})

end

end HigherToposTheory.AbelianGroupInfinityIndComparison
