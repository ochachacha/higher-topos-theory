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

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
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


/-- Read the lifted opposite indexing shape as lifted chains in `FGᵒᵖ`. -/
def oppositeBaseIso : (SSet.uliftFunctor.{1, 0}).obj base.op ≅ (SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ) :=
  (SSet.uliftFunctor.{1, 0}).mapIso (nerveOpIso FG).symm

private theorem oppositeBaseIso_inv_hom_app (n : SimplexCategoryᵒᵖ)
    (x : ((SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ)).obj n) :
    oppositeBaseIso.hom.app n (oppositeBaseIso.inv.app n x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app oppositeBaseIso.inv_hom_id n) x

/-- On all simplices, the uncurried presheaf applies ordinary Hom evaluation
and then the actual discrete-spaces functor. -/
theorem uncurry_discreteRestrictedYoneda_app (n : SimplexCategoryᵒᵖ)
    (x : ((SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ)).obj n)
    (y : (nerve FiniteLoopIndObstruction.Ab).obj n) :
    (uncurry discreteRestrictedYoneda).app n
      ⟨oppositeBaseIso.inv.app n x, y⟩ =
    discreteSpaces.{0}.app n
      (((x.down ⋙ (AsSmall.up : FGᵒᵖ ⥤ AsSmall.{1} FGᵒᵖ)).prod' y) ⋙ homEvaluation) := by
  rw [discreteRestrictedYoneda, uncurry_curry]
  change discreteSpaces.{0}.app n
      ((homEvaluationNerve.app n)
        ((nerveProdComparison _ _).app n
          ⟨(nerveAsSmallIso FGᵒᵖ).hom.app n
            (oppositeBaseIso.hom.app n (oppositeBaseIso.inv.app n x)), y⟩)) = _
  rw [oppositeBaseIso_inv_hom_app]
  let z : (nerve (AsSmall.{1} FGᵒᵖ) ⊗ nerve FiniteLoopIndObstruction.Ab).obj n :=
    ⟨(nerveAsSmallIso FGᵒᵖ).hom.app n x, y⟩
  have hp := nerveProdComparison_app (AsSmall.{1} FGᵒᵖ) FiniteLoopIndObstruction.Ab n z
  have ha := nerveAsSmallIso_hom_app n x
  calc
    _ = discreteSpaces.{0}.app n (homEvaluationNerve.app n (z.1.prod' z.2)) :=
      congrArg (fun t : (nerve (AsSmall.{1} FGᵒᵖ × FiniteLoopIndObstruction.Ab)).obj n ↦
        discreteSpaces.{0}.app n (homEvaluationNerve.app n t)) hp
    _ = _ := congrArg (fun t : (nerve (AsSmall.{1} FGᵒᵖ)).obj n ↦
        discreteSpaces.{0}.app n ((t.prod' y) ⋙ homEvaluation)) ha

end

end HigherToposTheory.AbelianGroupInfinityIndComparison
