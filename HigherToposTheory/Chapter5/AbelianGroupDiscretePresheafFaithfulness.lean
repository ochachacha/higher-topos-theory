module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization

/-!
# Discrete mapping objects for the abelian-group Ind comparison

The discrete spaces used to compare the ordinary restricted Yoneda presheaves with
space-valued presheaves have constant enriched Homs. The comparison below uses evaluation
on the actual constant Kan complexes.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory CartesianMonoidalCategory
  MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev discreteSSet (A : Type u) : SSet.{u} :=
  (SimplicialObject.const (Type u)).obj A

private def discreteEvaluation (A B : Type u) :
    discreteSSet A ⊗ discreteSSet (A → B) ⟶ discreteSSet B where
  app _ := ↾fun p ↦ p.2 p.1
  naturality _ _ _ := rfl

/-- The canonical simplicial map from the constant function set to the actual
Kan-complex enrichment Hom. It is adjoint to pointwise evaluation. -/
def discreteKanHomComparison (A B : Type u) :
    (SimplicialObject.const (Type u)).obj (A → B) ⟶
      (discreteKan A ⟶[SSet.{u}] discreteKan B) :=
  curry (discreteEvaluation A B)

private theorem discreteKanHomComparison_simplex (A B : Type u) (n : SimplexCategory)
    (f : A → B) :
    functorSimplicialSetSimplexEquiv (discreteSSet A) (discreteSSet B) n
        ((discreteKanHomComparison A B).app (op n) f) =
      fst _ _ ≫ (SimplicialObject.const (Type u)).map (↾f) := by
  let k : discreteSSet (A → B) ⟶ (ihom (discreteSSet A)).obj (discreteSSet B) :=
    discreteKanHomComparison A B
  change uncurry (SSet.yonedaEquiv.symm (k.app (op n) f)) = _
  have hy : SSet.yonedaEquiv.symm (k.app (op n) f) =
      (SSet.yonedaEquiv.symm f : SSet.stdSimplex.obj n ⟶ discreteSSet (A → B)) ≫ k := by
    ext m s
    exact ConcreteCategory.congr_hom (k.naturality (SSet.stdSimplex.objEquiv s).op) f
  rw [hy, uncurry_natural_left]
  change _ ◁ _ ≫ uncurry (curry (discreteEvaluation A B)) = _
  rw [uncurry_curry]
  ext m p
  rfl

private theorem discreteKanHomComparison_bijective (A B : Type u) (n : SimplexCategory) :
    Function.Bijective ((discreteKanHomComparison A B).app (op n)) := by
  let e := functorSimplicialSetSimplexEquiv (discreteSSet A) (discreteSSet B) n
  let t : (SSet.stdSimplex.{u}.obj n).obj (op n) := SSet.stdSimplex.objEquiv.symm (𝟙 n)
  constructor
  · intro f g h
    change (discreteKanHomComparison A B).app (op n) f =
      (discreteKanHomComparison A B).app (op n) g at h
    have h' := congrArg e h
    dsimp only [e] at h'
    rw [discreteKanHomComparison_simplex, discreteKanHomComparison_simplex] at h'
    funext a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h' (op n))
      (show (discreteSSet A ⊗ SSet.stdSimplex.obj n).obj (op n) from (a, t))
  · intro x
    let q := e x
    refine ⟨fun a ↦ q.app (op n) (a, t), e.injective ?_⟩
    change functorSimplicialSetSimplexEquiv _ _ n
      ((discreteKanHomComparison A B).app (op n) (fun a ↦ q.app (op n) (a, t))) = q
    rw [discreteKanHomComparison_simplex]
    ext m p
    obtain ⟨a, s⟩ := p
    change q.app (op n) (a, t) = q.app m (a, s)
    let δ := (SSet.stdSimplex.objEquiv s).op
    have h := ConcreteCategory.congr_hom (q.naturality δ)
      (show (discreteSSet A ⊗ SSet.stdSimplex.obj n).obj (op n) from (a, t))
    change q.app m (a, (SSet.stdSimplex.obj n).map δ t) = q.app (op n) (a, t) at h
    have hs : (SSet.stdSimplex.obj n).map δ t = s := by
      rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
      exact SSet.stdSimplex.objEquiv.symm_apply_apply s
    rw [hs] at h
    exact h.symm

instance (A B : Type u) : IsIso (discreteKanHomComparison A B) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  exact (isIso_iff_bijective _).2 (discreteKanHomComparison_bijective A B n.unop)

/-- The enriched Hom between actual discrete Kan complexes is the constant
simplicial set of functions, with forward map induced by evaluation. -/
def discreteKanHomIso (A B : Type u) :
    (SimplicialObject.const (Type u)).obj (A → B) ≅
      (discreteKan A ⟶[SSet.{u}] discreteKan B) :=
  asIso (discreteKanHomComparison A B)

end

end HigherToposTheory
