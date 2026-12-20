module

public import HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
public import HigherToposTheory.Chapter5.ColimitsHomotopyPullbacks
public import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
public import HigherToposTheory.Chapter5.PresheafAmbient

/-!
# Presentability and Joyal homotopy pullbacks

[HTT Proposition 5.5.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487),
April 2017, printed p. 469. The functor tested by the two projections has codomain
the upper-left quasicategory, as recorded in [Hub #3053](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3053).
The colimit statements use the original square and a common fixed smallness bound.
-/

public section

open CategoryTheory SSet

universe u w

namespace HigherToposTheory

open PresheafAmbient (PreservesSmallColimits)

variable {P X B Y : SSet.{w}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory]
  [Y.Quasicategory] {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}

/-- A colimit cone exists over the given small diagram in the original pullback.
A literal cone over that diagram is a colimit exactly when both of its projected cones are. -/
theorem IsJoyalHomotopyCartesian.smallColimitDiagrams
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : HasSmallColimitsIn.{u, w} X) (hB : HasSmallColimitsIn.{u, w} B)
    (hp : PreservesSmallColimits.{u, w} p) (hq : PreservesSmallColimits.{u, w} q)
    {K : SSet.{w}} [FunctorToTypes.Small.{u} K] (d : K ⟶ P) :
    (∀ c : simplicialRightCone K ⟶ P, simplicialRightConeDiagram.app K ≫ c = d →
      (IsColimitDiagram c ↔ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b))) ∧
    ∃ c : simplicialRightCone K ⟶ P, simplicialRightConeDiagram.app K ≫ c = d ∧
      IsColimitDiagram c ∧ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) := by
  obtain ⟨detect, c, hc, hcolim⟩ := sq.colimitDiagrams (hX K) (hB K)
    (hp (K := K)) (hq (K := K)) d
  exact ⟨detect, c, hc, hcolim, (detect c hc).1 hcolim⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both original projections jointly detect preservation of small colimits by the
given functor into the pullback. -/
theorem IsJoyalHomotopyCartesian.preservesSmallColimits_iff
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : HasSmallColimitsIn.{u, w} X) (hB : HasSmallColimitsIn.{u, w} B)
    (hp : PreservesSmallColimits.{u, w} p) (hq : PreservesSmallColimits.{u, w} q)
    {C : SSet.{w}} (f : C ⟶ P) :
    PreservesSmallColimits.{u, w} f ↔
      PreservesSmallColimits.{u, w} (f ≫ a) ∧ PreservesSmallColimits.{u, w} (f ≫ b) := by
  have compare {K : SSet.{w}} [FunctorToTypes.Small.{u} K]
      (c : simplicialRightCone K ⟶ C) :
      IsColimitDiagram (c ≫ f) ↔
        IsColimitDiagram (c ≫ (f ≫ a)) ∧ IsColimitDiagram (c ≫ (f ≫ b)) := by
    have h := (sq.smallColimitDiagrams hX hB hp hq (K := K)
      (simplicialRightConeDiagram.app K ≫ (c ≫ f))).1 (c ≫ f) rfl
    simpa only [Category.assoc] using h
  constructor
  · intro hf
    constructor
    · intro K _ c hc
      exact ((compare (K := K) c).1 (hf (K := K) c hc)).1
    · intro K _ c hc
      exact ((compare (K := K) c).1 (hf (K := K) c hc)).2
  · rintro ⟨ha, hb⟩ K _ c hc
    exact (compare (K := K) c).2 ⟨ha (K := K) c hc, hb (K := K) c hc⟩

/-- The original pullback admits small colimits, and both original projections preserve
them by the identity specialization of the projection test. -/
theorem IsJoyalHomotopyCartesian.hasSmallColimits_and_preservesProjections
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : HasSmallColimitsIn.{u, w} X) (hB : HasSmallColimitsIn.{u, w} B)
    (hp : PreservesSmallColimits.{u, w} p) (hq : PreservesSmallColimits.{u, w} q) :
    HasSmallColimitsIn.{u, w} P ∧ PreservesSmallColimits.{u, w} a ∧
      PreservesSmallColimits.{u, w} b := by
  refine ⟨fun K _ d ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hcolim, _, _⟩ := (sq.smallColimitDiagrams hX hB hp hq d).2
    exact ⟨c, hc, hcolim⟩
  · have hId : PreservesSmallColimits.{u, w} (𝟙 P) := by
      intro K _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc
    simpa only [Category.id_comp] using (sq.preservesSmallColimits_iff hX hB hp hq (𝟙 P)).1 hId

/-- **HTT Proposition 5.5.3.12.** The upper-left corner of the original Joyal homotopy
Cartesian square is presentable at the same smallness bound. A functor from a presentable
quasicategory into that corner preserves small colimits exactly when both composites with
the original projections do. Both projections preserve small colimits. -/
theorem IsJoyalHomotopyCartesian.presentability
    {P X B Y : SSet.{max (u + 1) w}} [P.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsPresentableQuasicategory.{u, w} X)
    (hB : IsPresentableQuasicategory.{u, w} B)
    (hY : IsPresentableQuasicategory.{u, w} Y)
    (hp : PreservesSmallColimits.{u, max (u + 1) w} p)
    (hq : PreservesSmallColimits.{u, max (u + 1) w} q) :
    IsPresentableQuasicategory.{u, w} P ∧
      (∀ {C : SSet.{max (u + 1) w}} (_ : IsPresentableQuasicategory.{u, w} C) (f : C ⟶ P),
        PreservesSmallColimits.{u, max (u + 1) w} f ↔
          PreservesSmallColimits.{u, max (u + 1) w} (f ≫ a) ∧
          PreservesSmallColimits.{u, max (u + 1) w} (f ≫ b)) ∧
      PreservesSmallColimits.{u, max (u + 1) w} a ∧
      PreservesSmallColimits.{u, max (u + 1) w} b := by
  let : X.Quasicategory := hX.1
  let : B.Quasicategory := hB.1
  let : Y.Quasicategory := hY.1
  have accessibleQuasicategory {C : SSet.{max (u + 1) w}}
      (hC : IsPresentableQuasicategory.{u, w} C) : IsAccessibleQuasicategoryInAmbient.{u, w} C := by
    obtain ⟨κ, hκ, A, hA, e, he⟩ := hC.2.1
    exact ⟨κ, hκ, A, hA, e, he⟩
  have accessibleFunctor {C D : SSet.{max (u + 1) w}} {f : C ⟶ D}
      (hf : PreservesSmallColimits.{u, max (u + 1) w} f) :
      IsAccessibleFunctorInAmbient.{u, w} f :=
    ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, fun {_} [_] _ c hc ↦ hf c hc⟩
  obtain ⟨κ, hκ, A, hA, e, he⟩ := (sq.accessibility.{u, w}
    (accessibleQuasicategory hX) (accessibleQuasicategory hB) (accessibleQuasicategory hY)
    (accessibleFunctor hp) (accessibleFunctor hq)).1
  obtain ⟨hColim, ha, hb⟩ := sq.hasSmallColimits_and_preservesProjections hX.2.2 hB.2.2 hp hq
  exact ⟨⟨inferInstance, ⟨κ, hκ, A, hA, e, he⟩, hColim⟩,
    fun _ f ↦ sq.preservesSmallColimits_iff hX.2.2 hB.2.2 hp hq f, ha, hb⟩

end HigherToposTheory
