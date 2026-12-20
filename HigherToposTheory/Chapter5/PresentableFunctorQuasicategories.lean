module

public import HigherToposTheory.Chapter5.AccessibleFunctorIndExtension
public import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# Presentability of functor quasicategories

[HTT Definition 5.5.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474)
defines presentability as accessibility and the existence of small colimits.
[HTT Proposition 5.5.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485)
(April 9, 2017, printed p. 467) combines accessibility of the original functor
quasicategory with pointwise colimits. The universe of small generators and
shapes is fixed even when the target and the functor quasicategory are in a
larger ambient universe.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- The actual diagrams whose shapes are degreewise small in `u` have colimits in `C`. -/
@[expose]
def HasSmallColimitsIn (C : SSet.{w}) : Prop :=
  ∀ (J : SSet.{w}) [FunctorToTypes.Small.{u} J] (q : J ⟶ C),
    ∃ c : simplicialRightCone J ⟶ C,
      simplicialRightConeDiagram.app J ≫ c = q ∧ IsColimitDiagram c

/-- The original small diagram in a functor quasicategory admits a colimit cone whose actual
vertex evaluations are colimit cones. The parameter space itself is unrestricted here. -/
theorem HasSmallColimitsIn.exists_colimitDiagram_functor
    {K C : SSet.{w}} [C.Quasicategory] (hC : HasSmallColimitsIn.{u, w} C)
    {J : SSet.{w}} [FunctorToTypes.Small.{u} J] (q : J ⟶ (ihom K).obj C) :
    ∃ c : simplicialRightCone J ⟶ (ihom K).obj C,
      simplicialRightConeDiagram.app J ≫ c = q ∧ IsColimitDiagram c ∧
      ∀ s : K _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex s C) := by
  obtain ⟨c, hc, hcColim⟩ := exists_colimitDiagram_functorSimplicialSet q
    (fun s ↦ hC J (q ≫ evalAtVertex s C))
  exact ⟨c, hc, hcColim, (isColimitDiagram_functorSimplicialSet_iff c
    (fun s ↦ hC J ((simplicialRightConeDiagram.app J ≫ c) ≫ evalAtVertex s C))).1 hcColim⟩

-- The smallness universe is used in the Ind presentation and the diagram bound in the body.
set_option linter.checkUnivs false in
/-- HTT Definition 5.5.0.1 for a fixed smallness bound `u` in an arbitrary larger ambient.
Accessibility means a regular small rank and a lifted printed Ind-presentation of the original
quasicategory. Small colimits use the same bound on their shapes. -/
@[expose]
def IsPresentableQuasicategory (C : SSet.{max (u + 1) w}) : Prop :=
  C.Quasicategory ∧
    (∃ (κ : Cardinal.{u}) (_ : κ.IsRegular) (A : SSet.{u}) (_ : A.Quasicategory)
      (e : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects A κ : SSet.{u + 1}) ⟶ C),
      categoricalEquivalences e) ∧
    HasSmallColimitsIn.{u, max (u + 1) w} C

/-- In the presentation universe the accessibility clause is the existing
`IsKappaAccessibleQuasicategory` at some regular rank. -/
theorem isPresentableQuasicategory_iff_accessible_and_smallColimits
    {C : SSet.{u + 1}} [C.Quasicategory] :
    IsPresentableQuasicategory.{u, u + 1} C ↔
      (∃ κ : Cardinal.{u}, κ.IsRegular ∧ IsKappaAccessibleQuasicategory C κ) ∧
        HasSmallColimitsIn.{u, u + 1} C := by
  constructor
  · rintro ⟨_, ⟨κ, hκ, A, hA, e, he⟩, hColim⟩
    exact ⟨⟨κ, hκ, A, hA, (uliftFunctorSelfIso (indObjects A κ : SSet.{u + 1})).inv ≫ e,
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he⟩, hColim⟩
  · rintro ⟨⟨κ, hκ, A, hA, e, he⟩, hColim⟩
    exact ⟨inferInstance, ⟨κ, hκ, A, hA,
      (uliftFunctorSelfIso (indObjects A κ : SSet.{u + 1})).hom ≫ e,
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he⟩, hColim⟩

/-- Presentation form of HTT Proposition 5.5.3.6. The supplied lifted presentation is used
at its original regular rank, which may live in an independent universe. -/
theorem isPresentableQuasicategory_functor_of_liftedIndPresentation
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{v}} [Small.{u} κ.out] (hκ : κ.IsRegular)
    (e : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects A κ : SSet.{u + 1}) ⟶ C)
    (he : categoricalEquivalences e) (hC : HasSmallColimitsIn.{u, max (u + 1) w} C) :
    IsPresentableQuasicategory.{u, w} ((ihom K).obj C) := by
  refine ⟨functorSimplicialSet_quasicategory K C, ?_, fun J _ q ↦ ?_⟩
  · exact FunctorAccessibility.isAccessibleQuasicategory_functor_of_liftedIndPresentation
      (K := K) hκ e he
  · obtain ⟨c, hc, hColim, _⟩ := hC.exists_colimitDiagram_functor q
    exact ⟨c, hc, hColim⟩

/-- HTT Proposition 5.5.3.6. The actual functor quasicategory from an arbitrary small simplicial
set to a presentable quasicategory is presentable for the same smallness bound. -/
theorem isPresentableQuasicategory_functor
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K]
    (hC : IsPresentableQuasicategory.{u, w} C) :
    IsPresentableQuasicategory.{u, w} ((ihom K).obj C) := by
  obtain ⟨hQuasi, ⟨κ, hκ, A, hA, e, he⟩, hColim⟩ := hC
  let : C.Quasicategory := hQuasi
  let : A.Quasicategory := hA
  exact isPresentableQuasicategory_functor_of_liftedIndPresentation.{u, u, w}
    (K := K) (C := C) (A := A) (κ := κ) hκ e he hColim

end HigherToposTheory
