module

import HigherToposTheory.Chapter3.EnrichedModel.StrictEquivalenceLifts
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Products.Basic

open CategoryTheory CategoryTheory.EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace StrictEquivalenceLiftsExamples

attribute [local instance] enrichedCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)

local instance : (weakEquivalences (Type 0)).IsMonoidal := by
  change (MorphismProperty.isomorphisms (Type 0)).IsMonoidal
  apply MorphismProperty.IsMonoidal.mk'
  intro _ _ _ _ f g hf hg
  let : IsIso f := hf
  let : IsIso g := hg
  exact inferInstanceAs (IsIso (f ⊗ₘ g))

local instance : IsCofibrant (𝟙_ (Type 0)) :=
  trivialModelStructure_cofibration _ _

local instance : EnrichedCategory (Type 0) WalkingIso.{0} :=
  enrichedCategoryTypeOfCategory _

local instance : EnrichedCategory (Type 0) (WalkingIso.{0} × WalkingIso.{0}) :=
  enrichedCategoryTypeOfCategory _

private abbrev C := EnrichedCat.of (Type 0) (WalkingIso.{0} × WalkingIso.{0})
private abbrev D := EnrichedCat.of (Type 0) WalkingIso.{0}

private def projection : C ⟶ D where
  obj := Prod.fst
  map _ _ := ↾fun f ↦ f.1
  map_id _ := rfl
  map_comp _ _ _ := rfl

private abbrev x : C := (WalkingIso.zero, WalkingIso.one)
private abbrev y' : C := (WalkingIso.one, WalkingIso.one)
private abbrev y : D := WalkingIso.one

private def f : 𝟙_ (Type 0) ⟶ (projection.obj x ⟶[Type 0] y) :=
  ↾fun _ ↦ WalkingIso.iso.{0}.hom

private def g : 𝟙_ (Type 0) ⟶ (x ⟶[Type 0] y') :=
  ↾fun _ ↦ (WalkingIso.iso.{0}.hom, 𝟙 WalkingIso.one.{0})

private theorem hD : IsLocallyFibrant D :=
  fun _ _ ↦ trivialModelStructure_fibration _ _

private theorem hF : HasHomFibrations projection :=
  fun _ _ ↦ trivialModelStructure_fibration _ _

private theorem localizedHom_subsingleton {E : EnrichedCat.{0,1,0} (Type 0)} {a b : E}
    [Subsingleton (a ⟶[Type 0] b)] :
    Subsingleton (homotopyObject a ⟶ homotopyObject b) := by
  let Q := homotopyBase (Type 0)
  let : IsFibrant (a ⟶[Type 0] b) := trivialModelStructure_fibration _ _
  let H := LocalizedMonoidal (MorphismProperty.Q (weakEquivalences (Type 0)))
    (weakEquivalences (Type 0)) (Iso.refl _)
  refine ⟨fun s t ↦ ?_⟩
  let e := Functor.Monoidal.εIso Q
  obtain ⟨p, hp⟩ := map_surjective_of_isLocalization Q (𝟙_ (Type 0))
    (a ⟶[Type 0] b) (e.inv ≫ ForgetEnrichment.homTo H s)
  obtain ⟨q, hq⟩ := map_surjective_of_isLocalization Q (𝟙_ (Type 0))
    (a ⟶[Type 0] b) (e.inv ≫ ForgetEnrichment.homTo H t)
  have h : p = q := by
    apply ConcreteCategory.hom_ext
    intro k
    exact Subsingleton.elim _ _
  have he : ForgetEnrichment.homTo H s = ForgetEnrichment.homTo H t :=
    (cancel_epi e.inv).1 (hp.symm.trans ((congrArg Q.map h).trans hq))
  exact he

private theorem actualLift_isEquivalence : IsEnrichedEquivalence g := by
  let : Subsingleton (x ⟶[Type 0] x) := inferInstanceAs (Subsingleton (Unit × Unit))
  let : Subsingleton (y' ⟶[Type 0] y') := inferInstanceAs (Subsingleton (Unit × Unit))
  let := localizedHom_subsingleton (a := x) (b := x)
  let := localizedHom_subsingleton (a := y') (b := y')
  let gInv : 𝟙_ (Type 0) ⟶ (y' ⟶[Type 0] x) :=
    ↾fun _ ↦ (WalkingIso.iso.{0}.inv, 𝟙 WalkingIso.one.{0})
  exact ⟨homotopyArrow gInv, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

-- The lift moves the first coordinate while keeping the second fixed.
example (h : projection.obj y' = y) :
    x ≠ y' ∧ projection.obj x ≠ y ∧
      (∃ e : homotopyObject x ≅ homotopyObject y',
        (forgetHo projection).map e.hom ≫ eqToHom (congrArg homotopyObject h) =
          homotopyArrow f) ∧
      ∃ lift : 𝟙_ (Type 0) ⟶ (x ⟶[Type 0] y'), IsEnrichedEquivalence lift ∧
        lift ≫ FilteredEnrichedColimits.mapHom projection rfl h = f := by
  have hmove : WalkingIso.zero.{0} ≠ WalkingIso.one := by
    intro hxy
    cases congrArg WalkingIso.equivBool hxy
  have hg : g ≫ FilteredEnrichedColimits.mapHom projection rfl h = f := by
    have hh : h = rfl := Subsingleton.elim _ _
    rw [hh, FilteredEnrichedColimits.mapHom_rfl]
    rfl
  let comparison := lifts_homotopyIso_iff projection hF hD h f
  have hclass := comparison.2 ⟨g, actualLift_isEquivalence, hg⟩
  exact ⟨fun hxy ↦ hmove (congrArg Prod.fst hxy), hmove, hclass, comparison.1 hclass⟩

end

end StrictEquivalenceLiftsExamples
