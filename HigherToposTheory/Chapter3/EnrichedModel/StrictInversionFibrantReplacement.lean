module

public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion

/-!
# Strict enriched inversion and fibrant replacement

[HTT Remark A.3.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=880),
April 2017, printed p. 862.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w,u,w} V)]

local notation "A" => walkingArrow (𝟙_ V)
local notation "j" => walkingArrowToIsomorphism V

/-- The comparison of strict inversions of an original classifier and its composite. -/
abbrev strictInversionMap {C D : EnrichedCat.{w,u,w} V} (f : A ⟶ C) (g : C ⟶ D) :
    pushout j f ⟶ pushout j (f ≫ g) :=
  derivedInversionMap j f g

@[reassoc (attr := simp)]
theorem inl_strictInversionMap {C D : EnrichedCat.{w,u,w} V} (f : A ⟶ C) (g : C ⟶ D) :
    pushout.inl j f ≫ strictInversionMap f g = pushout.inl j (f ≫ g) :=
  inl_derivedInversionMap j f g

@[reassoc (attr := simp)]
theorem inr_strictInversionMap {C D : EnrichedCat.{w,u,w} V} (f : A ⟶ C) (g : C ⟶ D) :
    pushout.inr j f ≫ strictInversionMap f g = g ≫ pushout.inr j (f ≫ g) :=
  inr_derivedInversionMap j f g

/-- The actual map on strict pushouts is a weak equivalence when the original
vertical map is a weak equivalence and both arrow classifiers are cofibrations. -/
theorem weakEquivalence_strictInversionMap (hProper : IsLeftProper (EnrichedCat.{w,u,w} V))
    {C D : EnrichedCat.{w,u,w} V} (f : A ⟶ C) (g : C ⟶ D)
    [Cofibration f] [WeakEquivalence g] [Cofibration (f ≫ g)] :
    WeakEquivalence (strictInversionMap f g) := by
  let d := factorizationData (cofibrations _) (trivialFibrations _) j
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  let : WeakEquivalence (strictInversionComparison d.i d.p d.fac f) :=
    weakEquivalence_strictInversionComparison hProper d.i d.p d.fac f
  let : WeakEquivalence (strictInversionComparison d.i d.p d.fac (f ≫ g)) :=
    weakEquivalence_strictInversionComparison hProper d.i d.p d.fac (f ≫ g)
  let : WeakEquivalence (derivedInversionMap d.i f g) :=
    weakEquivalence_derivedInversionMap hProper d.i f g
  have h : strictInversionComparison d.i d.p d.fac f ≫ strictInversionMap f g =
      derivedInversionMap d.i f g ≫ strictInversionComparison d.i d.p d.fac (f ≫ g) := by
    apply pushout.hom_ext <;> simp
  exact weakEquivalence_of_precomp_of_fac h

/-- Testing the original strict unit at an edge or its image gives the same
result under a weak equivalence with cofibrational classifiers. -/
theorem strictInversion_weakEquivalence_iff (hProper : IsLeftProper (EnrichedCat.{w,u,w} V))
    {C D : EnrichedCat.{w,u,w} V} (f : A ⟶ C) (g : C ⟶ D)
    [Cofibration f] [WeakEquivalence g] [Cofibration (f ≫ g)] :
    WeakEquivalence (pushout.inr j (f ≫ g)) ↔ WeakEquivalence (pushout.inr j f) := by
  let : WeakEquivalence (strictInversionMap f g) := weakEquivalence_strictInversionMap hProper f g
  calc
    WeakEquivalence (pushout.inr j (f ≫ g)) ↔
        WeakEquivalence (g ≫ pushout.inr j (f ≫ g)) := (weakEquivalence_precomp_iff _ _).symm
    _ ↔ WeakEquivalence (pushout.inr j f ≫ strictInversionMap f g) := by
      rw [inr_strictInversionMap]
    _ ↔ WeakEquivalence (pushout.inr j f) := weakEquivalence_postcomp_iff _ _

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]

/-- HTT Remark A.3.2.13. The strict invertibility hypothesis can be tested on
fibrant enriched categories, with the original classifier and pushout. -/
theorem enrichedInvertibility_iff_fibrant
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V) (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) :
    EnrichedInvertibility (V := V) ↔
      ∀ {C : EnrichedCat.{w,u,w} V} [IsFibrant C] (f : A ⟶ C) [Cofibration f]
        [IsIso (localizedClassifiedEdge f)], WeakEquivalence (pushout.inr j f) := by
  constructor
  · intro h C _ f _ _
    exact h f
  · intro h C f _ _
    let d := factorizationData (trivialCofibrations _) (fibrations _) (terminal.from C)
    let : Cofibration d.i := (cofibration_iff _).2 d.hi.1
    let : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
    let : IsFibrant d.Z := (isFibrant_iff_of_isTerminal d.p terminalIsTerminal).2
      ((fibration_iff _).2 d.hp)
    let : IsIso (localizedClassifiedEdge (f ≫ d.i)) :=
      (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW f d.i).2 inferInstance
    exact (strictInversion_weakEquivalence_iff hProper f d.i).1 (h (f ≫ d.i))

end

end HigherToposTheory.EnrichedModel
