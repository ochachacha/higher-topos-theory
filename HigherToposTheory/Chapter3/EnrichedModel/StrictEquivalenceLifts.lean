module

public import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedWeakEquivalences
import HigherToposTheory.Chapter1.ModelCategoryHomotopyExtension
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Strict lifting of enriched equivalences

[HTT Remark A.3.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879),
April 2017, printed pp. 861–862.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory HomotopicalAlgebra Opposite
open CategoryTheory.Functor.LaxMonoidal

namespace HigherToposTheory.EnrichedModel

universe w u

attribute [local instance] enrichedCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The dual of HTT Proposition A.2.3.1. A lift from a cofibrant object along
a fibration over a fibrant object can be made strict while representing the
prescribed morphism in the localization at weak equivalences. -/
private theorem exists_strict_lift_of_localization
    {V : Type*} [Category* V] [ModelCategory V] {H : Type*} [Category* H]
    (L : V ⥤ H) [L.IsLocalization (weakEquivalences V)]
    {U A B : V} [IsCofibrant U] [IsFibrant B]
    (p : A ⟶ B) [Fibration p] (f : U ⟶ B) (β : L.obj U ⟶ L.obj A)
    (hβ : β ≫ L.map p = L.map f) :
    ∃ g : U ⟶ A, g ≫ p = f ∧ L.map g = β := by
  let : L.op.IsLocalization (weakEquivalences Vᵒᵖ) := by
    rw [weakEquivalences_op]
    infer_instance
  let : IsCofibrant (op B) :=
    (isCofibrant_iff_of_isInitial (terminal.from B).op terminalIsTerminal.op).2
      inferInstance
  let : IsCofibrant (op A) := isCofibrant_of_cofibration p.op
  let : IsFibrant (op U) :=
    (isFibrant_iff_of_isTerminal (initial.to U).op initialIsInitial.op).2
      inferInstance
  have hβop : L.op.map p.op ≫ β.op = L.op.map f.op :=
    congrArg Quiver.Hom.op hβ
  obtain ⟨g, hg, hLg⟩ :=
    exists_strict_extension_of_localization L.op p.op f.op β.op hβop
  exact ⟨g.unop, congrArg Quiver.Hom.unop hg, congrArg Quiver.Hom.unop hLg⟩

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]

/-- A locally fibrant enriched category has fibrant original Hom objects. -/
@[expose] def IsLocallyFibrant (C : EnrichedCat.{w,u,w} V) : Prop :=
  ∀ x y : C, IsFibrant (x ⟶[V] y)

/-- The local fibration condition on the original Hom maps. -/
@[expose] def HasHomFibrations {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) : Prop :=
  ∀ x y : C, Fibration (F.map x y)

variable [(weakEquivalences V).IsMonoidal]

local notation "Qm" => homotopyBase V
local notation "H" => LocalizedMonoidal (MorphismProperty.Q (weakEquivalences V))
  (weakEquivalences V) (Iso.refl _)

/-- The category underlying the original localization enrichment. -/
abbrev homotopyCategory (C : EnrichedCat.{w,u,w} V) :=
  ForgetEnrichment H (TransportEnrichment Qm C)

variable {C D : EnrichedCat.{w,u,w} V}

/-- The homotopy-category object associated with the original enriched object. -/
abbrev homotopyObject (x : C) : homotopyCategory C :=
  ForgetEnrichment.of H (C := TransportEnrichment Qm C) x

/-- The class of a map from the monoidal unit into the original Hom object. -/
@[expose] def homotopyArrow {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    homotopyObject x ⟶ homotopyObject y :=
  ForgetEnrichment.homOf H (ε Qm ≫ (Qm).map f)

/-- An enriched arrow is an equivalence if its original class is invertible. -/
abbrev IsEnrichedEquivalence {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) : Prop :=
  IsIso (homotopyArrow f)

private def toLocalizedPoint {x y : C} (a : homotopyObject x ⟶ homotopyObject y) :
    (Qm).obj (𝟙_ V) ⟶ (Qm).obj (x ⟶[V] y) :=
  (Functor.Monoidal.εIso Qm).inv ≫ ForgetEnrichment.homTo H a

private theorem toLocalizedPoint_injective {x y : C} :
    Function.Injective (toLocalizedPoint (x := x) (y := y)) := by
  intro a b h
  have hl : ForgetEnrichment.homTo H a = ForgetEnrichment.homTo H b :=
    (cancel_epi (Functor.Monoidal.εIso Qm).inv).1 h
  simpa only [ForgetEnrichment.homOf_homTo] using
    congrArg (ForgetEnrichment.homOf H (X := (show TransportEnrichment Qm C from x))
      (Y := (show TransportEnrichment Qm C from y))) hl

@[simp] private theorem toLocalizedPoint_homotopyArrow {x y : C}
    (f : 𝟙_ V ⟶ (x ⟶[V] y)) : toLocalizedPoint (homotopyArrow f) = (Qm).map f := by
  change (Functor.Monoidal.εIso Qm).inv ≫ (Functor.Monoidal.εIso Qm).hom ≫
    (Qm).map f = (Qm).map f
  exact (Functor.Monoidal.εIso Qm).inv_hom_id_assoc _

private theorem toLocalizedPoint_compatibility (F : C ⟶ D) {x y : C} {z : D}
    (h : F.obj y = z) (a : homotopyObject x ⟶ homotopyObject y) :
    toLocalizedPoint ((forgetHo F).map a ≫ eqToHom (congrArg homotopyObject h)) =
      toLocalizedPoint a ≫ (Qm).map (FilteredEnrichedColimits.mapHom F rfl h) := by
  subst z
  simp only [eqToHom_refl, Category.comp_id, FilteredEnrichedColimits.mapHom_rfl]
  exact (Category.assoc _ _ _).symm

variable [IsCofibrant (𝟙_ V)]

/-- A locally fibrant target represents each of its original localized
isomorphisms by an enriched equivalence on the given pair of objects. -/
theorem represents_homotopyIso (hC : IsLocallyFibrant C) {x y : C}
    (e : homotopyObject x ≅ homotopyObject y) :
    ∃ f : 𝟙_ V ⟶ (x ⟶[V] y), IsEnrichedEquivalence f ∧ homotopyArrow f = e.hom := by
  let := hC x y
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization Qm (𝟙_ V) (x ⟶[V] y)
    (toLocalizedPoint e.hom)
  have he : homotopyArrow f = e.hom := toLocalizedPoint_injective (by
    simpa only [toLocalizedPoint_homotopyArrow] using hf)
  refine ⟨f, ?_, he⟩
  change IsIso (homotopyArrow f)
  rw [he]
  infer_instance

/-- With a fixed source object over the target, lifting the class of the given
arrow as an isomorphism is equivalent to lifting the arrow as an equivalence. -/
theorem lifts_homotopyIso_iff (F : C ⟶ D) (hF : HasHomFibrations F) (hD : IsLocallyFibrant D)
    {x y' : C} {y : D} (h : F.obj y' = y) (f : 𝟙_ V ⟶ (F.obj x ⟶[V] y)) :
    (∃ e : homotopyObject x ≅ homotopyObject y',
      (forgetHo F).map e.hom ≫ eqToHom (congrArg homotopyObject h) = homotopyArrow f) ↔
    ∃ g : 𝟙_ V ⟶ (x ⟶[V] y'), IsEnrichedEquivalence g ∧
      g ≫ FilteredEnrichedColimits.mapHom F rfl h = f := by
  constructor
  · rintro ⟨e, he⟩
    let p : (x ⟶[V] y') ⟶ (F.obj x ⟶[V] y) := FilteredEnrichedColimits.mapHom F rfl h
    let : Fibration p := by
      subst y
      dsimp only [p]
      rw [FilteredEnrichedColimits.mapHom_rfl]
      exact hF x y'
    let := hD (F.obj x) y
    have hq : toLocalizedPoint e.hom ≫ (Qm).map p = (Qm).map f := calc
      _ = toLocalizedPoint ((forgetHo F).map e.hom ≫ eqToHom (congrArg homotopyObject h)) :=
        (toLocalizedPoint_compatibility F h e.hom).symm
      _ = toLocalizedPoint (homotopyArrow f) := congrArg (toLocalizedPoint (C := D)) he
      _ = (Qm).map f := toLocalizedPoint_homotopyArrow f
    obtain ⟨g, hg, hQ⟩ := exists_strict_lift_of_localization Qm p f (toLocalizedPoint e.hom) hq
    have hge : homotopyArrow g = e.hom := toLocalizedPoint_injective (by
      simpa only [toLocalizedPoint_homotopyArrow] using hQ)
    refine ⟨g, ?_, hg⟩
    change IsIso (homotopyArrow g)
    rw [hge]
    infer_instance
  · rintro ⟨g, hg, hgf⟩
    let : IsIso (homotopyArrow g) := hg
    refine ⟨asIso (homotopyArrow g), toLocalizedPoint_injective ?_⟩
    change toLocalizedPoint ((forgetHo F).map (homotopyArrow g) ≫
      eqToHom (congrArg homotopyObject h)) = toLocalizedPoint (homotopyArrow f)
    calc
      _ = toLocalizedPoint (homotopyArrow g) ≫
          (Qm).map (FilteredEnrichedColimits.mapHom F rfl h) :=
        toLocalizedPoint_compatibility F h (homotopyArrow g)
      _ = (Qm).map f := by rw [toLocalizedPoint_homotopyArrow, ← Functor.map_comp, hgf]
      _ = _ := (toLocalizedPoint_homotopyArrow f).symm

/-- HTT Remark A.3.2.10. The quasi-fibration test on the original homotopy
functor agrees with the strict equivalence-lifting test on the enriched functor. -/
theorem homotopyIsofibration_iff_equivalenceLifting (F : C ⟶ D) (hF : HasHomFibrations F)
    (hD : IsLocallyFibrant D) :
    (∀ (x : homotopyCategory C) (y : homotopyCategory D) (e : (forgetHo F).obj x ≅ y),
      ∃ (y' : homotopyCategory C) (h : (forgetHo F).obj y' = y) (g : x ≅ y'),
        (forgetHo F).map g.hom ≫ eqToHom h = e.hom) ↔
    ∀ (x : C) (y : D) (f : 𝟙_ V ⟶ (F.obj x ⟶[V] y)), IsEnrichedEquivalence f →
      ∃ (y' : C) (h : F.obj y' = y) (g : 𝟙_ V ⟶ (x ⟶[V] y')),
        IsEnrichedEquivalence g ∧ g ≫ FilteredEnrichedColimits.mapHom F rfl h = f := by
  constructor
  · intro hl x y f hf

    let ef : (forgetHo F).obj (homotopyObject x) ≅ homotopyObject y :=
      @asIso _ _ _ _ (homotopyArrow f) hf
    obtain ⟨z, hz, e, he⟩ := hl (homotopyObject x) (homotopyObject y) ef
    let y' : C := z
    have h : F.obj y' = y := hz
    obtain ⟨g, hg, hgf⟩ := (lifts_homotopyIso_iff F hF hD h f).1 ⟨e, he⟩
    exact ⟨y', h, g, hg, hgf⟩
  · intro hl X Y e
    let x : C := X
    let y : D := Y
    obtain ⟨f, hf, he⟩ := represents_homotopyIso hD (x := F.obj x) (y := y) e
    obtain ⟨y', h, g, hg, hgf⟩ := hl x y f hf
    obtain ⟨i, hi⟩ := (lifts_homotopyIso_iff F hF hD h f).2 ⟨g, hg, hgf⟩
    exact ⟨homotopyObject y', congrArg homotopyObject h, i, hi.trans he⟩

end

end HigherToposTheory.EnrichedModel
