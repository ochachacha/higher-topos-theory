module

public import HigherToposTheory.Chapter3.EnrichedModel.DerivedMonoidalLocalization
import HigherToposTheory.Chapter1.ModelCategoryHomotopyExtension
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Strict lifting of enriched equivalences

[HTT Remark A.3.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879),
April 2017, printed pp. 861–862. We use the right-lax reading of the localization
in the opening of §A.3.2 (see [Hub #3356](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3356)).
The tensor in the localization is derived, and its comparison goes from the
derived tensor of two images to the image of their original tensor. This is the
direction used by HTT A.1.4.3 to transport the original Homs and composition.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
  HomotopicalAlgebra Opposite
open CategoryTheory.Functor.LaxMonoidal

namespace HigherToposTheory.EnrichedModel

universe w u o p

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The dual of HTT Proposition A.2.3.1. A lift from a cofibrant object along
a fibration over a fibrant object can be made strict while representing the
prescribed morphism in the localization at weak equivalences. -/
private theorem exists_strict_lift_of_localization
    {V : Type*} [Category* V] [ModelCategory V] {H : Type*} [Category* H]
    (L : V ⥤ H) [L.IsLocalization (weakEquivalences V)]
    {U A B : V} [IsCofibrant U] [IsFibrant B]
    (p : A ⟶ B) [Fibration p] (f : U ⟶ B) (β : (L).obj U ⟶ (L).obj A)
    (hβ : β ≫ (L).map p = (L).map f) :
    ∃ g : U ⟶ A, g ≫ p = f ∧ (L).map g = β := by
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

variable {C : Type o} {D : Type p} [EnrichedCategory V C] [EnrichedCategory V D]

/-- A locally fibrant enriched category has fibrant original Hom objects. -/
@[expose] def IsLocallyFibrant (C : Type o) [EnrichedCategory V C] : Prop :=
  ∀ x y : C, IsFibrant (x ⟶[V] y)

/-- The local fibration condition on the original Hom maps. -/
@[expose] def HasHomFibrations (F : EnrichedFunctor V C D) : Prop :=
  ∀ x y : C, Fibration (F.map x y)

/-- The original Hom map with the specified target endpoint. -/
@[expose] def mapHomToEndpoint (F : EnrichedFunctor V C D) {x y : C} {z : D}
    (h : F.obj y = z) : (x ⟶[V] y) ⟶ (F.obj x ⟶[V] z) :=
  F.map x y ≫ eqToHom (congrArg (fun t ↦ F.obj x ⟶[V] t) h)

omit [ModelCategory V] in
@[simp]
theorem mapHomToEndpoint_rfl (F : EnrichedFunctor V C D) (x y : C) :
    mapHomToEndpoint F (x := x) (y := y) rfl = F.map x y :=
  Category.comp_id _

variable [MonoidalModelPushoutProduct V] [IsCofibrant (𝟙_ V)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

local notation "L" => MorphismProperty.Q (weakEquivalences V)
local notation "Qm" => DerivedMonoidalLocalization.functor L
local notation "H" => DerivedMonoidalLocalization.Target L

/-- The category underlying the original localization enrichment. -/
abbrev homotopyCategory (C : Type o) [EnrichedCategory V C] :=
  ForgetEnrichment H (TransportEnrichment Qm C)

/-- The homotopy-category object associated with the original enriched object. -/
abbrev homotopyObject (x : C) : homotopyCategory (V := V) C :=
  ForgetEnrichment.of H (C := TransportEnrichment Qm C) x

/-- The class of a map from the monoidal unit into the original Hom object. -/
@[expose] def homotopyArrow {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    homotopyObject (V := V) x ⟶ homotopyObject (V := V) y :=
  ForgetEnrichment.homOf H (ε Qm ≫ (Qm).map f)

/-- Change enrichment on the original Hom maps and pass to the ordinary category.
The source and target object types can have different universes. -/
abbrev homotopyFunctor (F : EnrichedFunctor V C D) :
    homotopyCategory (V := V) C ⥤ homotopyCategory (V := V) D :=
  EnrichedFunctor.forget (C := TransportEnrichment Qm C) (D := TransportEnrichment Qm D)
    { obj := F.obj
      map x y := (Qm).map (F.map x y)
      map_id x := by
        change (ε Qm ≫ (Qm).map (eId V (C := C) x)) ≫ (Qm).map (F.map x x) =
          ε Qm ≫ (Qm).map (eId V (C := D) (F.obj x))
        rw [Category.assoc, ← Functor.map_comp, F.map_id]
      map_comp x y z := by
        change (μ Qm _ _ ≫ (Qm).map (eComp V (C := C) x y z)) ≫ (Qm).map (F.map x z) =
          ((Qm).map (F.map x y) ⊗ₘ (Qm).map (F.map y z)) ≫
            μ Qm _ _ ≫ (Qm).map (eComp V (C := D) (F.obj x) (F.obj y) (F.obj z))
        rw [Category.assoc, ← Functor.map_comp, F.map_comp, Functor.map_comp, μ_natural_assoc] }

/-- On the unit-points of the original localized Homs, the ordinary functor
postcomposes with the image of the original enriched Hom map. -/
theorem homotopyFunctor_map_point (F : EnrichedFunctor V C D) {x y : C}
    (a : homotopyObject (V := V) x ⟶ homotopyObject (V := V) y) :
    ForgetEnrichment.homTo H ((homotopyFunctor F).map a) =
      ForgetEnrichment.homTo H a ≫ (L).map (F.map x y) := rfl

/-- An enriched arrow is an equivalence if its original class is invertible. -/
abbrev IsEnrichedEquivalence {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) : Prop :=
  IsIso (homotopyArrow f)

private def toLocalizedPoint {x y : C}
    (a : homotopyObject (V := V) x ⟶ homotopyObject (V := V) y) :
    (Qm).obj (𝟙_ V) ⟶ (Qm).obj (x ⟶[V] y) :=
  ForgetEnrichment.homTo H a

private theorem toLocalizedPoint_injective {x y : C} :
    Function.Injective (toLocalizedPoint (V := V) (x := x) (y := y)) := by
  intro a b h
  exact h

@[simp] private theorem toLocalizedPoint_homotopyArrow {x y : C}
    (f : 𝟙_ V ⟶ (x ⟶[V] y)) : toLocalizedPoint (homotopyArrow f) = (Qm).map f :=
  Category.id_comp _

private theorem toLocalizedPoint_compatibility (F : EnrichedFunctor V C D) {x y : C} {z : D}
    (h : F.obj y = z) (a : homotopyObject (V := V) x ⟶ homotopyObject (V := V) y) :
    toLocalizedPoint (C := D) ((homotopyFunctor F).map a ≫
      eqToHom (congrArg (homotopyObject (V := V) (C := D)) h)) =
      toLocalizedPoint (V := V) a ≫ (Qm).map (mapHomToEndpoint F h) := by
  subst z
  simp only [eqToHom_refl, Category.comp_id, mapHomToEndpoint_rfl]
  rfl

/-- A locally fibrant target represents each of its original localized
isomorphisms by an enriched equivalence on the given pair of objects. -/
theorem represents_homotopyIso (hC : IsLocallyFibrant (V := V) C) {x y : C}
    (e : homotopyObject (V := V) x ≅ homotopyObject (V := V) y) :
    ∃ f : 𝟙_ V ⟶ (x ⟶[V] y), IsEnrichedEquivalence f ∧ homotopyArrow f = e.hom := by
  let := hC x y
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization Qm (𝟙_ V) (x ⟶[V] y)
    (toLocalizedPoint (V := V) e.hom)
  have he : homotopyArrow f = e.hom := toLocalizedPoint_injective (by
    simpa only [toLocalizedPoint_homotopyArrow] using hf)
  refine ⟨f, ?_, he⟩
  change IsIso (homotopyArrow f)
  rw [he]
  infer_instance

/-- With a fixed source object over the target, lifting the class of the given
arrow as an isomorphism is equivalent to lifting the arrow as an equivalence. -/
theorem lifts_homotopyIso_iff (F : EnrichedFunctor V C D) (hF : HasHomFibrations F)
    (hD : IsLocallyFibrant (V := V) D)
    {x y' : C} {y : D} (h : F.obj y' = y) (f : 𝟙_ V ⟶ (F.obj x ⟶[V] y)) :
    (∃ e : homotopyObject (V := V) x ≅ homotopyObject (V := V) y',
      (homotopyFunctor F).map e.hom ≫
        eqToHom (congrArg (homotopyObject (V := V) (C := D)) h) = homotopyArrow (C := D) f) ↔
    ∃ g : 𝟙_ V ⟶ (x ⟶[V] y'), IsEnrichedEquivalence g ∧
      g ≫ mapHomToEndpoint F h = f := by
  constructor
  · rintro ⟨e, he⟩
    let p : (x ⟶[V] y') ⟶ (F.obj x ⟶[V] y) := mapHomToEndpoint F h
    let : Fibration p := by
      subst y
      dsimp only [p]
      rw [mapHomToEndpoint_rfl]
      exact hF x y'
    let := hD (F.obj x) y
    have hq : toLocalizedPoint (V := V) e.hom ≫ (Qm).map p = (Qm).map f := calc
      _ = toLocalizedPoint (C := D) ((homotopyFunctor F).map e.hom ≫
          eqToHom (congrArg (homotopyObject (V := V) (C := D)) h)) :=
        (toLocalizedPoint_compatibility F h e.hom).symm
      _ = toLocalizedPoint (C := D) (homotopyArrow f) := congrArg (toLocalizedPoint (V := V) (C := D)) he
      _ = (Qm).map f := toLocalizedPoint_homotopyArrow f
    obtain ⟨g, hg, hQ⟩ :=
      exists_strict_lift_of_localization Qm p f (toLocalizedPoint (V := V) e.hom) hq
    have hge : homotopyArrow g = e.hom := toLocalizedPoint_injective (by
      simpa only [toLocalizedPoint_homotopyArrow] using hQ)
    refine ⟨g, ?_, hg⟩
    change IsIso (homotopyArrow g)
    rw [hge]
    infer_instance
  · rintro ⟨g, hg, hgf⟩
    let : IsIso (homotopyArrow g) := hg
    refine ⟨asIso (homotopyArrow g), toLocalizedPoint_injective (C := D) ?_⟩
    change toLocalizedPoint (C := D) ((homotopyFunctor F).map (homotopyArrow g) ≫
      eqToHom (congrArg (homotopyObject (V := V) (C := D)) h)) =
        toLocalizedPoint (C := D) (homotopyArrow f)
    calc
      _ = toLocalizedPoint (homotopyArrow g) ≫
          (Qm).map (mapHomToEndpoint F h) :=
        toLocalizedPoint_compatibility F h (homotopyArrow g)
      _ = (Qm).map f := by rw [toLocalizedPoint_homotopyArrow, ← Functor.map_comp, hgf]
      _ = _ := (toLocalizedPoint_homotopyArrow f).symm

/-- HTT Remark A.3.2.10. The quasi-fibration test on the original homotopy
functor agrees with the strict equivalence-lifting test on the enriched functor. -/
theorem homotopyIsofibration_iff_equivalenceLifting (F : EnrichedFunctor V C D) (hF : HasHomFibrations F)
    (hD : IsLocallyFibrant (V := V) D) :
    (∀ (x : homotopyCategory (V := V) C) (y : homotopyCategory (V := V) D)
        (e : (homotopyFunctor F).obj x ≅ y),
      ∃ (y' : homotopyCategory (V := V) C) (h : (homotopyFunctor F).obj y' = y) (g : x ≅ y'),
        (homotopyFunctor F).map g.hom ≫ eqToHom h = e.hom) ↔
    ∀ (x : C) (y : D) (f : 𝟙_ V ⟶ (F.obj x ⟶[V] y)), IsEnrichedEquivalence f →
      ∃ (y' : C) (h : F.obj y' = y) (g : 𝟙_ V ⟶ (x ⟶[V] y')),
        IsEnrichedEquivalence g ∧ g ≫ mapHomToEndpoint F h = f := by
  constructor
  · intro hl x y f hf

    let ef : (homotopyFunctor F).obj (homotopyObject (V := V) x) ≅
        homotopyObject (V := V) (C := D) y :=
      @asIso _ _ _ _ (homotopyArrow (C := D) f) hf
    obtain ⟨z, hz, e, he⟩ :=
      hl (homotopyObject (V := V) x) (homotopyObject (V := V) (C := D) y) ef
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
    exact ⟨homotopyObject (V := V) y', congrArg (homotopyObject (V := V) (C := D)) h, i, hi.trans he⟩

section AllCofibrant

variable [(weakEquivalences V).IsMonoidal]

local notation "Qs" => homotopyBase V
local notation "S" => LocalizedMonoidal L (weakEquivalences V) (Iso.refl _)
local notation "K" => MorphismProperty.Localization (weakEquivalences V)
private abbrev derivedTensor : K × K ⥤ K := tensor H
private abbrev strongTensor : K × K ⥤ K := tensor S

local notation "T" => derivedTensor (V := V)
local notation "Ts" => strongTensor (V := V)

-- Each tensor comparison is a natural isomorphism after precomposition
-- with the product localization, since every factor is cofibrant here.
@[instance_reducible] private def derivedTensorLift (allCofibrant : ∀ X : V, IsCofibrant X) :
    Localization.Lifting ((L).prod L) ((weakEquivalences V).prod (weakEquivalences V))
      (tensor V ⋙ L) T where
  iso := NatIso.ofComponents
    (fun X : V × V ↦ by
      letI : IsCofibrant X.1 := allCofibrant X.1
      letI : IsCofibrant X.2 := allCofibrant X.2
      exact @asIso _ _ _ _ (DerivedMonoidalLocalization.tensorator L X.1 X.2)
        (DerivedMonoidalLocalization.tensorator_isIso L X.1 X.2))
    (fun {X Y} f ↦ by
      change ((Qm).map f.1 ⊗ₘ (Qm).map f.2) ≫ μ Qm Y.1 Y.2 =
        μ Qm X.1 X.2 ≫ (Qm).map (f.1 ⊗ₘ f.2)
      exact μ_natural Qm f.1 f.2)

@[instance_reducible] private def strongTensorLift :
    Localization.Lifting ((L).prod L) ((weakEquivalences V).prod (weakEquivalences V))
      (tensor V ⋙ L) Ts where
  iso := NatIso.ofComponents (fun X ↦ Functor.Monoidal.μIso Qs X.1 X.2)
    (fun f ↦ μ_natural Qs f.1 f.2)

private def tensorComparison (allCofibrant : ∀ X : V, IsCofibrant X) : T ⟶ Ts :=
  letI := derivedTensorLift allCofibrant
  letI := strongTensorLift (V := V)
  Localization.liftNatTrans ((L).prod L) ((weakEquivalences V).prod (weakEquivalences V))
    (tensor V ⋙ L) (tensor V ⋙ L) T Ts (𝟙 _)

omit [IsCofibrant (𝟙_ V)] in
private theorem tensorComparison_app (allCofibrant : ∀ X : V, IsCofibrant X) (X Y : V) :
    (tensorComparison allCofibrant).app ((L).obj X, (L).obj Y) =
      μ Qm X Y ≫ (Functor.Monoidal.μIso Qs X Y).inv := by
  let := derivedTensorLift allCofibrant
  let := strongTensorLift (V := V)
  have hh := Localization.liftNatTrans_app ((L).prod L)
    ((weakEquivalences V).prod (weakEquivalences V)) (tensor V ⋙ L) (tensor V ⋙ L)
    T Ts (𝟙 (tensor V ⋙ L)) (X, Y)
  rw [NatTrans.id_app, Category.id_comp] at hh
  exact hh

local notation "StrongHo" => ForgetEnrichment S (TransportEnrichment Qs C)

/-- On an all-cofibrant base, the derived and strong homotopy categories agree
on objects and on morphisms out of the original localized unit. -/
@[expose, implicit_reducible]
def homotopyCategoryToStrong (allCofibrant : ∀ X : V, IsCofibrant X) :
    homotopyCategory (V := V) C ⥤ StrongHo where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp {x y z} f g := by
    let A := (show C from x) ⟶[V] y
    let B := (show C from y) ⟶[V] z
    let m := (L).map (eComp V (show C from x) y z)
    let P : K × K := ((L).obj (𝟙_ V), (L).obj (𝟙_ V))
    let R : K × K := ((L).obj A, (L).obj B)
    let fg : P ⟶ R := (f, g)
    let d : (L).obj (𝟙_ V) ⟶ (T).obj P := (λ_ (𝟙_ H)).inv
    let ds : (L).obj (𝟙_ V) ⟶ (Ts).obj P := (λ_ (𝟙_ S)).inv
    have hunitD : d ≫ μ Qm (𝟙_ V) (𝟙_ V) = (L).map (λ_ (𝟙_ V)).inv := by
      have hh := left_unitality_inv Qm (𝟙_ V)
      rw [DerivedMonoidalLocalization.ε_eq] at hh
      have hid : (𝟙 ((Qm).obj (𝟙_ V))) ▷ ((Qm).obj (𝟙_ V)) =
          𝟙 (((Qm).obj (𝟙_ V)) ⊗ ((Qm).obj (𝟙_ V))) := id_whiskerRight _ _
      rw [hid] at hh
      rw [show 𝟙 (((Qm).obj (𝟙_ V)) ⊗ ((Qm).obj (𝟙_ V))) ≫ μ Qm (𝟙_ V) (𝟙_ V) =
        μ Qm (𝟙_ V) (𝟙_ V) from Category.id_comp _] at hh
      exact hh
    have hunitS : ds ≫ μ Qs (𝟙_ V) (𝟙_ V) = (L).map (λ_ (𝟙_ V)).inv := by
      have hh := left_unitality_inv Qs (𝟙_ V)
      rw [show ε Qs = 𝟙 _ from rfl, id_whiskerRight, Category.id_comp] at hh
      exact hh
    have hdiag : d ≫ (tensorComparison allCofibrant).app P = ds := by
      change d ≫ (tensorComparison allCofibrant).app ((L).obj (𝟙_ V), (L).obj (𝟙_ V)) = ds
      rw [tensorComparison_app, ← Category.assoc, hunitD, ← hunitS, Category.assoc]
      rw [show μ Qs (𝟙_ V) (𝟙_ V) ≫ (Functor.Monoidal.μIso Qs (𝟙_ V) (𝟙_ V)).inv =
        𝟙 _ from (Functor.Monoidal.μIso Qs _ _).hom_inv_id]
      exact Category.comp_id ds
    have hcomp : (tensorComparison allCofibrant).app R ≫ μ Qs A B = μ Qm A B := by
      change (tensorComparison allCofibrant).app ((L).obj A, (L).obj B) ≫ μ Qs A B = μ Qm A B
      rw [tensorComparison_app, Category.assoc]
      rw [show (Functor.Monoidal.μIso Qs A B).inv ≫ μ Qs A B = 𝟙 _ from
        (Functor.Monoidal.μIso Qs A B).inv_hom_id]
      exact Category.comp_id (show (T).obj R ⟶ (L).obj (A ⊗ B) from μ Qm A B)
    change (d ≫ (T).map fg) ≫ μ Qm A B ≫ m = (ds ≫ (Ts).map fg) ≫ μ Qs A B ≫ m
    rw [Category.assoc, Category.assoc, ← hcomp, ← hdiag]
    simp only [Category.assoc, (tensorComparison allCofibrant).naturality_assoc]

instance (allCofibrant : ∀ X : V, IsCofibrant X) :
    (homotopyCategoryToStrong (C := C) allCofibrant).IsEquivalence where
  faithful := ⟨fun h ↦ h⟩
  full := ⟨fun f ↦ ⟨f, rfl⟩⟩
  essSurj := ⟨fun x ↦ ⟨x, ⟨Iso.refl _⟩⟩⟩

omit [IsCofibrant (𝟙_ V)] in
/-- The comparison sends the class of a point to its original strong-localization class. -/
theorem homotopyCategoryToStrong_map_arrow (allCofibrant : ∀ X : V, IsCofibrant X)
    {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    (homotopyCategoryToStrong allCofibrant).map (homotopyArrow f) =
      ForgetEnrichment.homOf S (X := (show TransportEnrichment Qs C from x))
        (Y := (show TransportEnrichment Qs C from y)) (ε Qs ≫ (L).map f) := rfl

attribute [local instance] enrichedCategory

omit [IsCofibrant (𝟙_ V)] in
/-- In the Book's same-object-universe setting, the comparison commutes with
the ordinary functor obtained from the existing strong change of enrichment. -/
theorem homotopyFunctor_comp_toStrong (allCofibrant : ∀ X : V, IsCofibrant X)
    {C D : EnrichedCat.{w, u, o} V} (F : EnrichedFunctor V C D) :
    homotopyFunctor F ⋙ homotopyCategoryToStrong (C := D) allCofibrant =
      homotopyCategoryToStrong (C := C) allCofibrant ⋙
        (transport Qs F).forget := by
  rfl

end AllCofibrant

end

end HigherToposTheory.EnrichedModel
